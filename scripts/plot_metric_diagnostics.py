r"""Diagnostic plots for a candidate conformal disk metric g = e^{2u(x, y)} (dx^2 + dy^2).

Given a log-conformal factor u on the closed unit disk, this script draws one 2 x 2 figure:

  (a) heatmap of u(x, y);
  (b) contour map of the Gaussian curvature K = -e^{-2u} \Delta u;
  (c) sample geodesics joining opposing boundary points p and -p;
  (d) boundary distances d_g(p_i, p_j) against the S^1 distances (arc and chord).

u is given either as a preset (``--preset hemisphere``) or as a numpy expression in x, y,
r, theta (``--u "log(2/(1+r**2)) + 0.1*x*y"``), or as ``--module path.py:func`` pointing to
a vectorized Python function u(x, y). The expression is evaluated with ``eval`` against a
numpy-only namespace; only pass expressions you wrote yourself.

Numerics.
  * \Delta u and \nabla u use central differences (step ``--fd-step``), so u only needs to be
    defined on a small neighbourhood of the closed disk; analytic derivatives are not needed.
  * Geodesics are integrated with ``src/geodesic_integrator.py`` (DOP853, unit g-speed, stop
    at r = 1).
  * d_g(p_i, p_j) is the minimum of two *upper bounds*, each the length of a real curve:
      - shooting: a fan of geodesics from p_i; where the exit angle crosses p_j the length is
        interpolated (exact when the minimizer is an interior geodesic);
      - graph: Dijkstra on a polar point cloud that includes the boundary ring, so it also
        sees boundary-hugging paths; edges are weighted by Simpson's rule on e^u.
    The graph alone overestimates curved interior geodesics by ~1-3%; the shooting bound
    removes most of that. Points with d_g < d_{S^1} (arc) violate the filling condition.

Example:
    python3 scripts/plot_metric_diagnostics.py --preset hemisphere
    python3 scripts/plot_metric_diagnostics.py --u "log(2/(1+r**2)) + 0.15*x**2" --name bump
"""

from __future__ import annotations

import argparse
import importlib.util
import json
import sys
from dataclasses import dataclass
from pathlib import Path
from typing import Callable

import numpy as np
from scipy.optimize import brentq
from scipy.sparse import coo_matrix
from scipy.sparse.csgraph import dijkstra
from scipy.spatial import cKDTree

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))

import matplotlib  # noqa: E402

matplotlib.use("Agg")
import matplotlib.pyplot as plt  # noqa: E402
from matplotlib.colors import TwoSlopeNorm  # noqa: E402
from matplotlib.ticker import MaxNLocator  # noqa: E402

from geodesic_integrator import ConformalMetric, boundary_geodesic  # noqa: E402

VecField = Callable[[np.ndarray, np.ndarray], np.ndarray]

PRESETS: dict[str, str] = {
    "flat": "0*x",
    "hemisphere": "log(2/(1+r**2))",
    # hemisphere with a non-radial quadrupole bump: breaks rotational symmetry
    "hemisphere-bump": "log(2/(1+r**2)) + 0.25*(x**2 - y**2)*(1 - r**2)",
    # flat disk with a dense centre (positive-then-negative curvature)
    "gaussian-bump": "0.6*exp(-4*r**2)",
}

INK = "#1f2328"
MUTED = "#6e7781"
ACCENT = "#2f6fdb"
WARN = "#c4432b"


# --------------------------------------------------------------------------- input

def u_from_expression(expr: str) -> VecField:
    """Vectorized u(x, y) from a numpy expression in x, y, r, theta."""
    ns = {name: getattr(np, name) for name in (
        "exp", "log", "log1p", "sqrt", "sin", "cos", "tan", "arctan2", "sinh", "cosh",
        "tanh", "abs", "pi", "hypot")}
    ns["np"] = np
    code = compile(expr, "<u>", "eval")

    def u(x, y):
        x = np.asarray(x, dtype=float)
        y = np.asarray(y, dtype=float)
        env = dict(ns, x=x, y=y, r=np.hypot(x, y), theta=np.arctan2(y, x))
        return np.broadcast_to(eval(code, {"__builtins__": {}}, env), x.shape).astype(float)

    return u


def u_from_module(spec: str) -> VecField:
    """Load ``path/to/file.py:func`` (func must accept numpy arrays x, y)."""
    path, _, func = spec.rpartition(":")
    if not path or not func:
        raise ValueError("--module must look like path/to/file.py:function_name")
    mspec = importlib.util.spec_from_file_location("u_candidate", path)
    mod = importlib.util.module_from_spec(mspec)
    mspec.loader.exec_module(mod)  # type: ignore[union-attr]
    f = getattr(mod, func)
    return lambda x, y: np.broadcast_to(f(np.asarray(x, float), np.asarray(y, float)),
                                        np.shape(x)).astype(float)


@dataclass(frozen=True)
class Candidate:
    name: str
    u: VecField
    h: float  # finite-difference step

    def grad(self, x, y):
        h = self.h
        ux = (self.u(x + h, y) - self.u(x - h, y)) / (2 * h)
        uy = (self.u(x, y + h) - self.u(x, y - h)) / (2 * h)
        return ux, uy

    def laplacian(self, x, y):
        h = self.h
        return (self.u(x + h, y) + self.u(x - h, y) + self.u(x, y + h) + self.u(x, y - h)
                - 4.0 * self.u(x, y)) / (h * h)

    def curvature(self, x, y):
        return -np.exp(-2.0 * self.u(x, y)) * self.laplacian(x, y)

    def metric(self) -> ConformalMetric:
        def u_s(x: float, y: float) -> float:
            return float(self.u(np.array(x), np.array(y)))

        def g_s(x: float, y: float) -> tuple[float, float]:
            ux, uy = self.grad(np.array(x), np.array(y))
            return float(ux), float(uy)

        return ConformalMetric(self.name, u_s, g_s)


def area(c: Candidate, n_r: int = 96, n_t: int = 192) -> float:
    """Area of (D^2, g) = int e^{2u} r dr dtheta (Gauss-Legendre in r, trapezoid in theta)."""
    xr, wr = np.polynomial.legendre.leggauss(n_r)
    rr, wr = 0.5 * (xr + 1.0), 0.5 * wr
    tt = np.linspace(0.0, 2 * np.pi, n_t, endpoint=False)
    R, T = np.meshgrid(rr, tt, indexing="ij")
    vals = np.exp(2 * c.u(R * np.cos(T), R * np.sin(T))) * R
    return float((wr[:, None] * vals).sum() * 2 * np.pi / n_t)


# --------------------------------------------------------------------------- distances

def s1_arc(dtheta):
    d = np.mod(np.abs(dtheta), 2 * np.pi)
    return np.minimum(d, 2 * np.pi - d)


def s1_chord(dtheta):
    return 2.0 * np.abs(np.sin(0.5 * np.asarray(dtheta)))


def graph_distances(c: Candidate, thetas: np.ndarray, n_rings: int = 40) -> np.ndarray:
    """Dijkstra upper bound for d_g between boundary points at angles ``thetas``."""
    dr = 1.0 / n_rings
    pts = [np.zeros((1, 2))]
    for k in range(1, n_rings):
        r = k * dr
        m = max(6, int(round(2 * np.pi * r / dr)))
        t = np.linspace(0, 2 * np.pi, m, endpoint=False) + 0.5 * k * 2 * np.pi / m
        pts.append(np.c_[r * np.cos(t), r * np.sin(t)])
    m_b = max(int(round(2 * np.pi / dr)) * 2, 4 * len(thetas))
    tb = np.sort(np.unique(np.r_[np.linspace(0, 2 * np.pi, m_b, endpoint=False),
                                 np.mod(thetas, 2 * np.pi)]))
    pts.append(np.c_[np.cos(tb), np.sin(tb)])
    P = np.vstack(pts)
    n_b0 = len(P) - len(tb)
    src = n_b0 + np.searchsorted(tb, np.mod(thetas, 2 * np.pi))

    pairs = cKDTree(P).query_pairs(r=2.6 * dr, output_type="ndarray")
    a, b = P[pairs[:, 0]], P[pairs[:, 1]]
    mid = 0.5 * (a + b)
    ea = np.exp(c.u(a[:, 0], a[:, 1]))
    eb = np.exp(c.u(b[:, 0], b[:, 1]))
    em = np.exp(c.u(mid[:, 0], mid[:, 1]))
    w = np.linalg.norm(b - a, axis=1) * (ea + 4 * em + eb) / 6.0
    # boundary-ring arcs (exact circle, not chord): length int e^u dtheta by Simpson
    t0, t1 = tb, np.roll(tb, -1)
    dt = np.mod(t1 - t0, 2 * np.pi)
    tm = t0 + 0.5 * dt
    arc = dt * (np.exp(c.u(np.cos(t0), np.sin(t0))) + 4 * np.exp(c.u(np.cos(tm), np.sin(tm)))
                + np.exp(c.u(np.cos(t1), np.sin(t1)))) / 6.0
    ib = n_b0 + np.arange(len(tb))
    rows = np.r_[pairs[:, 0], ib]
    cols = np.r_[pairs[:, 1], np.roll(ib, -1)]
    G = coo_matrix((np.r_[w, arc], (rows, cols)), shape=(len(P), len(P))).tocsr()
    D = dijkstra(G, directed=False, indices=src)
    return D[:, src]


@dataclass
class Fan:
    alphas: np.ndarray
    psi: np.ndarray       # exit angle relative to source, in (0, 2 pi); nan on miss
    length: np.ndarray


def shoot_fan(metric: ConformalMetric, theta: float, n_alpha: int, rtol: float) -> Fan:
    # sin-spacing clusters shots near the tangent directions, where exits bunch up
    s = np.linspace(-1.0, 1.0, n_alpha + 2)[1:-1]
    alphas = 0.5 * np.pi * np.sin(0.5 * np.pi * s) * 0.995
    psi = np.full(n_alpha, np.nan)
    length = np.full(n_alpha, np.nan)
    for k, a in enumerate(alphas):
        res = boundary_geodesic(metric, theta, a, rtol=rtol, atol=rtol * 1e-2, t_max=30.0)
        if res.hit_boundary:
            phi = np.arctan2(res.exit_point[1], res.exit_point[0])
            psi[k] = np.mod(phi - theta, 2 * np.pi)
            length[k] = res.length
    return Fan(alphas, psi, length)


def fan_crossings(fan: Fan, target: float,
                  max_jump: float = 0.5) -> list[tuple[float, float]]:
    """(alpha, length) where the exit angle crosses ``target``, by linear interpolation."""
    out = []
    p, L, a = fan.psi, fan.length, fan.alphas
    for k in range(len(p) - 1):
        p0, p1 = p[k], p[k + 1]
        if np.isnan(p0) or np.isnan(p1):
            continue
        # a large jump is a grazing discontinuity of the exit map, not a crossing; skipping
        # it only drops an upper bound (the graph bound still covers the pair)
        if abs(p1 - p0) > max_jump or abs(L[k + 1] - L[k]) > max_jump:
            continue
        if (p0 - target) * (p1 - target) <= 0 and p0 != p1:
            s = (target - p0) / (p1 - p0)
            out.append((a[k] + s * (a[k + 1] - a[k]), L[k] + s * (L[k + 1] - L[k])))
    return out


def shooting_distances(fans: list[Fan], thetas: np.ndarray) -> np.ndarray:
    n = len(thetas)
    D = np.full((n, n), np.inf)
    np.fill_diagonal(D, 0.0)
    for i, fan in enumerate(fans):
        for j in range(n):
            if i == j:
                continue
            hits = fan_crossings(fan, np.mod(thetas[j] - thetas[i], 2 * np.pi))
            if hits:
                D[i, j] = min(L for _, L in hits)
    return np.minimum(D, D.T)


def refine_opposing(metric: ConformalMetric, theta: float, fan: Fan):
    """Shortest geodesic from theta that exits at theta + pi.

    Fan crossings are tried shortest first; each is refined by brentq on the exit-angle error
    inside its fan bracket and accepted only if the exit point lands on -p.
    """
    target = -np.array([np.cos(theta), np.sin(theta)])

    def err(a):
        res = boundary_geodesic(metric, theta, a)
        if not res.hit_boundary:
            return np.nan
        phi = np.arctan2(res.exit_point[1], res.exit_point[0])
        return np.mod(phi - theta, 2 * np.pi) - np.pi

    for a_star, _ in sorted(fan_crossings(fan, np.pi), key=lambda h: h[1]):
        idx = int(np.searchsorted(fan.alphas, a_star))
        lo, hi = fan.alphas[max(idx - 1, 0)], fan.alphas[min(idx, len(fan.alphas) - 1)]
        f_lo, f_hi = err(lo), err(hi)
        if not (np.isfinite(f_lo) and np.isfinite(f_hi)):
            continue
        if min(abs(f_lo), abs(f_hi)) < 1e-9:
            # already on target (e.g. the hemisphere, where -p is conjugate to p and
            # every geodesic from p lands there)
            a = lo if abs(f_lo) <= abs(f_hi) else hi
        elif f_lo * f_hi > 0:
            continue
        else:
            a = brentq(err, lo, hi, xtol=1e-13, rtol=1e-13)
        res = boundary_geodesic(metric, theta, a, dense_output=True)
        if res.hit_boundary and np.linalg.norm(res.exit_point - target) < 1e-6:
            return res
    return None


# --------------------------------------------------------------------------- plotting

def disk_grid(n: int):
    g = np.linspace(-1.0, 1.0, n)
    X, Y = np.meshgrid(g, g)
    mask = X ** 2 + Y ** 2 > 1.0
    return X, Y, mask


def style_disk(ax, title: str) -> None:
    t = np.linspace(0, 2 * np.pi, 400)
    ax.plot(np.cos(t), np.sin(t), color=INK, lw=1.0)
    ax.set_aspect("equal")
    ax.set_xlim(-1.05, 1.05)
    ax.set_ylim(-1.05, 1.05)
    ax.set_xlabel("x")
    ax.set_ylabel("y")
    ax.set_title(title, loc="left", fontsize=11)
    for s in ax.spines.values():
        s.set_visible(False)
    ax.tick_params(colors=MUTED, labelsize=8)


def plot_all(c: Candidate, thetas, D_g, geos, out: Path, summary: dict,
             grid_n: int, tol: float) -> None:
    X, Y, mask = disk_grid(grid_n)
    U = np.ma.array(c.u(X, Y), mask=mask)
    K = np.ma.array(c.curvature(X, Y), mask=mask)

    fig, axes = plt.subplots(2, 2, figsize=(12, 11), constrained_layout=True)
    fig.suptitle(f"Metric diagnostics — {c.name}    area = {summary['area']:.5f}"
                 f"   (2π = {2 * np.pi:.5f})", fontsize=13, color=INK)

    # (a) u heatmap
    ax = axes[0, 0]
    im = ax.imshow(U, extent=(-1, 1, -1, 1), origin="lower", cmap="Blues",
                   interpolation="bilinear")
    fig.colorbar(im, ax=ax, shrink=0.85, label="u(x, y)")
    style_disk(ax, "(a) conformal factor u")

    # (b) curvature contours
    ax = axes[0, 1]
    kmin, kmax = float(K.min()), float(K.max())
    span = kmax - kmin
    k_const = span < 1e-5 * max(1.0, abs(kmax))
    if k_const:  # constant curvature up to finite-difference noise
        mid = 0.5 * (kmin + kmax)
        kmin, kmax, span = mid - 0.5, mid + 0.5, 1.0
        K = np.ma.array(np.full_like(K.data, mid), mask=K.mask)
    levels = np.linspace(kmin - 1e-3 * span, kmax + 1e-3 * span, 21)
    if kmin < 0 < kmax:
        cs = ax.contourf(X, Y, K, levels=levels, cmap="RdBu_r",
                         norm=TwoSlopeNorm(vcenter=0.0, vmin=kmin, vmax=kmax))
        ax.contour(X, Y, K, levels=[0.0], colors=INK, linewidths=1.2)
    else:
        cs = ax.contourf(X, Y, K, levels=levels, cmap="Oranges" if kmin >= 0 else "Blues_r")
    if not k_const:
        ax.contour(X, Y, K, levels=levels[::4], colors="white", linewidths=0.4, alpha=0.6)
    cb = fig.colorbar(cs, ax=ax, shrink=0.85, label="K(x, y)")
    cb.locator = MaxNLocator(7)
    cb.update_ticks()
    krange = f"[{summary['k_min']:.4g}, {summary['k_max']:.4g}]"
    style_disk(ax, f"(b) Gaussian curvature K = −e^(−2u) Δu   {krange}")

    # (c) geodesics between opposing points
    ax = axes[1, 0]
    ax.imshow(U, extent=(-1, 1, -1, 1), origin="lower", cmap="Greys", alpha=0.25,
              interpolation="bilinear")
    for th, res in geos:
        p = np.array([np.cos(th), np.sin(th)])
        if res is None:
            ax.plot(*p, "x", color=WARN, ms=8)
            continue
        ts = np.linspace(0.0, res.t_exit, 300)
        xy = res.sol(ts)[:2]
        ax.plot(xy[0], xy[1], color=ACCENT, lw=1.6)
        ax.plot(*p, "o", color=ACCENT, ms=4)
        ax.plot(*res.exit_point, "o", mfc="white", mec=ACCENT, ms=5)
    lens = [r.length for _, r in geos if r is not None]
    tail = f"   L ∈ [{min(lens):.4f}, {max(lens):.4f}]" if lens else ""
    style_disk(ax, f"(c) geodesics p → −p{tail}")

    # (d) boundary distances: values on top, ratio d_g / d_S1 below
    axes[1, 1].remove()
    sub = fig.add_gridspec(2, 2)[1, 1].subgridspec(2, 1, height_ratios=(3, 2), hspace=0.05)
    ax = fig.add_subplot(sub[0])
    ax_r = fig.add_subplot(sub[1], sharex=ax)
    iu = np.triu_indices(len(thetas), 1)
    dth = s1_arc(thetas[iu[0]] - thetas[iu[1]])
    dg = D_g[iu]
    bad = dg < dth * (1.0 - tol)
    xs = np.linspace(0, np.pi, 200)
    ax.plot(xs, xs, color=INK, lw=1.5, label="d_S¹ arc (filling bound)")
    ax.plot(xs, s1_chord(xs), color=MUTED, lw=1.5, ls="--", label="S¹ chord 2 sin(Δθ/2)")
    ax.scatter(dth[~bad], dg[~bad], s=22, color=ACCENT, edgecolor="white", lw=0.6,
               label="d_g (min of shooting, graph)", zorder=3)
    if bad.any():
        ax.scatter(dth[bad], dg[bad], s=30, color=WARN, edgecolor="white", lw=0.6,
                   label=f"d_g < d_S¹  ({int(bad.sum())} pairs)", zorder=4)
    ax.set_ylabel("distance")
    ax.set_xlim(0, np.pi * 1.02)
    ax.set_ylim(0, max(np.pi, float(np.nanmax(dg))) * 1.05)
    ax.legend(loc="upper left", frameon=False, fontsize=9)
    ax.tick_params(labelbottom=False)
    ratio = dg / dth
    ax_r.axhline(1.0, color=INK, lw=1.2)
    ax_r.scatter(dth[~bad], ratio[~bad], s=18, color=ACCENT, edgecolor="white", lw=0.5,
                 zorder=3)
    ax_r.scatter(dth[bad], ratio[bad], s=22, color=WARN, edgecolor="white", lw=0.5, zorder=4)
    lo, hi = float(np.nanmin(ratio)), float(np.nanmax(ratio))
    pad = max(hi - lo, 2e-3) * 0.15
    ax_r.set_ylim(min(lo, 1.0) - pad, max(hi, 1.0) + pad)
    ax_r.set_ylabel("d_g / d_S¹")
    ax_r.ticklabel_format(axis="y", useOffset=False)
    ax_r.set_xlabel("angular separation Δθ = d_S¹(p_i, p_j)")
    for a in (ax, ax_r):
        a.grid(color="#d0d7de", lw=0.5)
        a.tick_params(colors=MUTED, labelsize=8)
        for s in ("top", "right"):
            a.spines[s].set_visible(False)
    ax.set_title(f"(d) boundary distances   min d_g/d_S¹ = {summary['min_ratio']:.4f}",
                 loc="left", fontsize=11)

    out.parent.mkdir(parents=True, exist_ok=True)
    fig.savefig(out, dpi=150)
    plt.close(fig)


# --------------------------------------------------------------------------- main

def main(argv=None) -> dict:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    src = ap.add_mutually_exclusive_group()
    src.add_argument("--preset", choices=sorted(PRESETS), default=None)
    src.add_argument("--u", dest="expr", help="numpy expression in x, y, r, theta")
    src.add_argument("--module", help="path/to/file.py:func with vectorized u(x, y)")
    ap.add_argument("--name", help="label for titles and the output file")
    ap.add_argument("--n-boundary", type=int, default=24, help="boundary sample points")
    ap.add_argument("--n-alpha", type=int, default=121, help="shots per fan")
    ap.add_argument("--n-geodesics", type=int, default=8, help="opposing pairs to draw")
    ap.add_argument("--rings", type=int, default=40, help="Dijkstra graph rings")
    ap.add_argument("--grid", type=int, default=301, help="heatmap grid resolution")
    ap.add_argument("--fd-step", type=float, default=1e-4)
    ap.add_argument("--fan-rtol", type=float, default=1e-8)
    ap.add_argument("--tol", type=float, default=1e-6,
                    help="relative slack before d_g < d_S1 counts as a violation")
    ap.add_argument("--out", type=Path, help="PNG path (default results/metric_diagnostics_*)")
    args = ap.parse_args(argv)

    if args.expr:
        u, name = u_from_expression(args.expr), args.name or "custom"
    elif args.module:
        u, name = u_from_module(args.module), args.name or args.module.rpartition(":")[2]
    else:
        preset = args.preset or "hemisphere"
        u, name = u_from_expression(PRESETS[preset]), args.name or preset
    c = Candidate(name, u, args.fd_step)
    metric = c.metric()

    thetas = np.linspace(0, 2 * np.pi, args.n_boundary, endpoint=False)
    print(f"[{name}] shooting {args.n_boundary} fans x {args.n_alpha} geodesics ...")
    fans = [shoot_fan(metric, th, args.n_alpha, args.fan_rtol) for th in thetas]
    D_shoot = shooting_distances(fans, thetas)
    print(f"[{name}] Dijkstra graph ({args.rings} rings) ...")
    D_graph = graph_distances(c, thetas, args.rings)
    D_g = np.minimum(D_shoot, D_graph)

    # sources spread over a half circle (p and -p give the same pair)
    half = args.n_boundary // 2
    geo_idx = sorted({int(i) for i in np.linspace(0, half, args.n_geodesics, endpoint=False)})
    geos = [(thetas[i], refine_opposing(metric, thetas[i], fans[i])) for i in geo_idx]

    Xg, Yg, mg = disk_grid(args.grid)
    Kg = c.curvature(Xg, Yg)[~mg]
    k_min, k_max = float(Kg.min()), float(Kg.max())
    iu = np.triu_indices(args.n_boundary, 1)
    ratio = D_g[iu] / s1_arc(thetas[iu[0]] - thetas[iu[1]])
    k = int(np.argmin(ratio))
    misses = int(sum(np.isnan(f.psi).sum() for f in fans))
    summary = {
        "name": name,
        "area": area(c),
        "k_min": k_min,
        "k_max": k_max,
        "min_ratio": float(ratio[k]),
        "worst_pair_theta": [float(thetas[iu[0][k]]), float(thetas[iu[1][k]])],
        "filling_violations": int((ratio < 1 - args.tol).sum()),
        "shooting_beats_graph_pairs": int((D_shoot[iu] < D_graph[iu]).sum()),
        "max_graph_over_shooting": float(np.nanmax(
            np.where(np.isfinite(D_shoot[iu]), D_graph[iu] / D_shoot[iu], np.nan))),
        "fan_misses": misses,
        "opposing_lengths": [None if r is None else r.length for _, r in geos],
    }
    safe = "".join(ch if ch.isalnum() or ch in "-_" else "_" for ch in name)
    out = args.out or ROOT / "results" / f"metric_diagnostics_{safe}.png"
    plot_all(c, thetas, D_g, geos, out, summary, args.grid, args.tol)
    out.with_suffix(".json").write_text(json.dumps(summary, indent=2))
    print(json.dumps(summary, indent=2))
    print(f"wrote {out} and {out.with_suffix('.json')}")
    return summary


if __name__ == "__main__":
    main()
