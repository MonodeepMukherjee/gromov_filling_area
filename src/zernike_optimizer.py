r"""Zernike-expanded conformal metric on D^2, optimized against boundary-distance constraints.

Setting. A conformal metric g = e^{2u} (dx^2 + dy^2) on the closed unit disk fills the round
circle of length 2 pi if d_g(p, q) >= d_{S^1}(p, q) for all boundary points p, q. Here

    u(r, th) = u_base(r) + sum_{n <= N, |m| <= n, n - |m| even} c_{n,m} Z_n^m(r, th),
    Z_n^m = R_n^|m|(r) cos(m th)  (m >= 0),     Z_n^m = R_n^|m|(r) sin(|m| th)  (m < 0),

with the standard (unnormalized, |Z| <= 1) radial polynomials and N = 8 by default
(45 coefficients). Values and gradients come from recurrences, not autodiff in x:

    R_n^m   = r (R_{n-1}^{|m-1|} + R_{n-1}^{m+1}) - R_{n-2}^m,       R_0^0 = 1,
    R_n^m'  = R_{n-1}^{|m-1|} + R_{n-1}^{m+1} + r (R_{n-1}^{|m-1|}' + R_{n-1}^{m+1}') - R_{n-2}^m',
    S_n^m   = R_n^m / r = R_{n-1}^{|m-1|} + R_{n-1}^{m+1} - S_{n-2}^m   (m >= 1, no 1/r),

and cos/sin(m th) by the angle-addition recurrence from (x, y) / r. Then
d_x = cos th d_r - sin th (1/r) d_th and d_y = sin th d_r + cos th (1/r) d_th, where the
(1/r) d_th terms use S, so grad u is a polynomial evaluation with no singularity at r = 0.

The analytic grad u is used twice:
  * a Dirichlet smoothness term  smooth * iint |grad(u - u_base)|^2  in the loss, and
  * the exact cross-check: candidates are re-tested by shooting geodesics with
    src/geodesic_integrator.py, whose geodesic ODE needs grad u.

Objective (JAX autograd over c, optax Adam), as in src/siren_optimizer.py:

    loss = Area(g) + mu * mean relu(1 - d_g / d_{S^1})^2 + smooth * Dirichlet,

with d_g from grid Dijkstra plus Danskin gradients (paths fixed between refreshes), and mu
ramped geometrically.

Candidates. Scaling g by lambda^2 scales distances by lambda and area by lambda^2. So the
smallest rescaling that satisfies every boundary-distance bound has area

    A_norm = Area(g) * lambda^2,   lambda = max_{p != q} d_{S^1}(p, q) / d_g(p, q).

"Area(g) < 2 pi while preserving the distance bounds" is therefore exactly A_norm < 2 pi.
Every ``check_every`` steps a fresh Dijkstra computes A_norm. When it is below 2 pi, the
metric is logged as a candidate (JSONL with its coefficients) and, if it is a new best,
plotted. Each candidate is then cross-checked by geodesic shooting. A shot geodesic from p
that exits at q has length L >= d_g(p, q), so d_{S^1}(p, q) / L is a valid lower bound on
the true lambda. If area * lambda_shoot^2 >= 2 pi the candidate is REFUTED.

Caveat (read before trusting a result). Disk fillings are settled: the round hemisphere,
of area 2 pi, is the minimizer (Ivanov). So no disk metric has A_norm < 2 pi, and every
candidate here is a discretization artifact. Graph paths are polygonal and overestimate
d_g, which makes the bounds too easy to meet. The hemisphere start is itself a "candidate"
on the graph (lambda slightly < 1). A candidate that survives shooting has only not been
refuted by the sampled geodesics. It is not a counterexample.

Usage:
    .venv/bin/python src/zernike_optimizer.py --steps 1500 --n-grid 48 --plot
"""

from __future__ import annotations

import argparse
import json
import sys
import time
from dataclasses import asdict, dataclass
from pathlib import Path

import jax
import jax.numpy as jnp
import numpy as np
import optax

sys.path.insert(0, str(Path(__file__).resolve().parent))
from geodesic_integrator import ConformalMetric, boundary_geodesic  # noqa: E402
from siren_optimizer import DiskGraph, _pad, disk_quadrature  # noqa: E402

TWO_PI = 2.0 * np.pi
ROOT = Path(__file__).resolve().parent.parent


# ---------------------------------------------------------------- Zernike basis

def zernike_indices(n_max: int) -> list[tuple[int, int]]:
    """(n, m) pairs in OSA/ANSI order j = (n (n + 2) + m) / 2."""
    return [(n, m) for n in range(n_max + 1) for m in range(-n, n + 1, 2)]


def _radial_tables(r, n_max: int, xp):
    """R[n][m], dR/dr[n][m] and S[n][m] = R/r (m >= 1) for 0 <= n, m <= n_max + 1."""
    zero = xp.zeros_like(r)
    one = xp.ones_like(r)
    size = n_max + 2
    R = [[zero] * size for _ in range(size)]
    dR = [[zero] * size for _ in range(size)]
    S = [[zero] * size for _ in range(size)]
    R[0][0] = one
    for n in range(1, n_max + 1):
        for m in range(n % 2, n + 1, 2):
            a, b = abs(m - 1), m + 1
            prev = R[n - 2][m] if n >= 2 else zero
            dprev = dR[n - 2][m] if n >= 2 else zero
            R[n][m] = r * (R[n - 1][a] + R[n - 1][b]) - prev
            dR[n][m] = (R[n - 1][a] + R[n - 1][b]
                        + r * (dR[n - 1][a] + dR[n - 1][b]) - dprev)
            if m >= 1:
                sprev = S[n - 2][m] if n >= 2 else zero
                S[n][m] = R[n - 1][a] + R[n - 1][b] - sprev
    return R, dR, S


def zernike_basis(x, n_max: int, xp=jnp, with_grad: bool = True):
    """Basis values Z (..., K) and, with with_grad, (dZ/dx, dZ/dy) at points x (..., 2).

    ``xp`` is jax.numpy (jit/autograd over the coefficients) or numpy (ODE right-hand sides).
    """
    px, py = x[..., 0], x[..., 1]
    r2 = px * px + py * py
    r = xp.sqrt(r2)
    pos = r > 0
    rs = xp.where(pos, r, 1.0)
    c1 = xp.where(pos, px / rs, 1.0)      # cos th; any fixed angle is fine at r = 0
    s1 = xp.where(pos, py / rs, 0.0)
    cos_m, sin_m = [xp.ones_like(r)], [xp.zeros_like(r)]
    for _ in range(n_max):
        c, s = cos_m[-1], sin_m[-1]
        cos_m.append(c * c1 - s * s1)
        sin_m.append(s * c1 + c * s1)
    R, dR, S = _radial_tables(r, n_max, xp)
    vals, gx, gy = [], [], []
    for n, m in zernike_indices(n_max):
        k = abs(m)
        ang, dang = (cos_m[k], -sin_m[k]) if m >= 0 else (sin_m[k], cos_m[k])
        vals.append(R[n][k] * ang)
        if with_grad:
            d_r = dR[n][k] * ang                  # d/dr
            d_t = k * S[n][k] * dang              # (1/r) d/dth
            gx.append(c1 * d_r - s1 * d_t)
            gy.append(s1 * d_r + c1 * d_t)
    Z = xp.stack(vals, axis=-1)
    if not with_grad:
        return Z
    return Z, (xp.stack(gx, axis=-1), xp.stack(gy, axis=-1))


def u_base(x, base: str, xp=jnp):
    """Base log-conformal factor and its gradient."""
    r2 = x[..., 0] ** 2 + x[..., 1] ** 2
    if base == "flat":
        z = xp.zeros_like(r2)
        return z, (z, z)
    if base == "hemisphere":
        s = -2.0 / (1.0 + r2)
        return xp.log(2.0 / (1.0 + r2)), (s * x[..., 0], s * x[..., 1])
    raise ValueError(f"unknown base {base!r}")


class ZernikeField:
    """u = u_base + Z c with precomputable basis matrices at fixed point sets."""

    def __init__(self, n_max: int, base: str) -> None:
        self.n_max, self.base = n_max, base
        self.indices = zernike_indices(n_max)

    @property
    def n_coeffs(self) -> int:
        return len(self.indices)

    def u(self, c, x, xp=jnp):
        Z = zernike_basis(x, self.n_max, xp, with_grad=False)
        return u_base(x, self.base, xp)[0] + Z @ c

    def grad_u(self, c, x, xp=jnp):
        """Analytic (du/dx, du/dy) from the recurrences."""
        _, (gx, gy) = zernike_basis(x, self.n_max, xp)
        _, (bx, by) = u_base(x, self.base, xp)
        return bx + gx @ c, by + gy @ c

    def metric(self, c: np.ndarray, name: str = "zernike") -> ConformalMetric:
        """Scalar numpy callables for src/geodesic_integrator.py."""
        c = np.asarray(c, dtype=np.float64)

        def u(x: float, y: float) -> float:
            return float(self.u(c, np.array([x, y]), np))

        def grad_u(x: float, y: float) -> tuple[float, float]:
            gx, gy = self.grad_u(c, np.array([x, y]), np)
            return float(gx), float(gy)

        return ConformalMetric(name, u, grad_u)


# ---------------------------------------------------------------- problem

@dataclass
class Config:
    n_max: int = 8           # radial degree N
    base: str = "hemisphere"
    n_grid: int = 48
    rho: float = 2.3
    n_quad: int = 3
    n_sources: int = 32
    n_r: int = 48
    n_theta: int = 96
    init_scale: float = 0.0  # std of random initial coefficients
    steps: int = 1500
    lr: float = 5e-3
    lr_final: float = 5e-4
    mu0: float = 10.0
    mu1: float = 1e4
    smooth: float = 1e-3     # weight of iint |grad(u - u_base)|^2
    refresh: int = 1
    log_every: int = 50
    check_every: int = 50    # fresh-Dijkstra candidate check period
    shoot_thetas: int = 12   # geodesic cross-check: boundary start points
    shoot_alphas: int = 15   #                       launch angles per start point
    shoot_rtol: float = 1e-8
    max_plots: int = 5
    threshold: float = TWO_PI  # log a candidate when A_norm < threshold
    seed: int = 0


class Problem:
    def __init__(self, cfg: Config) -> None:
        self.cfg = cfg
        self.field = ZernikeField(cfg.n_max, cfg.base)
        self.graph = g = DiskGraph.build(cfg.n_grid, cfg.rho, cfg.n_quad, cfg.n_sources)

        qp, qw = disk_quadrature(cfg.n_r, cfg.n_theta)
        qp = jnp.asarray(qp)
        self._qw = jnp.asarray(qw)
        self._q_base = u_base(qp, cfg.base)[0]
        self._q_Z, (self._q_gx, self._q_gy) = zernike_basis(qp, cfg.n_max)

        self._e_base = u_base(jnp.asarray(g.quad_pts), cfg.base)[0]
        self._e_Z = zernike_basis(jnp.asarray(g.quad_pts), cfg.n_max, with_grad=False)
        self._e_len = jnp.asarray(g.length)
        self._e_gw = jnp.asarray(g.quad_w)

        mask = g.target > 0
        self._mask = jnp.asarray(mask)
        self._target = jnp.asarray(np.where(mask, g.target, 1.0))
        self.edge_weights = jax.jit(self._edge_weights)
        self.area = jax.jit(self._area)
        self.dirichlet = jax.jit(self._dirichlet)
        self.value_and_grad = jax.jit(jax.value_and_grad(self._loss, has_aux=True))

    def _edge_weights(self, c):
        return self._e_len * (jnp.exp(self._e_base + self._e_Z @ c) @ self._e_gw)

    def _area(self, c):
        return jnp.sum(self._qw * jnp.exp(2.0 * (self._q_base + self._q_Z @ c)))

    def _dirichlet(self, c):
        gx, gy = self._q_gx @ c, self._q_gy @ c
        return jnp.sum(self._qw * (gx * gx + gy * gy))

    def path_distances(self, c, pair_ids, edge_ids):
        g = self.graph
        w = self._edge_weights(c)
        d = jax.ops.segment_sum(w[edge_ids], pair_ids, num_segments=g.n_pairs + 1)
        return d[: g.n_pairs].reshape(g.target.shape)

    def _loss(self, c, mu, pair_ids, edge_ids):
        area = self._area(c)
        d = self.path_distances(c, pair_ids, edge_ids)
        viol = jnp.where(self._mask, jax.nn.relu(1.0 - d / self._target), 0.0)
        pen = jnp.sum(viol**2) / jnp.sum(self._mask)
        lam = jnp.max(jnp.where(self._mask, self._target / jnp.maximum(d, 1e-12), 0.0))
        dir_e = self._dirichlet(c)
        loss = area + mu * pen + self.cfg.smooth * dir_e
        return loss, {"area": area, "pen": pen, "lam": lam, "dirichlet": dir_e}

    def boundary_distances(self, c) -> np.ndarray:
        w = np.asarray(self.edge_weights(c), dtype=np.float64)
        return self.graph.dijkstra(w, return_paths=False)

    def evaluate(self, c) -> dict:
        """Fresh Dijkstra: area, lambda, A_norm = area * lambda^2."""
        g = self.graph
        d = self.boundary_distances(c)
        mask = g.target > 0
        ratio = g.target[mask] / d[mask]
        lam = float(ratio.max())
        area = float(self.area(c))
        return {"area": area, "lambda": lam, "area_norm": area * lam * lam,
                "area_norm_over_2pi": area * lam * lam / TWO_PI,
                "max_violation": float(np.clip(1.0 - 1.0 / ratio, 0, None).max()),
                "n_violated": int((ratio > 1.0).sum())}

    def shoot_check(self, c, area: float, lam_graph: float) -> dict:
        """Exact refutation test: lower-bound lambda by shooting boundary geodesics."""
        cfg = self.cfg
        metric = self.field.metric(np.asarray(c))
        thetas = TWO_PI * (np.arange(cfg.shoot_thetas) + 0.5) / cfg.shoot_thetas
        alphas = np.linspace(-1.45, 1.45, cfg.shoot_alphas)
        lam, worst, n_ok = 0.0, None, 0
        for th in thetas:
            for al in alphas:
                res = boundary_geodesic(metric, th, al, method="DOP853",
                                        rtol=cfg.shoot_rtol, atol=1e-10, t_max=20.0)
                if not res.hit_boundary:
                    continue
                n_ok += 1
                q = np.arctan2(res.exit_point[1], res.exit_point[0])
                dq = abs((q - th + np.pi) % TWO_PI - np.pi)
                ratio = dq / res.length
                if ratio > lam:
                    lam, worst = ratio, {"theta": float(th), "alpha": float(al),
                                         "length": res.length, "d_S1": float(dq)}
        lam_lb = max(lam, lam_graph)
        a_lb = area * lam_lb**2
        return {"lambda_shoot": lam, "n_geodesics": n_ok, "worst_pair": worst,
                "area_norm_lower_bound": a_lb, "refuted": bool(a_lb >= TWO_PI * (1 - 1e-6))}


# ---------------------------------------------------------------- driver

def optimize(cfg: Config, out_dir: Path | None = None, plot: bool = False,
             verbose: bool = True) -> tuple[dict, np.ndarray, Problem]:
    prob = Problem(cfg)
    g = prob.graph
    K = prob.field.n_coeffs
    key = jax.random.PRNGKey(cfg.seed)
    c = cfg.init_scale * jax.random.normal(key, (K,))
    sched = optax.exponential_decay(cfg.lr, cfg.steps, cfg.lr_final / cfg.lr)
    opt = optax.adam(sched)
    state = opt.init(c)
    initial = prob.evaluate(c)
    history, candidates = [], []
    best_norm, n_plots = np.inf, 0
    cand_log = None
    if out_dir is not None:
        out_dir.mkdir(parents=True, exist_ok=True)
        cand_log = (out_dir / "candidates.jsonl").open("w")

    def check(step: int, c) -> None:
        """Fresh-Dijkstra candidate test; log, shoot-check and plot new bests."""
        nonlocal best_norm, n_plots
        ev = prob.evaluate(c)
        if ev["area_norm"] < cfg.threshold:
            cand = {"step": step, **ev, "coeffs": np.asarray(c).tolist()}
            if ev["area_norm"] < best_norm:
                best_norm = ev["area_norm"]
                cand["exact"] = prob.shoot_check(c, ev["area"], ev["lambda"])
                if plot and out_dir is not None and n_plots < cfg.max_plots:
                    png = out_dir / f"candidate_step{step:05d}.png"
                    plot_candidate(prob, np.asarray(c), cand, png)
                    cand["plot"] = str(png)
                    n_plots += 1
            candidates.append(cand)
            if cand_log is not None:
                cand_log.write(json.dumps(cand) + "\n")
                cand_log.flush()
            if verbose:
                ex = cand.get("exact")
                tag = ("" if ex is None else
                       f" exact LB={ex['area_norm_lower_bound']:.5f} "
                       f"{'REFUTED' if ex['refuted'] else 'not refuted'}")
                print(f"  candidate @ {step}: A_norm={ev['area_norm']:.5f}{tag}",
                      flush=True)

    t0 = time.time()
    pair_ids = edge_ids = None
    for step in range(cfg.steps):
        if pair_ids is None or step % cfg.refresh == 0:
            w = np.asarray(prob.edge_weights(c), dtype=np.float64)
            _, (pids, eids) = g.dijkstra(w)
            pair_ids, edge_ids = _pad(pids, eids, g.n_pairs)
        mu = cfg.mu0 * (cfg.mu1 / cfg.mu0) ** (step / max(cfg.steps - 1, 1))
        if step % cfg.check_every == 0:
            check(step, c)              # same parameters as the logged loss
        (loss, aux), grad = prob.value_and_grad(c, mu, pair_ids, edge_ids)
        updates, state = opt.update(grad, state, c)
        c = optax.apply_updates(c, updates)

        last = step == cfg.steps - 1
        if step % cfg.log_every == 0 or last:
            rec = {"step": step, "mu": mu, "loss": float(loss),
                   **{k: float(v) for k, v in aux.items()}}
            rec["area_norm"] = rec["area"] * rec["lam"] ** 2
            history.append(rec)
            if verbose:
                print(f"[{step:5d}] loss={rec['loss']:.5f} area={rec['area']:.5f} "
                      f"pen={rec['pen']:.2e} lam={rec['lam']:.4f} "
                      f"A_norm={rec['area_norm']:.5f} ({time.time() - t0:.1f}s)", flush=True)
    check(cfg.steps, c)                  # the returned (post-update) parameters
    if cand_log is not None:
        cand_log.close()
    final = prob.evaluate(c)
    final["exact"] = prob.shoot_check(c, final["area"], final["lambda"])
    surviving = [k for k in candidates if "exact" in k and not k["exact"]["refuted"]]
    result = {
        "config": asdict(cfg),
        "indices": prob.field.indices,
        "graph": {"n_nodes": g.n_nodes, "n_edges": len(g.i), "n_boundary": len(g.bd),
                  "n_sources": len(g.src)},
        "initial": initial,
        "final": final,
        "final_coeffs": np.asarray(c).tolist(),
        "n_candidates": len(candidates),
        "n_shoot_checked": sum("exact" in k for k in candidates),
        "n_not_refuted": len(surviving),
        "seconds": time.time() - t0,
        "history": history,
    }
    if any(k["area_norm"] < TWO_PI for k in candidates):
        result["note"] = ("A_norm < 2 pi on the graph is impossible for disk fillings "
                          "(Ivanov); these are discretization artifacts. 'Not refuted' "
                          "means only that the sampled geodesics found no shorter path.")
    return result, np.asarray(c), prob


# ---------------------------------------------------------------- plots

def _field_grid(prob: Problem, c: np.ndarray, n: int = 201):
    ax = np.linspace(-1, 1, n)
    gx, gy = np.meshgrid(ax, ax)
    x = np.stack([gx, gy], axis=-1)
    u = prob.field.u(c, x, np)
    gu = np.hypot(*prob.field.grad_u(c, x, np))
    out = gx**2 + gy**2 > 1.0
    du = u - u_base(x, "hemisphere", np)[0]
    for a in (u, gu, du):
        a[out] = np.nan
    return u, du, gu


def plot_candidate(prob: Problem, c: np.ndarray, cand: dict, path: Path) -> None:
    """Conformal factor, deviation from the hemisphere, |grad u| and d_g / d_S1."""
    import matplotlib
    matplotlib.use("Agg")
    import matplotlib.pyplot as plt

    u, du, gu = _field_grid(prob, c)
    g = prob.graph
    d = prob.boundary_distances(jnp.asarray(c))
    ratio = np.where(g.target > 0, d / np.where(g.target > 0, g.target, 1.0), np.nan)
    ext = (-1, 1, -1, 1)
    fig, axs = plt.subplots(1, 4, figsize=(19, 4.5))
    im = axs[0].imshow(np.exp(2 * u), extent=ext, origin="lower", cmap="viridis")
    axs[0].set_title("conformal factor e^{2u}")
    fig.colorbar(im, ax=axs[0])
    lim = np.nanmax(np.abs(du)) or 1.0
    im = axs[1].imshow(du, extent=ext, origin="lower", cmap="RdBu_r", vmin=-lim, vmax=lim)
    axs[1].set_title("u - u_hemisphere")
    fig.colorbar(im, ax=axs[1])
    im = axs[2].imshow(gu, extent=ext, origin="lower", cmap="magma")
    axs[2].set_title("|grad u| (analytic)")
    fig.colorbar(im, ax=axs[2])
    im = axs[3].imshow(ratio, aspect="auto", cmap="coolwarm_r", vmin=0.9, vmax=1.1,
                       extent=(0, 360, 360, 0))
    axs[3].set_xlabel("boundary point (deg)")
    axs[3].set_ylabel("source (deg)")
    axs[3].set_title("d_g / d_S1 (graph; < 1 violates)")
    fig.colorbar(im, ax=axs[3])
    ex = cand.get("exact", {})
    lb = ex.get("area_norm_lower_bound")
    sub = "" if lb is None else (f", exact LB {lb:.4f} "
                                 f"({'REFUTED' if ex['refuted'] else 'not refuted'})")
    fig.suptitle(f"step {cand['step']}: Area={cand['area']:.4f}, lambda={cand['lambda']:.4f}, "
                 f"A_norm={cand['area_norm']:.4f} (2 pi = {TWO_PI:.4f}){sub}")
    fig.tight_layout()
    fig.savefig(path, dpi=110)
    plt.close(fig)


def plot_run(prob: Problem, c: np.ndarray, result: dict, path: Path) -> None:
    import matplotlib
    matplotlib.use("Agg")
    import matplotlib.pyplot as plt

    u, du, _ = _field_grid(prob, c)
    fig, axs = plt.subplots(1, 3, figsize=(15, 4.5))
    im = axs[0].imshow(u, extent=(-1, 1, -1, 1), origin="lower", cmap="viridis")
    axs[0].set_title(f"u (Zernike N={prob.cfg.n_max}, base={prob.cfg.base})")
    fig.colorbar(im, ax=axs[0])
    lim = np.nanmax(np.abs(du)) or 1.0
    im = axs[1].imshow(du, extent=(-1, 1, -1, 1), origin="lower", cmap="RdBu_r",
                       vmin=-lim, vmax=lim)
    axs[1].set_title("u - u_hemisphere")
    fig.colorbar(im, ax=axs[1])
    h = result["history"]
    steps = [r["step"] for r in h]
    axs[2].plot(steps, [r["area"] for r in h], label="Area(g)")
    axs[2].plot(steps, [r["area_norm"] for r in h], label="A_norm = Area * lambda^2")
    axs[2].axhline(TWO_PI, color="k", ls="--", lw=1, label="2 pi")
    axs[2].set_xlabel("step")
    axs[2].legend()
    fig.tight_layout()
    fig.savefig(path, dpi=130)
    plt.close(fig)


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    defaults = Config()
    for name, val in asdict(defaults).items():
        flag = "--" + name.replace("_", "-")
        if name == "base":
            ap.add_argument(flag, default=val, choices=["flat", "hemisphere"])
        else:
            ap.add_argument(flag, type=type(val), default=val)
    ap.add_argument("--out", type=Path, default=ROOT / "benchmarks" / "zernike_optimizer")
    ap.add_argument("--plot", action="store_true", help="write run.png and candidate plots")
    args = ap.parse_args()
    cfg = Config(**{k: getattr(args, k) for k in asdict(defaults)})

    out_dir = args.out
    result, c, prob = optimize(cfg, out_dir=out_dir, plot=args.plot)
    out_dir.mkdir(parents=True, exist_ok=True)
    (out_dir / "result.json").write_text(json.dumps(result, indent=2))
    if args.plot:
        plot_run(prob, c, result, out_dir / "run.png")
    f = result["final"]
    print(f"final: area={f['area']:.5f} lambda={f['lambda']:.5f} A_norm={f['area_norm']:.5f} "
          f"(= {f['area_norm_over_2pi']:.4f} x 2 pi); exact lower bound "
          f"{f['exact']['area_norm_lower_bound']:.5f}")
    print(f"candidates: {result['n_candidates']} graph-level, "
          f"{result['n_shoot_checked']} shoot-checked, {result['n_not_refuted']} not refuted")
    if "note" in result:
        print("NOTE:", result["note"])
    print(f"wrote {out_dir}")


if __name__ == "__main__":
    main()
