"""Jordan-curve / conformal-disk numerics for the filling area conjecture.

Run under the RAM watchdog (CLAUDE.md):
  python3 scripts/memguard.py --max-gb 3 -- .venv/bin/python3 \
      scripts/jordan_curve_filling_compute.py --workers 2

Three experiments, all scale-free (normalized area  A_n = Area * pi^2 / D^2, where D is the
minimum antipodal boundary distance; the hemisphere has A_n = 2 pi exactly):

1. Planar Jordan curves (star / multi-scale "fractal-like" boundaries, length 2 pi):
   Theodorsen conformal map disk -> Int(J), area distortion check (pi sum n|a_n|^2 vs shoelace),
   discrete winding numbers and Gauss flux, Euclidean antipodal chords. This measures the
   chord-collapse obstruction proved in JordanCurveFillingBound.lean: min chord <= 2 < pi.
2. Adversarial conformal disk metrics e^{2u}|dz|^2 (Dijkstra on a polar graph, calibrated on
   the hemisphere): L-BFGS-B + differential evolution minimizing A_n.  Pu's inequality on the
   antipodal quotient RP^2 says A_n >= 2 pi for every disk, so this is a sanity test of the
   numerics, not new evidence.
3. Genus-g handle model (g = 0..9): the disk plus g thin handles modelled as "wormhole" edges
   of length l and collar circumference c (area c*l), optimized jointly.  Heuristic only.
"""
import argparse
import json
import os
import time
from multiprocessing import Pool

import numpy as np
from scipy.optimize import differential_evolution, minimize
from scipy.sparse import coo_matrix
from scipy.sparse.csgraph import dijkstra

TWO_PI = 2 * np.pi
OUT_JSON = "benchmarks/jordan_curve_filling_compute.json"

# ---------------------------------------------------------------- planar Jordan curves


def random_star_curve(rng, kind):
    """log r(theta) as a random trigonometric polynomial; returns r on a fine theta grid."""
    k = np.arange(2, 25)
    if kind == "smooth":
        amp = 0.25 * rng.random() * np.exp(-0.35 * (k - 2))
    else:  # multi-scale, Weierstrass-like spectrum k^-H
        amp = 0.12 * rng.random() * k ** (-rng.uniform(0.6, 1.2))
    a = amp * rng.standard_normal(k.size)
    b = amp * rng.standard_normal(k.size)
    th = np.linspace(0, TWO_PI, 2048, endpoint=False)
    logr = (a[:, None] * np.cos(k[:, None] * th) + b[:, None] * np.sin(k[:, None] * th)).sum(0)
    return th, np.exp(logr)


def arclength_resample(z, n):
    """Resample a closed polygon z (complex) uniformly by arclength and scale to length 2 pi."""
    seg = np.abs(np.diff(np.append(z, z[0])))
    s = np.concatenate([[0], np.cumsum(seg)])
    L = s[-1]
    t = np.linspace(0, L, n, endpoint=False)
    zz = np.append(z, z[0])
    w = np.interp(t, s, zz.real) + 1j * np.interp(t, s, zz.imag)
    w = w - w.mean()
    return w * (TWO_PI / L)


def polygon_length(z):
    return float(np.abs(np.diff(np.append(z, z[0]))).sum())


def shoelace(z):
    return 0.5 * float(np.sum(z.real * np.roll(z.imag, -1) - np.roll(z.real, -1) * z.imag))


def winding(z, pts):
    """Discrete winding numbers of the polygon z around each point (blocks of 4096 points)."""
    out = np.empty(pts.size)
    for i in range(0, pts.size, 4096):
        p = pts[i:i + 4096, None]
        d = z[None, :] - p
        ang = np.angle(np.roll(d, -1, axis=1) / d)
        out[i:i + 4096] = ang.sum(1) / TWO_PI
    return out


def theodorsen(th, r, n=512, iters=600, relax=0.3):
    """Conformal map f: D -> Int(J) for the star curve rho(theta)=r. Returns Taylor coeffs of f.

    theta(phi) = phi + K[log rho(theta(phi))], K = conjugate function (FFT).
    """
    phi = np.linspace(0, TWO_PI, n, endpoint=False)
    freq = np.fft.fftfreq(n, 1.0 / n)
    lr = lambda t: np.interp(np.mod(t, TWO_PI), th, np.log(r), period=TWO_PI)
    theta = phi.copy()
    res = np.inf
    for _ in range(iters):
        h = np.fft.fft(lr(theta))
        conj = np.real(np.fft.ifft(-1j * np.sign(freq) * h))
        new = phi + conj
        res = float(np.max(np.abs(new - theta)))
        theta = (1 - relax) * theta + relax * new
        if res < 1e-11:
            break
    # log(f(z)/z) = sum_{k>=0} c_k z^k with Re part log rho(theta(phi)) on |z| = 1
    h = np.fft.fft(lr(theta)) / n
    c = np.zeros(n // 2, complex)
    c[0] = h[0].real
    c[1:] = 2 * h[1:n // 2]
    # coefficients of g = log(f/z); f = z exp(g)
    return c, res


def eval_map(c, z):
    """f(z) and f'(z) from log(f/z) coefficients."""
    k = np.arange(c.size)
    zk = z[..., None] ** k
    g = (zk * c).sum(-1)
    gp = (k[1:] * c[1:] * z[..., None] ** (k[1:] - 1)).sum(-1)
    f = z * np.exp(g)
    fp = np.exp(g) * (1 + z * gp)
    return f, fp


def taylor_area(c, n=1024):
    """Area of f(D) = pi sum n|a_n|^2 using the coefficients of f = z exp(g)."""
    phi = np.linspace(0, TWO_PI, n, endpoint=False)
    f, _ = eval_map(c, np.exp(1j * phi))
    a = np.fft.fft(f) / n
    k = np.fft.fftfreq(n, 1.0 / n)
    return float(np.pi * np.sum(k[k > 0] * np.abs(a[k > 0]) ** 2))


def analyse_curve(args):
    seed, kind = args
    rng = np.random.default_rng(seed)
    th, r = random_star_curve(rng, kind)
    z = arclength_resample(r * np.exp(1j * th), 1024)
    n = z.size
    chords = np.abs(z - np.roll(z, -n // 2))
    area = shoelace(z)
    # winding / flux on a grid of the bounding box
    xs = np.linspace(z.real.min() - 0.2, z.real.max() + 0.2, 48)
    ys = np.linspace(z.imag.min() - 0.2, z.imag.max() + 0.2, 48)
    X, Y = np.meshgrid(xs, ys)
    w = winding(z[::4], (X + 1j * Y).ravel())
    cell = (xs[1] - xs[0]) * (ys[1] - ys[0])
    th0, r0 = th, r * TWO_PI / polygon_length(r * np.exp(1j * th))
    c, res = theodorsen(th0, r0)
    area_conf = taylor_area(c)
    return dict(seed=seed, kind=kind, area=area, area_winding=float(np.round(w).sum() * cell),
                wind_vals=sorted(set(np.round(w).astype(int).tolist())),
                min_chord=float(chords.min()), max_chord=float(chords.max()),
                mean_sq_chord=float((chords ** 2).mean()), area_conformal=area_conf,
                theodorsen_residual=res,
                An_chord=float(area * np.pi ** 2 / chords.min() ** 2))


# ---------------------------------------------------------------- conformal disk metrics


class PolarGraph:
    """Polar grid on the unit disk with 16-neighbour stencil (incl. knight moves)."""

    def __init__(self, nr=22, nt=64):
        self.nr, self.nt = nr, nt
        rr = np.linspace(0, 1, nr + 1)[1:]
        tt = np.linspace(0, TWO_PI, nt, endpoint=False)
        R, T = np.meshgrid(rr, tt, indexing="ij")
        self.z = np.concatenate([[0j], (R * np.exp(1j * T)).ravel()])
        idx = lambda i, j: 1 + i * nt + (j % nt)
        e = []
        for i in range(nr):
            for j in range(nt):
                for di, dj in [(0, 1), (1, 0), (1, 1), (1, -1), (1, 2), (1, -2), (2, 1),
                               (2, -1), (0, 2)]:
                    if i + di < nr:
                        e.append((idx(i, j), idx(i + di, j + dj)))
            if i == 0:
                pass
        for j in range(nt):
            e.append((0, idx(0, j)))
            e.append((0, idx(1, j)))
        e = np.array(e)
        self.e = e
        self.emid = 0.5 * (self.z[e[:, 0]] + self.z[e[:, 1]])
        self.elen = np.abs(self.z[e[:, 0]] - self.z[e[:, 1]])
        # area quadrature: annular cells around each ring radius
        edges = np.concatenate([[0], 0.5 * (rr[1:] + rr[:-1]), [1]])
        self.cell_r = 0.5 * (edges[1:] + edges[:-1])
        self.cell_a = np.pi * (edges[1:] ** 2 - edges[:-1] ** 2) / nt
        self.ring = (R * np.exp(1j * T))
        self.bnd = np.array([idx(nr - 1, j) for j in range(nt)])

    def distances(self, rho_fn, z_extra=()):
        w = rho_fn(self.emid) * self.elen
        rows, cols, vals = [self.e[:, 0]], [self.e[:, 1]], [w]
        for (a, b, l) in z_extra:
            rows.append(np.array([a])), cols.append(np.array([b])), vals.append(np.array([l]))
        N = self.z.size
        G = coo_matrix((np.concatenate(vals), (np.concatenate(rows), np.concatenate(cols))),
                       shape=(N, N)).tocsr()
        half = self.nt // 2
        D = dijkstra(G, directed=False, indices=self.bnd[:half])
        return np.array([D[j, self.bnd[j + half]] for j in range(half)])

    def area(self, rho_fn):
        Rc = self.cell_r[:, None] * np.exp(1j * np.linspace(0, TWO_PI, self.nt,
                                                            endpoint=False))[None, :]
        return float((rho_fn(Rc) ** 2 * self.cell_a[:, None]).sum())


def hemi_rho(z):
    return 2.0 / (1.0 + np.abs(z) ** 2)


NB_R, NB_K = 4, 3  # radial degree x angular modes


def make_rho(p):
    p = np.asarray(p).reshape(NB_R, 2 * NB_K + 1)

    def rho(z):
        r, t = np.abs(z), np.angle(z)
        u = np.zeros_like(r)
        for j in range(NB_R):
            rj = r ** j
            u = u + rj * p[j, 0]
            for k in range(1, NB_K + 1):
                u = u + rj * r ** k * (p[j, 2 * k - 1] * np.cos(k * t)
                                       + p[j, 2 * k] * np.sin(k * t))
        return hemi_rho(z) * np.exp(u)
    return rho


GRAPH = None
CAL = None


def init_worker():
    global GRAPH, CAL
    GRAPH = PolarGraph()
    D = GRAPH.distances(hemi_rho).min()
    CAL = (np.pi / D) ** 2  # graph paths overestimate D; hemisphere-calibrated factor


def normalized_area(p, handles=None):
    rho = make_rho(p)
    extra, handle_area = [], 0.0
    if handles is not None:
        for (a, b, l, c) in handles:
            extra.append((a, b, l))
            handle_area += c * l
    D = GRAPH.distances(rho, extra).min()
    A = GRAPH.area(rho)
    scale = np.pi ** 2 / D ** 2 / CAL  # undo graph bias measured on the hemisphere
    return (A + handle_area) * scale, A * scale, handle_area * scale


def adversarial_disk(seed):
    rng = np.random.default_rng(seed)
    dim = NB_R * (2 * NB_K + 1)
    x0 = 0.4 * rng.standard_normal(dim)
    traj = [normalized_area(x0)[0]]
    f = lambda x: normalized_area(x)[0]
    de = differential_evolution(f, [(-1.5, 1.5)] * dim, maxiter=12, popsize=6, seed=seed,
                                polish=False, x0=x0, tol=0, init="sobol",
                                callback=lambda xk, convergence=None: traj.append(f(xk)))
    res = minimize(f, de.x, method="L-BFGS-B", bounds=[(-2, 2)] * dim,
                   options=dict(maxiter=40, eps=1e-3),
                   callback=lambda xk: traj.append(f(xk)))
    return dict(seed=seed, traj=traj, best=float(res.fun), x=res.x.tolist())


def handle_model(args):
    """Genus g: optimize disk metric + g wormholes (endpoint nodes, length, collar width)."""
    g, seed, c_min = args
    rng = np.random.default_rng(seed)
    N = GRAPH.z.size
    dim = NB_R * (2 * NB_K + 1)

    def unpack(x):
        hs = []
        for h in range(g):
            a, b, l, c = x[dim + 4 * h: dim + 4 * h + 4]
            hs.append((int(a * (N - 1)), int(b * (N - 1)), l, c))
        return x[:dim], hs

    def f(x):
        p, hs = unpack(x)
        return normalized_area(p, hs)[0]

    bounds = [(-1.5, 1.5)] * dim + [(0, 1), (0, 1), (0.05, 3.0), (c_min, 1.0)] * g
    de = differential_evolution(f, bounds, maxiter=10, popsize=5, seed=seed, polish=False,
                                tol=0, init="sobol")
    p, hs = unpack(de.x)
    tot, planar, handle = normalized_area(p, hs)
    rho = make_rho(p)
    used = 0
    if g:
        D_with = GRAPH.distances(rho, [(a, b, l) for a, b, l, _ in hs])
        D_wo = GRAPH.distances(rho)
        used = int(np.sum(D_with < D_wo - 1e-9))
    return dict(g=g, seed=seed, c_min=c_min, total=float(tot), planar=float(planar),
                handle=float(handle), pairs_shortcut=used, rng=int(rng.integers(1)))


# ---------------------------------------------------------------- figures


def figures(curves, disk, genus, sample_curves):
    import matplotlib
    matplotlib.use("Agg")
    import matplotlib.pyplot as plt
    blue, orange, aqua, yellow, mag = "#257de0", "#f47230", "#00b894", "#f2a600", "#ee7fac"
    ink, ink2, red = "#191919", "#666666", "#c0392b"
    plt.rcParams.update({"axes.edgecolor": ink2, "axes.labelcolor": ink, "xtick.color": ink2,
                         "ytick.color": ink2, "axes.spines.top": False,
                         "axes.spines.right": False, "font.size": 9})
    os.makedirs("docs/figures", exist_ok=True)

    # (a) adversarial trajectories
    fig, (a1, a2) = plt.subplots(1, 2, figsize=(11, 4.4), dpi=300)
    for i, d in enumerate(disk):
        a1.plot(d["traj"], lw=1.2, color=blue, alpha=0.55, label="DE → L-BFGS-B run"
                if i == 0 else None)
    a1.axhline(TWO_PI, color=red, ls="--", lw=1.5, label="2π (hemisphere; Pu bound)")
    a1.set_xlabel("optimizer stage (DE generations, then L-BFGS-B steps)")
    a1.set_ylabel("normalized area  Area·π²/D²")
    a1.set_title("Adversarial conformal disk metrics (hemisphere-calibrated)", color=ink)
    a1.legend(frameon=False)
    kinds = np.array([c["kind"] for c in curves])
    for kind, col in [("smooth", blue), ("fractal", orange)]:
        sel = [c for c in curves if c["kind"] == kind]
        a2.scatter([c["min_chord"] for c in sel], [c["An_chord"] for c in sel], s=8,
                   color=col, alpha=0.5, label=f"{kind} Jordan curves (n={len(sel)})")
    a2.axvline(2, color=ink2, ls=":", lw=1.2, label="min chord = 2 (circle)")
    a2.axhline(np.pi ** 3 / 4, color=aqua, ls="-.", lw=1.2, label="circle  π³/4")
    a2.axhline(TWO_PI, color=red, ls="--", lw=1.5, label="2π")
    a2.set_xlabel("min antipodal Euclidean chord (length-2π curves)")
    a2.set_ylabel("Area·π²/(min chord)²")
    a2.set_yscale("log")
    a2.set_title(f"Planar Jordan curves: chord collapse (max min-chord "
                 f"{max(c['min_chord'] for c in curves):.3f} < π)", color=ink)
    a2.legend(frameon=False, fontsize=7)
    del kinds
    fig.tight_layout()
    fig.savefig("docs/figures/jordan_curve_adversarial_minimization.png", dpi=300)
    plt.close(fig)

    # (b) conformal pullbacks
    fig, axes = plt.subplots(1, len(sample_curves), figsize=(4.2 * len(sample_curves), 4.4),
                             dpi=300)
    for ax, (title, th, r) in zip(axes, sample_curves):
        r = r * TWO_PI / polygon_length(r * np.exp(1j * th))
        c, res = theodorsen(th, r)
        R, T = np.meshgrid(np.linspace(0, 0.995, 90), np.linspace(0, TWO_PI, 240))
        f, fp = eval_map(c, R * np.exp(1j * T))
        pcm = ax.pcolormesh(f.real, f.imag, np.abs(fp) ** 2, shading="gouraud", cmap="Blues")
        for rr in np.linspace(0.2, 0.99, 6):
            w, _ = eval_map(c, rr * np.exp(1j * np.linspace(0, TWO_PI, 400)))
            ax.plot(w.real, w.imag, color="white", lw=0.5)
        for tt in np.linspace(0, TWO_PI, 16, endpoint=False):
            w, _ = eval_map(c, np.linspace(0, 0.995, 80) * np.exp(1j * tt))
            ax.plot(w.real, w.imag, color="white", lw=0.5)
        z = arclength_resample(r * np.exp(1j * th), 1024)
        xs = np.linspace(z.real.min() - 0.3, z.real.max() + 0.3, 120)
        ys = np.linspace(z.imag.min() - 0.3, z.imag.max() + 0.3, 120)
        X, Y = np.meshgrid(xs, ys)
        W = winding(z[::2], (X + 1j * Y).ravel()).reshape(X.shape)
        ax.contour(X, Y, W, levels=[0.5], colors=ink, linewidths=1.2)
        ch = np.abs(z - np.roll(z, -512))
        jmin = int(np.argmin(ch[:512]))
        for j in range(0, 512, 64):
            ax.plot([z[j].real, z[j + 512].real], [z[j].imag, z[j + 512].imag],
                    color=yellow, lw=0.8)
        ax.plot([z[jmin].real, z[jmin + 512].real], [z[jmin].imag, z[jmin + 512].imag],
                color=orange, lw=2, label=f"shortest antipodal chord {ch.min():.3f}")
        ax.set_aspect("equal")
        ax.set_title(f"{title}\nArea={shoelace(z):.3f}, conformal π∑n|aₙ|²="
                     f"{taylor_area(c):.3f}", color=ink, fontsize=8)
        ax.legend(frameon=False, fontsize=7, loc="lower left")
        fig.colorbar(pcm, ax=ax, shrink=0.7, label="|f′|² (area density)")
    fig.suptitle("Carathéodory/Riemann maps D → Int(J) (Theodorsen), winding = 1 contour "
                 "(black), antipodal chords", color=ink)
    fig.tight_layout()
    fig.savefig("docs/figures/jordan_interior_conformal_density.png", dpi=300)
    plt.close(fig)

    figure_genus(genus)


def figure_genus(genus):
    """Figure (c); also callable alone via --replot-genus from the saved JSON."""
    import matplotlib
    matplotlib.use("Agg")
    import matplotlib.pyplot as plt
    blue, orange, ink, ink2, red = "#257de0", "#f47230", "#191919", "#666666", "#c0392b"
    fig, (b1, b2) = plt.subplots(1, 2, figsize=(11, 4.4), dpi=300)
    gs = sorted({h["g"] for h in genus})
    for cm, col, mk in [(min(h["c_min"] for h in genus), blue, "o"),
                        (max(h["c_min"] for h in genus), orange, "s")]:
        best = [min((h for h in genus if h["g"] == g and h["c_min"] == cm),
                    key=lambda h: h["total"]) for g in gs]
        b1.plot(gs, [b["total"] for b in best], marker=mk, color=col, lw=2,
                label=f"total, collar c ≥ {cm}")
        b1.plot(gs, [b["planar"] for b in best], marker=mk, color=col, lw=1, ls=":",
                label=f"planar part, c ≥ {cm}")
        b2.scatter([b["planar"] for b in best], [b["handle"] for b in best], color=col,
                   marker=mk, s=40, label=f"c ≥ {cm}")
        for b in best:
            b2.annotate(str(b["g"]), (b["planar"], b["handle"]), fontsize=7, color=ink2,
                        xytext=(3, 3), textcoords="offset points")
    b1.axhline(TWO_PI, color=red, ls="--", lw=1.5, label="2π")
    b1.set_xlabel("genus g (number of handles)")
    b1.set_ylabel("normalized area")
    b1.set_xticks(gs)
    b1.set_title("Best found per genus (heuristic wormhole-handle model)", color=ink)
    b1.legend(frameon=False, fontsize=7)
    b2.plot([0, TWO_PI], [TWO_PI, 0], color=red, ls="--", lw=1.5,
            label="planar + handle = 2π")
    b2.set_xlabel("planar Jordan-disk area (normalized)")
    b2.set_ylabel("handle collar area (normalized)")
    b2.set_xlim(left=0)
    b2.set_ylim(bottom=0)
    b2.set_title("Dichotomy plane: labels = g", color=ink)
    b2.legend(frameon=False, fontsize=7)
    fig.tight_layout()
    fig.savefig("docs/figures/jordan_genus0_9_handle_dichotomy.png", dpi=300)
    plt.close(fig)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--workers", type=int, default=2)
    ap.add_argument("--curves", type=int, default=4000)
    ap.add_argument("--disk-runs", type=int, default=6)
    ap.add_argument("--genus-seeds", type=int, default=1)
    ap.add_argument("--replot-genus", action="store_true",
                    help="redraw figure (c) from the saved JSON without recomputing")
    a = ap.parse_args()
    if a.replot_genus:
        with open(OUT_JSON) as fh:
            figure_genus(json.load(fh)["genus_rows"])
        return
    workers = min(a.workers, 2)  # CLAUDE.md RAM budget
    t0 = time.time()
    jobs = [(s, "smooth" if s % 2 == 0 else "fractal") for s in range(a.curves)]
    with Pool(workers, initializer=init_worker) as pool:
        curves = pool.map(analyse_curve, jobs, chunksize=50)
        print(f"[curves] {len(curves)} done in {time.time() - t0:.0f}s", flush=True)
        disk = pool.map(adversarial_disk, range(a.disk_runs))
        print(f"[disk] best {[round(d['best'], 4) for d in disk]}", flush=True)
        gjobs = [(g, s, cm) for g in range(10) for s in range(a.genus_seeds)
                 for cm in (0.05, 0.3)]
        genus = pool.map(handle_model, gjobs, chunksize=1)
        print(f"[genus] done in {time.time() - t0:.0f}s", flush=True)
    init_worker()
    good = [c for c in curves if c["theodorsen_residual"] < 1e-8]
    summary = dict(
        n_curves=len(curves), theodorsen_converged=len(good),
        max_min_chord=max(c["min_chord"] for c in curves),
        max_mean_sq_chord=max(c["mean_sq_chord"] for c in curves),
        max_area=max(c["area"] for c in curves),
        min_An_chord=min(c["An_chord"] for c in curves),
        max_rel_conformal_area_err=max(abs(c["area_conformal"] / c["area"] - 1) for c in good),
        max_winding_area_err=max(abs(c["area_winding"] - c["area"]) for c in curves),
        winding_values=sorted({v for c in curves for v in c["wind_vals"]}),
        graph_calibration=CAL,
        disk_best=min(d["best"] for d in disk),
        genus_best={g: min(h["total"] for h in genus if h["g"] == g) for g in range(10)},
        genus_rows=genus, seconds=time.time() - t0)
    os.makedirs("benchmarks", exist_ok=True)
    with open(OUT_JSON, "w") as fh:
        json.dump(summary, fh, indent=1)
    print(json.dumps({k: v for k, v in summary.items() if k != "genus_rows"}, indent=1))
    rng = np.random.default_rng(7)
    samples = [("smooth star", *random_star_curve(np.random.default_rng(10), "smooth")),
               ("multi-scale", *random_star_curve(np.random.default_rng(11), "fractal")),
               ("non-convex 5-lobe", np.linspace(0, TWO_PI, 2048, endpoint=False),
                np.exp(0.28 * np.cos(5 * np.linspace(0, TWO_PI, 2048, endpoint=False))))]
    del rng
    figures(curves, disk, genus, samples)
    print("[figures] written to docs/figures/")


if __name__ == "__main__":
    main()
