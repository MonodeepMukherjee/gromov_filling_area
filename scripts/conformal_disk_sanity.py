"""Sanity benchmark: radial conformal fillings of the round circle recover the hemisphere (2 pi).

Setting. A Riemannian metric g = e^{2u} (dx^2 + dy^2) on the closed unit disk D^2 is a filling
of the round circle of length 2 pi if d_g(p, q) >= d_{S^1}(p, q) for all boundary points p, q.
For disk fillings the filling area conjecture is a theorem (Ivanov), with the round
hemisphere as the minimizer. Stereographic projection writes the hemisphere as

    u_hemi(r) = log(2 / (1 + r^2)),   area = 2 pi,   d_g = d_{S^1} on the boundary.

So this script cannot discover anything new; it checks that a distance / area pipeline
recovers 2 pi and that a local search around the hemisphere cannot beat it. Use it as a
calibration before trusting any non-disk or non-radial search.

Parametrization (centred at the known answer):

    u(r) = u_hemi(r) + sum_{k=1}^{K} c_k r^{2k},   c = 0 is the hemisphere.

Penalty-free objective. Scaling g by lambda^2 multiplies distances by lambda and area by
lambda^2, so the smallest feasible rescaling of any u has area

    A_norm(u) = A(u) * lambda(u)^2,   lambda(u) = sup_{p != q on S^1} d_{S^1}(p, q) / d_g(p, q),

which is scale invariant (a constant c_0 would be redundant) and needs no penalty weight.

Exact boundary distances (radial metrics). With f(r) = r e^{u(r)}, Clairaut's relation
f(r) sin(psi) = c holds along geodesics. A chord entering from S^1 with impact c in
(0, f(1)) turns at r*(c) = sup{r < 1 : f(r) <= c} and returns to S^1 after

    theta(c) = 2 int_{r*}^1 c dr / (r sqrt(f^2 - c^2)),
    L(c)     = 2 int_{r*}^1 e^u f dr / sqrt(f^2 - c^2).

A shortest path between boundary points is a chain of such chords and boundary arcs (an arc
of angle a has length e^{u(1)} a). For a chain, D <= sum D_i (triangle inequality on S^1)
and d = sum d_i, so D / d <= max_i D_i / d_i (mediant). Every chord and arc is also a curve,
so its ratio is a lower bound for lambda. Hence, exactly,

    lambda(u) = max( e^{-u(1)}, sup_c D(theta(c)) / L(c) ),   D(t) = dist_{S^1}(0, t).

The sup over c is taken on a clustered grid and refined by a bounded scalar search; the
integrals use t^2-substituted composite Gauss-Legendre (regular at the turning point).

Cross-check. ``--graph-check RINGS`` also scores metrics with a Dijkstra graph on a polar
point cloud (the original approach). That graph overestimates curved interior geodesics by
~1-3% (measured against exact sphere distances) while measuring the boundary-ring polygon
almost exactly, so it reports interior-shrinking perturbations of the hemisphere as feasible
and "beats" 2 pi by ~0.15%. The exact solver rejects them.
"""

from __future__ import annotations

import argparse
import json
import time
from collections.abc import Callable
from pathlib import Path

import numpy as np
import scipy.optimize as opt
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import dijkstra
from scipy.spatial import cKDTree

TWO_PI = 2.0 * np.pi
# perturbation that the 30-ring graph scores at ~6.2734 < 2 pi (found by Nelder-Mead on it)
GRAPH_SPURIOUS = [-0.0122, 0.0023, 0.0076]


def _gl(n: int, a: float, b: float) -> tuple[np.ndarray, np.ndarray]:
    x, w = np.polynomial.legendre.leggauss(n)
    return 0.5 * (b - a) * (x + 1.0) + a, 0.5 * (b - a) * w


def _composite(breaks: list[float], n: int) -> tuple[np.ndarray, np.ndarray]:
    parts = [_gl(n, a, b) for a, b in zip(breaks[:-1], breaks[1:])]
    return np.concatenate([p[0] for p in parts]), np.concatenate([p[1] for p in parts])


AREA_R, AREA_W = _gl(256, 0.0, 1.0)
# nodes in t for r = r* + (1 - r*) t^2, clustered toward the turning point t = 0
CHORD_T, CHORD_W = _composite([0.0, 1e-3, 1e-2, 0.05, 0.2, 0.5, 1.0], 24)

UFn = Callable[[np.ndarray], np.ndarray]  # u as a function of r


def u_hemi(r2: np.ndarray) -> np.ndarray:
    return np.log(2.0 / (1.0 + r2))


def u_of(coeffs: np.ndarray, r2: np.ndarray) -> np.ndarray:
    u = u_hemi(r2)
    for k, c in enumerate(coeffs, start=1):
        u = u + c * r2**k
    return u


def perturbed(coeffs) -> UFn:
    cs = np.asarray(coeffs, dtype=float)
    return lambda r: u_of(cs, r * r)


def area(u: UFn) -> float:
    r = AREA_R
    return float(TWO_PI * np.sum(AREA_W * np.exp(2.0 * u(r)) * r))


class RadialMetric:
    """Exact chord geometry of g = e^{2u(r)} |dz|^2 via Clairaut's relation."""

    R_GRID = np.linspace(0.0, 1.0, 4001)

    def __init__(self, u: UFn) -> None:
        self.u = u
        self.f_grid = self.f(self.R_GRID)
        self.f1 = float(self.f_grid[-1])
        self.u1 = float(u(np.array(1.0)))

    def f(self, r: np.ndarray) -> np.ndarray:
        return r * np.exp(self.u(r))

    def turning_radius(self, c: np.ndarray) -> np.ndarray:
        """r*(c) = sup{r < 1 : f(r) <= c}, bracketed on R_GRID then bisected."""
        below = self.f_grid[None, :-1] <= c[:, None]
        last = below.shape[1] - 1 - np.argmax(below[:, ::-1], axis=1)
        lo, hi = self.R_GRID[last], self.R_GRID[last + 1]
        for _ in range(48):
            mid = 0.5 * (lo + hi)
            ok = self.f(mid) <= c
            lo, hi = np.where(ok, mid, lo), np.where(ok, hi, mid)
        return lo

    def chords(self, c: np.ndarray) -> tuple[np.ndarray, np.ndarray]:
        """Angular span theta(c) and g-length L(c) of the chord with impact c."""
        c = np.atleast_1d(np.asarray(c, dtype=float))
        rs = self.turning_radius(c)[:, None]
        t = CHORD_T[None, :]
        r = rs + (1.0 - rs) * t * t
        jac = 2.0 * (1.0 - rs) * t
        fr = self.f(r)
        root = np.sqrt(np.maximum(fr * fr - c[:, None] ** 2, 1e-300))
        theta = 2.0 * np.sum(CHORD_W * jac * c[:, None] / (r * root), axis=1)
        length = 2.0 * np.sum(CHORD_W * jac * np.exp(self.u(r)) * fr / root, axis=1)
        return theta, length

    def chord_ratio(self, c: np.ndarray) -> np.ndarray:
        theta, length = self.chords(c)
        t = np.mod(theta, TWO_PI)
        return np.minimum(t, TWO_PI - t) / length

    def scale(self, n_grid: int = 600) -> tuple[float, float]:
        """lambda(u) and the maximizing impact c (nan when the boundary arc binds)."""
        s = 0.5 * (1.0 - np.cos(np.linspace(0.0, np.pi, n_grid)))  # clustered at both ends
        c = self.f1 * (1e-4 + (1.0 - 2e-4) * s)
        ratios = self.chord_ratio(c)
        k = int(np.argmax(ratios))
        a, b = c[max(k - 1, 0)], c[min(k + 1, n_grid - 1)]
        res = opt.minimize_scalar(lambda x: -self.chord_ratio(np.array([x]))[0],
                                  bounds=(a, b), method="bounded", options={"xatol": 1e-12})
        best_c, best = (res.x, -res.fun) if -res.fun > ratios[k] else (c[k], ratios[k])
        # c -> 0 limit: the diameter, theta = pi, L = 2 int_0^1 e^u dr
        diameter = np.pi / (2.0 * float(np.sum(AREA_W * np.exp(self.u(AREA_R)))))
        if diameter > best:
            best_c, best = 0.0, diameter
        arc = float(np.exp(-self.u1))
        return (arc, float("nan")) if arc >= best else (float(best), float(best_c))


def evaluate(u: UFn) -> dict:
    m = RadialMetric(u)
    lam, c_star = m.scale()
    a = area(u)
    return {"area": a, "lambda": lam, "area_norm": a * lam * lam, "binding_c": c_star,
            "f_monotone": bool(np.all(np.diff(m.f_grid) > 0))}


# ---------------------------------------------------------------- graph cross-check


class PolarGraph:
    """Dijkstra on a polar cloud (outer ring on S^1), chords within rho * h."""

    def __init__(self, n_rings: int, rho: float = 3.5, n_sources: int = 48) -> None:
        h = 1.0 / n_rings
        pts, ring = [np.zeros((1, 2))], [np.zeros(1, dtype=int)]
        for k in range(1, n_rings + 1):
            m = max(6, int(round(TWO_PI * k)))
            th = TWO_PI * (np.arange(m) + 0.5 * (k % 2)) / m
            pts.append(k * h * np.column_stack([np.cos(th), np.sin(th)]))
            ring.append(np.full(m, k))
        self.pts = np.vstack(pts)
        self.bd = np.flatnonzero(np.concatenate(ring) == n_rings)
        ang = np.mod(np.arctan2(self.pts[self.bd, 1], self.pts[self.bd, 0]), TWO_PI)
        self.src = np.arange(0, len(self.bd), max(1, len(self.bd) // n_sources))
        pairs = cKDTree(self.pts).query_pairs(rho * h, output_type="ndarray")
        self.i, self.j = pairs[:, 0], pairs[:, 1]
        p, q = self.pts[self.i], self.pts[self.j]
        self.length = np.linalg.norm(q - p, axis=1)
        gt, self.gw = _gl(4, 0.0, 1.0)
        quad = p[:, None, :] + gt[None, :, None] * (q - p)[:, None, :]
        self.quad_r = np.sqrt(np.sum(quad**2, axis=2))
        diff = np.abs(ang[self.src, None] - ang[None, :])
        self.target = np.minimum(diff, TWO_PI - diff)
        self.n_nodes = len(self.pts)

    def _graph(self, u: UFn) -> csr_matrix:
        w = self.length * (np.exp(u(self.quad_r)) @ self.gw)
        return csr_matrix((w, (self.i, self.j)), shape=(self.n_nodes, self.n_nodes))

    def boundary_distances(self, u: UFn) -> np.ndarray:
        """Graph distances from the source boundary nodes to every boundary node."""
        return dijkstra(self._graph(u), directed=False, indices=self.bd[self.src])[:, self.bd]

    def area_norm(self, u: UFn) -> float:
        d = self.boundary_distances(u)
        mask = self.target > 0
        lam = float((self.target[mask] / d[mask]).max())
        return area(u) * lam * lam

    def interior_error(self, min_dist: float = 0.3) -> float:
        """Max relative overestimate of exact hemisphere distances over all node pairs."""
        r2 = np.sum(self.pts**2, axis=1)
        x, y = self.pts[:, 0], self.pts[:, 1]
        sph = np.column_stack([2 * x, 2 * y, 1 - r2]) / (1 + r2)[:, None]
        srcs = np.linspace(0, self.n_nodes - 1, 64).astype(int)
        d = dijkstra(self._graph(perturbed([])), directed=False, indices=srcs)
        exact = np.arccos(np.clip(sph[srcs] @ sph.T, -1.0, 1.0))
        mask = exact > min_dist
        return float((d[mask] / exact[mask]).max() - 1.0)


# ---------------------------------------------------------------- driver


def optimize(n_coeffs: int, n_random: int, seed: int, maxiter: int) -> dict:
    rng = np.random.default_rng(seed)
    starts = [np.zeros(n_coeffs)] + [rng.normal(0.0, 0.5, n_coeffs) for _ in range(n_random)]
    runs = []
    for x0 in starts:
        res = opt.minimize(lambda c: evaluate(perturbed(c))["area_norm"], x0,
                           method="Nelder-Mead",
                           options={"maxiter": maxiter, "xatol": 1e-6, "fatol": 1e-10})
        runs.append({"x0": x0.tolist(), "coeffs": res.x.tolist(), "area_norm": float(res.fun),
                     "nit": int(res.nit)})
    return {"runs": runs, "best": min(runs, key=lambda r: r["area_norm"])}


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--coeffs", type=int, default=3, help="number of r^{2k} perturbations")
    ap.add_argument("--random-starts", type=int, default=6)
    ap.add_argument("--maxiter", type=int, default=600)
    ap.add_argument("--seed", type=int, default=0)
    ap.add_argument("--tol", type=float, default=1e-6, help="allowed relative undershoot")
    ap.add_argument("--graph-check", type=int, default=0, metavar="RINGS",
                    help="also score with the Dijkstra graph at this many rings (0 = off)")
    ap.add_argument("--out", type=Path, default=Path("benchmarks/conformal_disk_sanity.json"))
    args = ap.parse_args()
    t0 = time.time()

    hemi = evaluate(perturbed([]))
    flat = evaluate(lambda r: np.zeros_like(r))
    checks = {"hemisphere_area_norm": hemi["area_norm"],
              "hemisphere_rel_err": hemi["area_norm"] / TWO_PI - 1.0,
              "flat_area_norm": flat["area_norm"],
              "flat_rel_err": flat["area_norm"] / (np.pi**3 / 4.0) - 1.0}
    print(f"hemisphere A_norm = {checks['hemisphere_area_norm']:.10f}"
          f"  (rel err {checks['hemisphere_rel_err']:+.1e}, exact 2 pi)")
    print(f"flat disk  A_norm = {checks['flat_area_norm']:.10f}"
          f"  (rel err {checks['flat_rel_err']:+.1e}, exact pi^3/4)")

    result = optimize(args.coeffs, args.random_starts, args.seed, args.maxiter)
    for r in result["runs"]:
        print(f"  start {np.round(r['x0'], 3)} -> A_norm={r['area_norm']:.10f}"
              f"  coeffs={np.round(r['coeffs'], 6)}  nit={r['nit']}")
    best = result["best"]
    gap = best["area_norm"] / TWO_PI - 1.0
    passed = bool(gap >= -args.tol and abs(checks["hemisphere_rel_err"]) <= args.tol
                  and abs(checks["flat_rel_err"]) <= args.tol)
    print(f"best A_norm = {best['area_norm']:.10f}  (vs 2 pi: {gap:+.2e}, tol -{args.tol:g})")

    spurious = evaluate(perturbed(GRAPH_SPURIOUS[: args.coeffs]))
    print(f"graph-spurious perturbation {GRAPH_SPURIOUS[: args.coeffs]}: exact A_norm = "
          f"{spurious['area_norm']:.6f} (binding chord c = {spurious['binding_c']:.4f})")

    graph = None
    if args.graph_check:
        g = PolarGraph(args.graph_check)
        su = perturbed(GRAPH_SPURIOUS[: args.coeffs])
        graph = {"rings": args.graph_check, "interior_dist_error": g.interior_error(),
                 "hemisphere_area_norm": g.area_norm(perturbed([])),
                 "spurious_area_norm": g.area_norm(su)}
        print(f"graph ({args.graph_check} rings): interior distance error "
              f"{graph['interior_dist_error']:.2%}, hemisphere "
              f"{graph['hemisphere_area_norm']:.6f}, spurious {graph['spurious_area_norm']:.6f}")

    print("[PASS] hemisphere and flat disk recovered; no radial perturbation beats 2 pi"
          if passed else "[FAIL] a check or the optimizer undershot: inspect the report")
    out = {"description": "radial conformal disk fillings of S^1, exact Clairaut distances",
           "n_coeffs": args.coeffs, "checks": checks, "optimization": result,
           "relative_gap": gap, "tolerance": args.tol, "passed": passed,
           "graph_spurious": {"coeffs": GRAPH_SPURIOUS[: args.coeffs], **spurious},
           "graph": graph, "seconds": time.time() - t0}
    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_text(json.dumps(out, indent=2))
    print(f"wrote {args.out}  ({time.time() - t0:.1f}s)")


if __name__ == "__main__":
    main()
