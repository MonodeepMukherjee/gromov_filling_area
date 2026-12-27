r"""Discrete conformal filling-area search on a Delaunay-triangulated unit disk.

Setting. Triangulate the closed unit disk D^2 (``make_disk_mesh``): n_b vertices evenly spaced
on S^1, plus a sunflower (Vogel) spiral of interior vertices, joined by a Delaunay
triangulation. Every vertex v_i carries a discrete log-scale factor u_i. The deformed length
of the mesh edge ij is

    l_ij = exp((u_i + u_j) / 2) * ||v_i - v_j||,

the vertex-scaling discretization of g = e^{2u} (dx^2 + dy^2). Each triangle is made flat with
these side lengths. Its area comes from Heron's formula, and the total area is the sum

    Area(u) = sum_t (1/4) sqrt(2a^2b^2 + 2b^2c^2 + 2c^2a^2 - a^4 - b^4 - c^4),
    dA_t / da = a (b^2 + c^2 - a^2) / (8 A_t) = (a / 2) cot(alpha)   (cotangent formula).

Heron's formula is only meaningful when the deformed lengths satisfy the triangle inequality.
So every triangle side k must keep the relative slack 1 - 2 l_k / (a + b + c) >= min_slack.
This is a constraint for SLSQP and a penalty for L-BFGS-B. Without it the optimizer could
collapse triangles to zero area.

Boundary distances. d_u(p, q) for boundary vertices p, q is the shortest-path length in the
mesh edge graph with weights l_ij (scipy Dijkstra). The gradient with respect to u uses
Danskin's theorem. Hold the shortest path fixed: each of its edges ab adds l_ab / 2 to both
dd/du_a and dd/du_b. That is a valid gradient wherever the minimizing path is unique.

Problem.

    minimize   Area(u)
    subject to d_u(p, q) >= d_{S^1}(p, q)   for every pair of boundary vertices p != q,
               triangle inequality slack >= min_slack in every triangle,
               u_min <= u_i <= u_max,

solved with scipy.optimize.minimize. Two methods are offered:
  * SLSQP: the constraints exactly as written, d / t - 1 >= 0.
  * L-BFGS-B: a quadratic penalty, Area + mu * mean(relu(1 - d / t)^2) + mu_tri * (summed
    triangle penalty), with mu ramped geometrically over several stages and mu_tri fixed.

Reported score. Scaling u by + log(lambda) multiplies distances by lambda and the area by
lambda^2. So the smallest feasible rescaling of a metric has the scale-invariant area

    A_norm = Area(u) * lambda^2,   lambda = max_{p != q} d_{S^1}(p, q) / d_u(p, q),

which is the number to compare against 2 pi (round hemisphere). All areas are Riemannian.
Mathlib's mu_H[2] in the Lean library is (4 / pi) * area, so 2 pi corresponds to
mu_H[2] = 8.

Caveat (read before trusting a result). Disk fillings are settled: the round hemisphere, of
area 2 pi, is the minimizer (Ivanov). So A_norm < 2 pi is a discretization artifact, never a
counterexample. Paths are restricted to mesh edges, so d_u overestimates the true distance of
the piecewise-flat metric. That loosens the constraint and lets the optimizer push the area
below 2 pi. Cross-check candidates with src/geodesic_integrator.py or an exact solver.

Usage:
    python src/discrete_mesh_optimizer.py --n-boundary 40 --method SLSQP --init hemisphere
    python src/discrete_mesh_optimizer.py --method L-BFGS-B --init flat --plot
"""

from __future__ import annotations

import argparse
import json
import time
from dataclasses import asdict, dataclass
from pathlib import Path

import numpy as np
from scipy.optimize import minimize
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import dijkstra
from scipy.spatial import Delaunay

ROOT = Path(__file__).resolve().parent.parent
TWO_PI = 2.0 * np.pi
GOLDEN_ANGLE = np.pi * (3.0 - np.sqrt(5.0))
AREA_EPS = 1e-14


# --------------------------------------------------------------------------------------------
# 1. Mesh
# --------------------------------------------------------------------------------------------


@dataclass(frozen=True)
class DiskMesh:
    """Delaunay triangulation of D^2. Boundary vertices are indices 0 .. n_b - 1 in CCW order."""

    vertices: np.ndarray  # (N, 2)
    triangles: np.ndarray  # (T, 3), counter-clockwise
    edges: np.ndarray  # (E, 2), i < j
    edge_len: np.ndarray  # (E,) Euclidean lengths ||v_i - v_j||
    tri_edges: np.ndarray  # (T, 3), tri_edges[t, k] = edge opposite triangles[t, k]
    theta: np.ndarray  # (n_b,) boundary angles

    @property
    def n_vertices(self) -> int:
        return len(self.vertices)

    @property
    def n_boundary(self) -> int:
        return len(self.theta)


def make_disk_mesh(n_boundary: int = 48, n_interior: int | None = None,
                   margin: float = 0.5) -> DiskMesh:
    """Boundary ring of n_boundary points plus a sunflower spiral, Delaunay-triangulated.

    By default the number of interior points makes the mean edge length close to the boundary
    spacing h = 2 pi / n_boundary. The spiral stays within radius 1 - margin * h, so no
    interior point sits too close to S^1. A triangle with all three vertices on S^1 has the
    unit circle as its circumcircle, which contains interior points, so Delaunay never makes
    one. Every triangle therefore touches the interior.
    """
    h = TWO_PI / n_boundary
    r_max = 1.0 - margin * h
    if n_interior is None:
        n_interior = int(round(np.pi * r_max**2 / (0.5 * np.sqrt(3.0) * h**2)))
    theta = TWO_PI * np.arange(n_boundary) / n_boundary
    k = np.arange(n_interior)
    r = r_max * np.sqrt((k + 0.5) / n_interior)
    phi = k * GOLDEN_ANGLE
    vertices = np.vstack([
        np.column_stack([np.cos(theta), np.sin(theta)]),
        np.column_stack([r * np.cos(phi), r * np.sin(phi)]),
    ])

    tri = Delaunay(vertices).simplices.astype(np.int64)
    p0, p1, p2 = (vertices[tri[:, k]] for k in range(3))
    cross = ((p1[:, 0] - p0[:, 0]) * (p2[:, 1] - p0[:, 1])
             - (p1[:, 1] - p0[:, 1]) * (p2[:, 0] - p0[:, 0]))
    tri = tri[np.abs(cross) > 1e-12]
    cross = cross[np.abs(cross) > 1e-12]
    tri[cross < 0] = tri[cross < 0][:, [0, 2, 1]]

    # Edge opposite vertex k is (k+1, k+2).
    half = np.stack([tri[:, [1, 2]], tri[:, [2, 0]], tri[:, [0, 1]]], axis=1)  # (T, 3, 2)
    half = np.sort(half.reshape(-1, 2), axis=1)
    edges, inv = np.unique(half, axis=0, return_inverse=True)
    tri_edges = inv.reshape(-1, 3)
    edge_len = np.linalg.norm(vertices[edges[:, 0]] - vertices[edges[:, 1]], axis=1)
    return DiskMesh(vertices, tri, edges, edge_len, tri_edges, theta)


# --------------------------------------------------------------------------------------------
# 2-3. Scale factors, deformed lengths, Heron areas
# --------------------------------------------------------------------------------------------


def init_u(mesh: DiskMesh, kind: str) -> np.ndarray:
    """flat: u = 0. hemisphere: u = log(2 / (1 + r^2)), the stereographic round metric."""
    if kind == "flat":
        return np.zeros(mesh.n_vertices)
    if kind == "hemisphere":
        r2 = np.sum(mesh.vertices**2, axis=1)
        return np.log(2.0 / (1.0 + r2))
    raise ValueError(f"unknown init {kind!r}")


def edge_lengths(mesh: DiskMesh, u: np.ndarray) -> np.ndarray:
    """l_ij = exp((u_i + u_j) / 2) * ||v_i - v_j||."""
    i, j = mesh.edges.T
    return np.exp(0.5 * (u[i] + u[j])) * mesh.edge_len


def _lengths_grad_to_u(mesh: DiskMesh, l: np.ndarray, g_l: np.ndarray) -> np.ndarray:
    """Chain rule through l_ij: dl_ij / du_i = dl_ij / du_j = l_ij / 2."""
    w = 0.5 * g_l * l
    return (np.bincount(mesh.edges[:, 0], w, mesh.n_vertices)
            + np.bincount(mesh.edges[:, 1], w, mesh.n_vertices))


def triangle_areas(mesh: DiskMesh, l: np.ndarray) -> tuple[np.ndarray, np.ndarray]:
    """Heron areas A_t (T,) and dA_t / d(a, b, c) (T, 3) for side lengths l[tri_edges].

    16 A^2 is clamped at 0 when a triangle inequality fails; such triangles get a zero
    gradient here and are kept out of reach by the triangle-slack constraint.
    """
    s = l[mesh.tri_edges]
    a, b, c = s.T
    a2, b2, c2 = a * a, b * b, c * c
    q = 2.0 * (a2 * b2 + b2 * c2 + c2 * a2) - (a2 * a2 + b2 * b2 + c2 * c2)  # 16 A^2
    area = 0.25 * np.sqrt(np.maximum(q, 0.0))
    ok = area > AREA_EPS
    denom = np.where(ok, 8.0 * area, 1.0)[:, None]
    grad = np.column_stack([a * (b2 + c2 - a2), b * (c2 + a2 - b2), c * (a2 + b2 - c2)])
    return area, np.where(ok[:, None], grad / denom, 0.0)


def total_area(mesh: DiskMesh, u: np.ndarray) -> tuple[float, np.ndarray]:
    """Area(u) = sum_t A_t and its gradient with respect to u."""
    l = edge_lengths(mesh, u)
    area, g_tri = triangle_areas(mesh, l)
    g_l = np.bincount(mesh.tri_edges.ravel(), g_tri.ravel(), len(l))
    return float(area.sum()), _lengths_grad_to_u(mesh, l, g_l)


def triangle_slack(mesh: DiskMesh, u: np.ndarray) -> tuple[np.ndarray, np.ndarray]:
    """Relative triangle-inequality slack 1 - 2 l_k / P (P = perimeter), flattened to (3T,),
    and its Jacobian with respect to u, (3T, N). slack >= 0 iff the triangle is valid."""
    l = edge_lengths(mesh, u)
    s = l[mesh.tri_edges]  # (T, 3)
    per = s.sum(axis=1, keepdims=True)
    slack = 1.0 - 2.0 * s / per
    # d slack_k / d l_m = -2 delta_km / P + 2 l_k / P^2
    n_t = len(s)
    rows = np.repeat(np.arange(3 * n_t), 3)
    cols = np.repeat(mesh.tri_edges, 3, axis=0).ravel()
    vals = (2.0 * s / per**2)[:, :, None] * np.ones((1, 1, 3))
    vals = vals - (2.0 / per)[:, :, None] * np.eye(3)[None]
    jl = csr_matrix((vals.ravel(), (rows, cols)), shape=(3 * n_t, len(l)))
    # chain rule through l (sparse): column e scaled by l_e / 2, then edge -> endpoints
    i, j = mesh.edges.T
    e = np.arange(len(l))
    inc = csr_matrix((np.r_[0.5 * l, 0.5 * l], (np.r_[e, e], np.r_[i, j])),
                     shape=(len(l), mesh.n_vertices))
    return slack.ravel(), (jl @ inc).toarray()


# --------------------------------------------------------------------------------------------
# 4. Boundary distances (Dijkstra) with Danskin gradients
# --------------------------------------------------------------------------------------------


@dataclass(frozen=True)
class BoundaryPairs:
    p: np.ndarray  # (m,) boundary index of the first endpoint
    q: np.ndarray  # (m,) boundary index of the second endpoint, q > p
    target: np.ndarray  # (m,) d_{S^1}(p, q) on the circle of length 2 pi
    index: np.ndarray  # (n_b, n_b) pair number, -1 on and below the diagonal


def boundary_pairs(mesh: DiskMesh) -> BoundaryPairs:
    n_b = mesh.n_boundary
    p, q = np.triu_indices(n_b, k=1)
    gap = np.abs(mesh.theta[q] - mesh.theta[p])
    target = np.minimum(gap, TWO_PI - gap)
    index = -np.ones((n_b, n_b), dtype=np.int64)
    index[p, q] = np.arange(len(p))
    return BoundaryPairs(p, q, target, index)


def boundary_distances(mesh: DiskMesh, pairs: BoundaryPairs, u: np.ndarray,
                       with_jac: bool = True) -> tuple[np.ndarray, np.ndarray | None]:
    """Graph distances d_u(p, q) for all boundary pairs, and (optionally) the (m, N) Danskin
    Jacobian: each edge ab of the shortest path adds l_ab / 2 to columns a and b."""
    n, n_b = mesh.n_vertices, mesh.n_boundary
    l = edge_lengths(mesh, u)
    graph = csr_matrix((l, (mesh.edges[:, 0], mesh.edges[:, 1])), shape=(n, n))
    sources = np.arange(n_b)
    dist, pred = dijkstra(graph, directed=False, indices=sources, return_predecessors=True)
    d = dist[pairs.p, pairs.q]
    if not with_jac:
        return d, None

    jac = np.zeros((len(d), n))
    v = mesh.vertices
    for s in range(n_b - 1):
        targets = np.arange(s + 1, n_b)
        rows = pairs.index[s, targets]
        cur = targets.copy()
        active = cur != s
        while active.any():
            c = cur[active]
            prv = pred[s, c]
            seg = np.exp(0.5 * (u[c] + u[prv])) * np.linalg.norm(v[c] - v[prv], axis=1)
            r = rows[active]
            np.add.at(jac, (r, c), 0.5 * seg)
            np.add.at(jac, (r, prv), 0.5 * seg)
            cur[active] = prv
            active = cur != s
    return d, jac


# --------------------------------------------------------------------------------------------
# 5. Optimization
# --------------------------------------------------------------------------------------------


@dataclass
class Config:
    n_boundary: int = 40
    n_interior: int = -1  # -1: choose from n_boundary
    init: str = "hemisphere"  # flat | hemisphere
    method: str = "SLSQP"  # SLSQP | L-BFGS-B
    maxiter: int = 200
    u_min: float = -4.0
    u_max: float = 4.0
    min_slack: float = 1e-3
    # L-BFGS-B penalty schedule
    mu0: float = 10.0
    mu1: float = 1e4
    mu_tri: float = 1e5  # fixed weight of the triangle-inequality penalty
    stages: int = 6


class Problem:
    """Area, constraints and their derivatives, cached on the last u (SLSQP asks for f, g,
    c and dc at the same point in separate calls)."""

    def __init__(self, mesh: DiskMesh, cfg: Config):
        self.mesh, self.cfg = mesh, cfg
        self.pairs = boundary_pairs(mesh)
        self._key: bytes | None = None
        self._dist: tuple[np.ndarray, np.ndarray] | None = None
        self.n_evals = 0

    def area(self, u: np.ndarray) -> tuple[float, np.ndarray]:
        return total_area(self.mesh, u)

    def distances(self, u: np.ndarray) -> tuple[np.ndarray, np.ndarray]:
        key = u.tobytes()
        if key != self._key:
            self._dist = boundary_distances(self.mesh, self.pairs, u)  # type: ignore[assignment]
            self._key = key
            self.n_evals += 1
        assert self._dist is not None
        return self._dist

    # SLSQP constraint functions: c(u) >= 0
    def dist_con(self, u: np.ndarray) -> np.ndarray:
        return self.distances(u)[0] / self.pairs.target - 1.0

    def dist_con_jac(self, u: np.ndarray) -> np.ndarray:
        return self.distances(u)[1] / self.pairs.target[:, None]

    def tri_con(self, u: np.ndarray) -> np.ndarray:
        return triangle_slack(self.mesh, u)[0] - self.cfg.min_slack

    def tri_con_jac(self, u: np.ndarray) -> np.ndarray:
        return triangle_slack(self.mesh, u)[1]

    def penalized(self, u: np.ndarray, mu: float) -> tuple[float, np.ndarray]:
        """Area + mu * mean(relu(1 - d/t)^2) + mu_tri * sum(relu(min_slack - slack)^2).

        The triangle term has its own fixed, stiff weight and is summed, not averaged: a
        triangle that fails the triangle inequality invalidates Heron's formula, so it must
        be ruled out at every stage, not only once the distance weight mu is large."""
        f, g = self.area(u)
        d, jd = self.distances(u)
        viol = np.maximum(1.0 - d / self.pairs.target, 0.0)
        f += mu * float(np.mean(viol**2))
        g = g - (2.0 * mu / len(d)) * ((viol / self.pairs.target) @ jd)
        sl, jsl = triangle_slack(self.mesh, u)
        tv = np.maximum(self.cfg.min_slack - sl, 0.0)
        f += self.cfg.mu_tri * float(np.sum(tv**2))
        g = g - 2.0 * self.cfg.mu_tri * (tv @ jsl)
        return f, g

    def report(self, u: np.ndarray) -> dict:
        area, _ = self.area(u)
        d, _ = boundary_distances(self.mesh, self.pairs, u, with_jac=False)
        ratio = d / self.pairs.target
        lam = float(np.max(1.0 / ratio))
        slack, _ = triangle_slack(self.mesh, u)
        return {
            "area": area,
            "min_dist_ratio": float(ratio.min()),
            "lambda": lam,
            "area_normalized": area * lam**2,
            "area_normalized_over_2pi": area * lam**2 / TWO_PI,
            "mu_H2_normalized": area * lam**2 * 4.0 / np.pi,
            "min_triangle_slack": float(slack.min()),
            "invalid_triangles": int(np.sum(slack < 0.0)),
            "u_range": [float(u.min()), float(u.max())],
        }


def optimize(cfg: Config, verbose: bool = True) -> tuple[DiskMesh, np.ndarray, dict]:
    mesh = make_disk_mesh(cfg.n_boundary, None if cfg.n_interior < 0 else cfg.n_interior)
    prob = Problem(mesh, cfg)
    u0 = init_u(mesh, cfg.init)
    bounds = [(cfg.u_min, cfg.u_max)] * mesh.n_vertices
    start = prob.report(u0)
    if verbose:
        print(f"mesh: {mesh.n_vertices} vertices, {len(mesh.triangles)} triangles, "
              f"{len(prob.pairs.p)} boundary pairs")
        print(f"init ({cfg.init}): {_fmt(start)}")

    t0 = time.perf_counter()
    if cfg.method == "SLSQP":
        # The distances have kinks where a shortest path switches. There the line search can stall
        # (exit mode 8) at an infeasible point, depending on rounding. A restart drops the
        # accumulated Hessian; stop when a restart makes no step or the iterations are used up.
        u, nit = u0, 0
        while True:
            res = minimize(
                prob.area, u, jac=True, method="SLSQP", bounds=bounds,
                constraints=[
                    {"type": "ineq", "fun": prob.dist_con, "jac": prob.dist_con_jac},
                    {"type": "ineq", "fun": prob.tri_con, "jac": prob.tri_con_jac},
                ],
                options={"maxiter": cfg.maxiter - nit, "ftol": 1e-9},
            )
            moved = not np.array_equal(res.x, u)
            u, nit = res.x, nit + int(res.nit)
            if res.status != 8 or not moved or nit >= cfg.maxiter:
                break
        status = {"success": bool(res.success), "message": str(res.message), "nit": nit}
    elif cfg.method == "L-BFGS-B":
        u, nit = u0.copy(), 0
        for mu in np.geomspace(cfg.mu0, cfg.mu1, cfg.stages):
            res = minimize(prob.penalized, u, args=(mu,), jac=True, method="L-BFGS-B",
                           bounds=bounds, options={"maxiter": cfg.maxiter})
            u, nit = res.x, nit + int(res.nit)
            if verbose:
                print(f"  mu={mu:9.3g}: {_fmt(prob.report(u))}")
        status = {"success": bool(res.success), "message": str(res.message), "nit": nit}
    else:
        raise ValueError(f"unknown method {cfg.method!r}")

    final = prob.report(u)
    out = {"config": asdict(cfg), "mesh": {"n_vertices": mesh.n_vertices,
                                            "n_triangles": len(mesh.triangles),
                                            "n_pairs": len(prob.pairs.p)},
           "init": start, "final": final, "status": status,
           "dijkstra_evals": prob.n_evals, "seconds": time.perf_counter() - t0}
    if verbose:
        print(f"final ({cfg.method}, {status['nit']} it, {out['seconds']:.1f}s): {_fmt(final)}")
        print(f"  {status['message']}")
    return mesh, u, out


def _fmt(r: dict) -> str:
    return (f"area={r['area']:.5f}  min d/t={r['min_dist_ratio']:.5f}  "
            f"A_norm/2pi={r['area_normalized_over_2pi']:.5f}  "
            f"invalid tris={r['invalid_triangles']}")


def plot(mesh: DiskMesh, u: np.ndarray, path: Path) -> None:
    import matplotlib
    matplotlib.use("Agg")
    import matplotlib.pyplot as plt

    fig, ax = plt.subplots(figsize=(6, 5.5))
    tpc = ax.tripcolor(mesh.vertices[:, 0], mesh.vertices[:, 1], mesh.triangles, u,
                       shading="gouraud", cmap="viridis")
    ax.triplot(mesh.vertices[:, 0], mesh.vertices[:, 1], mesh.triangles, lw=0.2, c="w")
    fig.colorbar(tpc, ax=ax, label="u")
    ax.set_aspect("equal")
    ax.set_title("discrete log-scale factor u")
    fig.tight_layout()
    fig.savefig(path, dpi=150)
    plt.close(fig)


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    for name, val in asdict(Config()).items():
        flag = "--" + name.replace("_", "-")
        if name == "init":
            ap.add_argument(flag, default=val, choices=["flat", "hemisphere"])
        elif name == "method":
            ap.add_argument(flag, default=val, choices=["SLSQP", "L-BFGS-B"])
        else:
            ap.add_argument(flag, type=type(val), default=val)
    ap.add_argument("--out", type=Path,
                    default=ROOT / "benchmarks" / "discrete_mesh_optimizer.json")
    ap.add_argument("--plot", action="store_true", help="write <out>.png next to the JSON")
    args = ap.parse_args()
    cfg = Config(**{k: getattr(args, k) for k in asdict(Config())})
    mesh, u, result = optimize(cfg)
    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_text(json.dumps(result, indent=2))
    print(f"wrote {args.out}")
    if args.plot:
        plot(mesh, u, args.out.with_suffix(".png"))


if __name__ == "__main__":
    main()
