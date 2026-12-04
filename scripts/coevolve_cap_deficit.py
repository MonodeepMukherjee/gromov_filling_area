"""Two-population min-max coevolution on the certified n_b = 24 fillings (genus 0-2).

Background. ``CapExcessThreshold.lean`` proves, for finite-area isometric fillings,

    mu_H(M) = 2 * meanBall + 2 * totalCapDeficit,
    8 <= mu_H(M)  <=>  4 <= meanBall + totalCapDeficit.

In the Riemannian units of the benchmarks (boundary length 2 pi, mu_H = (4/pi) Area) this is
Phi := mean_ball + cap_deficit = Area / 2, and Gromov's bound reads Phi >= pi.

Note: Phi is *identically* Area / 2, so its pointwise integrand on M is the constant 1/2.
A lower-bound density g(inradius, cap_frac) is only informative against a reference
measure of known total mass. This script uses the footpoint chart

    x  ->  (theta*(x), t(x)),   t = inradius = d(x, boundary),  theta* = nearest boundary point,

with area density J(theta, t) = dA / (dtheta dt) on [0, 2 pi) x [0, pi/2). Then
Phi >= (1/2) iint J dtheta dt (the core {t >= pi/2} only adds area). On the round
hemisphere J = cos t and cap_frac = 1/2 everywhere, so iint J = 2 pi gives Phi = pi exactly.
A *local inequality* is

    J(theta, t) >= g(t, cbar(theta, t))       for every chart cell,

where cbar is the area-weighted mean cap_frac of the cell. It certifies
Phi >= (1/2) iint g dtheta dt.

Population A (CMA-ES, one instance per genus). It searches discrete conformal vertex
factors u (zero on the boundary): l_ij = l0_ij * exp((u_i + u_j) / 2), starting from the
best k = 48 certified metric in ``extremal_bound_discovery.json``. Feasibility is checked on
the k = ``--k-cert`` (default 32) Steiner graph at strict tolerance, together with strict
triangle inequalities and boundary cone angles >= pi. Fitness (minimized):

    Phi / pi  -  lambda_adv * viol_B(A),

where viol_B is the worst excess of B's champion bound g - delta over J on A's cells.
So A both lowers Phi and hunts metrics that refute B's inequality. The starts lie on the
constraint boundary, so each sample u is repaired to s * u: s in [0, 1] is the largest
feasible scale found by bisection, and s = 0 is the start. The fitness adds
``--repair-penalty`` * (1 - s).

Population B (genetic programming + differential evolution). It searches symbolic
expressions g over terminals t, c = cap_frac, d = 1/2 - c and constants, with operators
+ - * min max cos sin sq sqrt|.|. Tree structure evolves by subtree mutation and
crossover. Constants are fitted by ``scipy.optimize.differential_evolution``. Each g is
made valid on the archive of all meshes A has produced by a uniform shift:
delta = max(0, max_cells (g - J)). The certified lower bound on mesh m is
LB_g(m) = (1/2) sum_cells max(0, g - delta) dtheta dt. Fitness (maximized):
min_m LB/pi + 0.25 mean_m LB/pi - parsimony * size.

Discretization: as in ``analyze_angular_caps.py``. Distance fields come from Dijkstra on
the k = ``--k-field`` Steiner graph plus in-face unfolding. Each face is refined into
``--m-sub``^2 sub-triangles. The theta samples are the boundary vertices plus Steiner points
of the boundary edges. mean_ball uses exact PL sublevel areas. cap_deficit is an
*independent* pointwise quadrature of (1/2 - cap_frac). Their sum minus Area/2 is reported
as a check on the conservation law. J is a binned estimate. Steiner graphs overestimate
distance, so the results are empirical inequalities, not proofs.

Usage:  .venv/bin/python3 scripts/coevolve_cap_deficit.py
        .venv/bin/python3 scripts/coevolve_cap_deficit.py --generations 3 --lam 6  # smoke
"""

from __future__ import annotations

import os

for _v in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS",
           "VECLIB_MAXIMUM_THREADS", "NUMEXPR_NUM_THREADS"):
    os.environ.setdefault(_v, "1")

import argparse  # noqa: E402
import json  # noqa: E402
import sys  # noqa: E402
import time  # noqa: E402
from concurrent.futures import ProcessPoolExecutor  # noqa: E402
from pathlib import Path  # noqa: E402

import numpy as np  # noqa: E402
from scipy.optimize import differential_evolution  # noqa: E402
from scipy.sparse.csgraph import dijkstra  # noqa: E402

sys.path.insert(0, str(Path(__file__).resolve().parent))
from analyze_angular_caps import sublevel_at  # noqa: E402
from explore_genus2 import (  # noqa: E402
    EPS_TRI,
    TWO_PI,
    FillingProblem,
    PathDistance,
    build_mesh,
    heron_area_grad,
)
from search_genus2_invariant import (  # noqa: E402
    best_runs,
    face_layout,
    face_nodes,
    sub_lattice,
    weighted_graph,
)

ROOT = Path(__file__).resolve().parent.parent
SRC = ROOT / "benchmarks" / "extremal_bound_discovery.json"
N_B = 24
R = np.pi / 2
INFEASIBLE_BASE = 2.0  # every feasible fitness is ~1, so infeasible ones rank last


# ---------------------------------------------------------------------------
# Population A: conformal fillings and their footpoint-chart features
# ---------------------------------------------------------------------------


class ConformalFilling:
    """Certified start metric + conformal vertex factors, k_cert feasibility, chart cells."""

    def __init__(self, genus: int, run: dict, cfg: dict):
        self.genus = genus
        self.mesh = mesh = build_mesh(genus, n_b=N_B)
        self.ell0 = np.array(run["final_edge_lengths"])
        assert len(self.ell0) == len(mesh.edges), "mesh does not match stored edge vector"
        assert np.allclose(self.ell0[mesh.bnd_edge_mask], TWO_PI / N_B), "boundary not uniform"
        self.tol = cfg["strict_tol"]
        self.prob = FillingProblem(mesh, steiner_k=4, certify_k=cfg["k_cert"])
        bset = set(mesh.boundary)
        self.interior = np.array([v for v in range(mesh.n_vertices) if v not in bset])
        self.dim = len(self.interior)
        self._init_field(cfg)

    # -- metric ---------------------------------------------------------------

    def lengths(self, u: np.ndarray) -> np.ndarray:
        full = np.zeros(self.mesh.n_vertices)
        full[self.interior] = u
        e = self.mesh.edges
        return self.ell0 * np.exp(0.5 * (full[e[:, 0]] + full[e[:, 1]]))

    def feasibility(self, ell: np.ndarray) -> dict:
        """Strict triangle slack, boundary cone angles >= pi, k_cert Steiner distances."""
        p = self.prob
        x = ell[p.free]
        tri = p.tri_slack(x)
        ang = float(p.boundary_angles(x).min())
        short = max(0.0, EPS_TRI - 1e-9 - tri) + max(0.0, np.pi - ang)
        out = {"min_triangle_slack": tri, "min_boundary_angle_over_pi": ang / np.pi}
        if short > 0:
            out.update(feasible=False, k_cert_violation=None, shortfall=short)
            return out
        v0 = p._viol(p.pd0, ell)
        vk = v0 if v0 > self.tol else p._viol(p.cert, ell)
        out.update(feasible=bool(vk <= self.tol), k_cert_violation=vk, shortfall=vk)
        return out

    # -- distance fields --------------------------------------------------------

    def _init_field(self, cfg: dict) -> None:
        mesh, k = self.mesh, cfg["k_field"]
        self.pd = PathDistance(mesh, k)
        bnd = list(mesh.boundary)
        vid = {v: i for i, v in enumerate(bnd)}
        src, ang = [], []
        for ek in np.flatnonzero(mesh.bnd_edge_mask):
            a, b = (int(z) for z in mesh.edges[ek])
            u, w = (a, b) if (vid[b] - vid[a]) % N_B == 1 else (b, a)  # oriented u -> w
            th_u = TWO_PI * vid[u] / N_B
            src.append(u)
            ang.append(th_u)
            for j in range(cfg["theta_stride"], k + 1, cfg["theta_stride"]):
                t = j / (k + 1)  # Steiner index j-1, parameter measured from edges[ek][0]
                frac = t if a == u else 1.0 - t
                src.append(mesh.n_vertices + int(ek) * k + (j - 1))
                ang.append(th_u + frac * TWO_PI / N_B)
        self.src, self.theta = np.array(src), np.mod(np.array(ang), TWO_PI)
        self.ids, self.bws = face_nodes(mesh, k)
        self.lat_bw, self.tris = sub_lattice(cfg["m_sub"])
        self.n_sec, self.n_t = cfg["n_sec"], cfg["n_t"]
        self.m_sub = cfg["m_sub"]

    def features(self, ell: np.ndarray) -> dict:
        """Phi = mean_ball + cap_deficit, and the binned footpoint chart (J, cbar)."""
        fe = self.mesh.face_edges
        area = float(heron_area_grad(ell, fe)[0])
        g = weighted_graph(self.pd, ell)
        limit = R + ell.max() / self.m_sub + 1e-6
        far = limit + 1.0
        d_src = np.minimum(dijkstra(g, directed=True, indices=self.src, limit=limit), far)
        P = face_layout(ell, fe)
        node_xy = np.einsum("fqs,fsd->fqd", self.bws, P)
        lat_xy = np.einsum("ps,fsd->fpd", self.lat_bw, P)
        eu = np.linalg.norm(lat_xy[:, :, None, :] - node_xy[:, None, :, :], axis=-1)
        dq = np.moveaxis(d_src[:, self.ids], -1, 0)  # (Q, S, F)
        eq = np.moveaxis(eu, -1, 0)  # (Q, F, P)
        field = dq[0][:, :, None] + eq[0][None]
        for q in range(1, len(dq)):
            np.minimum(field, dq[q][:, :, None] + eq[q][None], out=field)
        S = len(self.src)
        xy = lat_xy[:, self.tris, :].reshape(-1, 3, 2)
        e1, e2 = xy[:, 1] - xy[:, 0], xy[:, 2] - xy[:, 0]
        w = 0.5 * np.abs(e1[:, 0] * e2[:, 1] - e1[:, 1] * e2[:, 0])  # sub-triangle areas
        corners = field[:, :, self.tris].reshape(S, -1, 3)
        mean_ball = float(sublevel_at(corners, w, R).mean())  # = int_M cap_frac (Tonelli)
        cap_lat = (field < R).mean(axis=0)  # (F, P)
        cap = cap_lat[:, self.tris].reshape(-1, 3).mean(axis=1)
        deficit = float(((0.5 - cap) * w).sum())  # independent quadrature
        # footpoint chart: centroid distances ~ corner means
        fc = corners.mean(axis=-1)  # (S, T)
        t = fc.min(axis=0)
        th = self.theta[fc.argmin(axis=0)]
        dth, dt = TWO_PI / self.n_sec, R / self.n_t
        inside = t < R
        sec = np.minimum((th / dth).astype(int), self.n_sec - 1)
        tb = np.minimum((t / dt).astype(int), self.n_t - 1)
        cell = (sec * self.n_t + tb)[inside]
        n_cells = self.n_sec * self.n_t
        A = np.bincount(cell, weights=w[inside], minlength=n_cells)
        Ac = np.bincount(cell, weights=(w * cap)[inside], minlength=n_cells)
        cbar = np.where(A > 0, Ac / np.where(A > 0, A, 1.0), 0.0)  # empty cell: no cap
        phi = mean_ball + deficit
        return {
            "area": area, "mean_ball": mean_ball, "cap_deficit": deficit, "phi": phi,
            "phi_over_pi": phi / np.pi, "phi_muH": 4.0 / np.pi * phi,
            "conservation_residual": phi - area / 2,
            "collar_area": float(A.sum()),
            "J": A / (dth * dt), "cbar": cbar,
        }


_CACHE: dict = {}


def _filling(genus: int, run: dict, cfg: dict) -> ConformalFilling:
    if genus not in _CACHE:
        _CACHE[genus] = ConformalFilling(genus, run, cfg)
    return _CACHE[genus]


def repair(cf: ConformalFilling, u: np.ndarray, iters: int) -> tuple[np.ndarray, float]:
    """Largest s in [0, 1] (bisection) with s * u feasible; s = 0 is the certified start.

    The starts sit on the constraint boundary (triangle slacks ~ EPS_TRI, cone angles
    ~ pi, Steiner distances tight), so raw CMA-ES samples are almost never feasible.
    """
    if cf.feasibility(cf.lengths(u))["feasible"]:
        return u, 1.0
    s_ok, s_bad = 0.0, 1.0
    for _ in range(iters):
        mid = 0.5 * (s_ok + s_bad)
        if cf.feasibility(cf.lengths(mid * u))["feasible"]:
            s_ok = mid
        else:
            s_bad = mid
    return s_ok * u, s_ok


def evaluate_candidate(genus: int, u: np.ndarray, run: dict, cfg: dict) -> dict:
    """Worker: repair toward the start, k_cert feasibility, Phi and the chart features."""
    cf = _filling(genus, run, cfg)
    u_eval, s = repair(cf, u, cfg["repair_iters"])
    ell = cf.lengths(u_eval)
    out = {"genus": genus, "repair_scale": s, "u_eval": u_eval, **cf.feasibility(ell)}
    if out["feasible"]:
        out.update(cf.features(ell))
    return out


def chart_reference(n_sec: int, n_t: int) -> dict:
    """Cell centres, cell measure, and the round hemisphere's J = cos t, cbar = 1/2."""
    dt = R / n_t
    t0 = np.arange(n_t) * dt
    j_hemi = (np.sin(t0 + dt) - np.sin(t0)) / dt  # cell average of cos t
    return {"t": np.tile(t0 + dt / 2, n_sec), "dA": (TWO_PI / n_sec) * dt,
            "J_hemi": np.tile(j_hemi, n_sec), "c_hemi": np.full(n_sec * n_t, 0.5)}


# ---------------------------------------------------------------------------
# CMA-ES (Hansen's (mu/mu_w, lambda) with full covariance)
# ---------------------------------------------------------------------------


class CMAES:
    def __init__(self, x0: np.ndarray, sigma: float, lam: int, seed: int):
        n = len(x0)
        self.n, self.m, self.sigma, self.lam = n, x0.astype(float).copy(), sigma, lam
        self.mu = lam // 2
        w = np.log(self.mu + 0.5) - np.log(np.arange(1, self.mu + 1))
        self.w = w / w.sum()
        self.mueff = 1.0 / (self.w ** 2).sum()
        me = self.mueff
        self.cc = (4 + me / n) / (n + 4 + 2 * me / n)
        self.cs = (me + 2) / (n + me + 5)
        self.c1 = 2 / ((n + 1.3) ** 2 + me)
        self.cmu = min(1 - self.c1, 2 * (me - 2 + 1 / me) / ((n + 2) ** 2 + me))
        self.damps = 1 + 2 * max(0.0, np.sqrt((me - 1) / (n + 1)) - 1) + self.cs
        self.chi_n = np.sqrt(n) * (1 - 1 / (4 * n) + 1 / (21 * n * n))
        self.pc, self.ps = np.zeros(n), np.zeros(n)
        self.B, self.D, self.C = np.eye(n), np.ones(n), np.eye(n)
        self.rng = np.random.default_rng(seed)
        self.gen = 0

    def ask(self) -> np.ndarray:
        z = self.rng.standard_normal((self.lam, self.n))
        return self.m + self.sigma * (z * self.D) @ self.B.T

    def tell(self, X: np.ndarray, f: np.ndarray) -> None:
        idx = np.argsort(f)[: self.mu]
        y = (X[idx] - self.m) / self.sigma
        ym = self.w @ y
        self.m = self.m + self.sigma * ym
        inv_sqrt = self.B @ np.diag(1 / self.D) @ self.B.T
        cs, cc, me = self.cs, self.cc, self.mueff
        self.ps = (1 - cs) * self.ps + np.sqrt(cs * (2 - cs) * me) * inv_sqrt @ ym
        self.gen += 1
        ps_n = np.linalg.norm(self.ps) / np.sqrt(1 - (1 - cs) ** (2 * self.gen))
        hsig = float(ps_n / self.chi_n < 1.4 + 2 / (self.n + 1))
        self.pc = (1 - cc) * self.pc + hsig * np.sqrt(cc * (2 - cc) * me) * ym
        rank_mu = (y.T * self.w) @ y
        self.C = ((1 - self.c1 - self.cmu) * self.C
                  + self.c1 * (np.outer(self.pc, self.pc) + (1 - hsig) * cc * (2 - cc) * self.C)
                  + self.cmu * rank_mu)
        self.sigma *= np.exp((cs / self.damps) * (np.linalg.norm(self.ps) / self.chi_n - 1))
        self.C = (self.C + self.C.T) / 2
        d2, self.B = np.linalg.eigh(self.C)
        self.D = np.sqrt(np.maximum(d2, 1e-20))


# ---------------------------------------------------------------------------
# Population B: symbolic lower-bound densities g(t, c)
# ---------------------------------------------------------------------------

BINARY = ("add", "sub", "mul", "min", "max")
UNARY = ("cos", "sin", "sq", "sqrtabs")
TERMS = ("t", "c", "d")
MAX_SIZE = 25
MAX_CONSTS = 6


def ev(node, t: np.ndarray, c: np.ndarray) -> np.ndarray:
    op = node[0]
    if op == "t":
        return t
    if op == "c":
        return c
    if op == "d":
        return 0.5 - c
    if op == "k":
        return np.full_like(t, node[1])
    a = ev(node[1], t, c)
    if op in UNARY:
        return {"cos": np.cos, "sin": np.sin, "sq": np.square,
                "sqrtabs": lambda z: np.sqrt(np.abs(z))}[op](a)
    b = ev(node[2], t, c)
    return {"add": np.add, "sub": np.subtract, "mul": np.multiply,
            "min": np.minimum, "max": np.maximum}[op](a, b)


def show(node) -> str:
    op = node[0]
    if op in TERMS:
        return {"t": "t", "c": "c", "d": "(1/2 - c)"}[op]
    if op == "k":
        return f"{node[1]:.5g}"
    if op in UNARY:
        return {"sq": f"({show(node[1])})^2", "sqrtabs": f"sqrt|{show(node[1])}|"}.get(
            op, f"{op}({show(node[1])})")
    if op in ("min", "max"):
        return f"{op}({show(node[1])}, {show(node[2])})"
    sym = {"add": "+", "sub": "-", "mul": "*"}[op]
    return f"({show(node[1])} {sym} {show(node[2])})"


def size(node) -> int:
    return 1 + sum(size(ch) for ch in node[1:] if isinstance(ch, tuple))


def consts(node) -> list[float]:
    if node[0] == "k":
        return [node[1]]
    return [v for ch in node[1:] if isinstance(ch, tuple) for v in consts(ch)]


def set_consts(node, vals: list[float]):
    it = iter(vals)

    def rec(n):
        if n[0] == "k":
            return ("k", float(next(it)))
        if n[0] in TERMS:
            return n
        return (n[0],) + tuple(rec(ch) for ch in n[1:])
    return rec(node)


def subtrees(node, path=()):
    yield path, node
    for i, ch in enumerate(node[1:], start=1):
        if isinstance(ch, tuple):
            yield from subtrees(ch, path + (i,))


def replace(node, path, new):
    if not path:
        return new
    i = path[0]
    return node[:i] + (replace(node[i], path[1:], new),) + node[i + 1:]


def random_tree(rng, depth: int):
    if depth <= 0 or rng.random() < 0.3:
        if rng.random() < 0.35:
            return ("k", float(np.round(rng.uniform(-1.5, 1.5), 3)))
        return (TERMS[rng.integers(len(TERMS))],)
    if rng.random() < 0.3:
        return (UNARY[rng.integers(len(UNARY))], random_tree(rng, depth - 1))
    return (BINARY[rng.integers(len(BINARY))], random_tree(rng, depth - 1),
            random_tree(rng, depth - 1))


def mutate(rng, node):
    paths = list(subtrees(node))
    path, _ = paths[rng.integers(len(paths))]
    return replace(node, path, random_tree(rng, 2))


def crossover(rng, a, b):
    pa = list(subtrees(a))
    pb = list(subtrees(b))
    path, _ = pa[rng.integers(len(pa))]
    _, donor = pb[rng.integers(len(pb))]
    return replace(a, path, donor)


SEEDS = (
    ("mul", ("k", 1.0), ("cos", ("t",))),
    ("mul", ("mul", ("k", 2.0), ("c",)), ("cos", ("t",))),
    ("sub", ("mul", ("k", 1.0), ("cos", ("t",))), ("mul", ("k", 1.0), ("d",))),
    ("mul", ("k", 1.0), ("sub", ("k", 1.0), ("mul", ("k", 0.6), ("t",)))),
    ("mul", ("k", 1.0), ("sub", ("cos", ("t",)), ("mul", ("k", 2.0), ("d",)))),
    ("min", ("cos", ("t",)), ("mul", ("k", 2.0), ("c",))),
    ("k", 0.5),
)


class Archive:
    """Stacked chart cells of every mesh B must stay valid on."""

    def __init__(self, ref: dict):
        self.ref = ref
        self.J, self.C, self.tags, self.phi = [], [], [], []

    def add(self, feat: dict, tag: str) -> None:
        self.J.append(np.asarray(feat["J"]))
        self.C.append(np.asarray(feat["cbar"]))
        self.tags.append(tag)
        self.phi.append(feat["phi"])

    def prune(self, max_size: int, n_keep: int) -> None:
        """Keep the first ``n_keep`` (certified starts) and the most recent others."""
        if len(self.J) <= max_size:
            return
        keep = list(range(n_keep)) + list(range(len(self.J) - (max_size - n_keep),
                                                len(self.J)))
        for name in ("J", "C", "tags", "phi"):
            setattr(self, name, [getattr(self, name)[i] for i in keep])

    def arrays(self):
        J, C = np.array(self.J), np.array(self.C)
        return J, C, np.broadcast_to(self.ref["t"], J.shape)


def score_g(tree, J, C, T, dA: float, parsimony: float) -> dict:
    with np.errstate(all="ignore"):
        G = ev(tree, T, C)
    G = np.broadcast_to(G, J.shape)
    if not np.all(np.isfinite(G)) or np.abs(G).max() > 1e6:
        return {"fitness": -np.inf}
    delta = max(0.0, float((G - J).max()))
    lb = 0.5 * np.maximum(G - delta, 0.0).sum(axis=1) * dA / np.pi  # LB / pi per mesh
    fit = float(lb.min() + 0.25 * lb.mean() - parsimony * size(tree))
    return {"fitness": fit, "delta": delta, "lb_min": float(lb.min()),
            "lb_mean": float(lb.mean()), "lb": lb}


def fit_constants(tree, J, C, T, dA, parsimony, seed: int, maxiter: int):
    ks = consts(tree)
    if not ks or len(ks) > MAX_CONSTS:
        return tree
    bounds = [(-3.0, 3.0)] * len(ks)

    def neg(v):
        s = score_g(set_consts(tree, v), J, C, T, dA, parsimony)["fitness"]
        return 1e3 if not np.isfinite(s) else -s

    res = differential_evolution(neg, bounds, x0=np.clip(ks, -3, 3), maxiter=maxiter,
                                 popsize=8, tol=1e-7, seed=seed, polish=False)
    best = res.x if res.fun <= neg(ks) else ks
    return set_consts(tree, list(np.round(best, 6)))


class PopulationB:
    def __init__(self, n: int, rng, cfg: dict):
        self.n, self.rng, self.cfg = n, rng, cfg
        self.pop = list(SEEDS) + [random_tree(rng, 3) for _ in range(max(0, n - len(SEEDS)))]
        self.scores: list[dict] = []

    def evaluate(self, archive: Archive, refit: bool) -> None:
        J, C, T = archive.arrays()
        dA, par = archive.ref["dA"], self.cfg["parsimony"]
        if refit:
            self.pop = [fit_constants(g, J, C, T, dA, par, int(self.rng.integers(1 << 30)),
                                      self.cfg["de_maxiter"]) for g in self.pop]
        self.scores = [score_g(g, J, C, T, dA, par) for g in self.pop]
        order = np.argsort([-s["fitness"] for s in self.scores])
        self.pop = [self.pop[i] for i in order]
        self.scores = [self.scores[i] for i in order]

    def step(self, archive: Archive) -> None:
        """(mu + lambda): re-score on the grown archive, refit elites, breed, refit kids."""
        self.evaluate(archive, refit=False)
        n_elite = max(2, self.n // 3)
        elites = self.pop[:n_elite]
        J, C, T = archive.arrays()
        dA, par = archive.ref["dA"], self.cfg["parsimony"]
        elites = [fit_constants(g, J, C, T, dA, par, int(self.rng.integers(1 << 30)),
                                self.cfg["de_maxiter"]) for g in elites[:3]] + elites[3:]
        kids = []
        while len(kids) < self.n - n_elite:
            a = self.tournament()
            child = crossover(self.rng, a, self.tournament()) if self.rng.random() < 0.5 \
                else mutate(self.rng, a)
            if size(child) <= MAX_SIZE:
                kids.append(fit_constants(child, J, C, T, dA, par,
                                          int(self.rng.integers(1 << 30)),
                                          self.cfg["de_maxiter"]))
        self.pop = elites + kids
        self.evaluate(archive, refit=False)

    def tournament(self, k: int = 3):
        idx = self.rng.integers(len(self.pop), size=k)
        return self.pop[int(min(idx))]  # pop is sorted by fitness

    @property
    def champion(self):
        return self.pop[0], self.scores[0]


def violation(tree, delta: float, feat: dict, ref: dict) -> float:
    """Worst excess of (g - delta) over J on one mesh's cells (0 = inequality holds)."""
    with np.errstate(all="ignore"):
        G = np.broadcast_to(ev(tree, ref["t"], np.asarray(feat["cbar"])), ref["t"].shape)
    if not np.all(np.isfinite(G)):
        return np.inf
    return max(0.0, float(np.max(np.maximum(G - delta, 0.0) - feat["J"])))


# ---------------------------------------------------------------------------
# Driver
# ---------------------------------------------------------------------------


def strip(feat: dict) -> dict:
    return {k: (float(v) if isinstance(v, (float, np.floating)) else v)
            for k, v in feat.items() if k not in ("J", "cbar", "u_eval")}


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--genera", type=int, nargs="+", default=[0, 1, 2])
    ap.add_argument("--generations", type=int, default=20)
    ap.add_argument("--lam", type=int, default=10, help="CMA-ES offspring per genus")
    ap.add_argument("--sigma0", type=float, default=0.01, help="CMA-ES step on u")
    ap.add_argument("--pop-b", type=int, default=24)
    ap.add_argument("--de-maxiter", type=int, default=20)
    ap.add_argument("--parsimony", type=float, default=2e-3)
    ap.add_argument("--lambda-adv", type=float, default=1.0,
                    help="weight of B-refutation in A's fitness")
    ap.add_argument("--k-cert", type=int, default=32)
    ap.add_argument("--strict-tol", type=float, default=1e-10)
    ap.add_argument("--repair-iters", type=int, default=8,
                    help="bisection steps of the s * u repair toward the certified start")
    ap.add_argument("--repair-penalty", type=float, default=0.05,
                    help="fitness penalty per unit of (1 - repair scale)")
    ap.add_argument("--k-field", type=int, default=7)
    ap.add_argument("--theta-stride", type=int, default=2)
    ap.add_argument("--m-sub", type=int, default=4)
    ap.add_argument("--n-sec", type=int, default=12, help="theta sectors of the chart")
    ap.add_argument("--n-t", type=int, default=12, help="inradius bins on [0, pi/2)")
    ap.add_argument("--max-archive", type=int, default=60)
    ap.add_argument("--holdout", type=int, default=6, help="unseen samples/genus at end")
    ap.add_argument("--workers", type=int, default=min(4, os.cpu_count() or 1))
    ap.add_argument("--seed", type=int, default=0)
    ap.add_argument("--out", default="benchmarks/coevolve_cap_results.json")
    args = ap.parse_args()
    cfg = vars(args)
    rng = np.random.default_rng(args.seed)
    t_all = time.time()

    best = best_runs(json.loads(SRC.read_text()))
    runs = {g: best[g] for g in args.genera}
    ref = chart_reference(args.n_sec, args.n_t)
    ex = ProcessPoolExecutor(max_workers=args.workers)

    def batch(jobs):  # jobs: list of (genus, u)
        futs = [ex.submit(evaluate_candidate, g, u, runs[g], cfg) for g, u in jobs]
        return [f.result() for f in futs]

    # --- starts -------------------------------------------------------------
    dims = {g: _filling(g, runs[g], cfg).dim for g in args.genera}
    starts = dict(zip(args.genera, batch([(g, np.zeros(dims[g])) for g in args.genera])))
    archive = Archive(ref)
    for g in args.genera:
        s = starts[g]
        assert s["feasible"], f"genus {g} start fails k={args.k_cert} certification"
        archive.add(s, f"start_g{g}")
        print(f"[start] g={g} dim={dims[g]} Phi/pi={s['phi_over_pi']:.5f} "
              f"A/2pi={s['area'] / TWO_PI:.5f} cons.res={s['conservation_residual']:.2e} "
              f"k{args.k_cert}viol={s['k_cert_violation']:.1e}", flush=True)
    n_start = len(archive.J)

    popB = PopulationB(args.pop_b, rng, cfg)
    popB.evaluate(archive, refit=True)
    cmas = {g: CMAES(np.zeros(dims[g]), args.sigma0, args.lam,
                     args.seed + 101 * (g + 1)) for g in args.genera}
    best_A = {g: {"fitness_phi_over_pi": starts[g]["phi_over_pi"], "u": np.zeros(dims[g]),
                  "feat": starts[g], "generation": -1} for g in args.genera}
    refutations, history = [], []

    for gen in range(args.generations):
        t_gen = time.time()
        champ, cs = popB.champion
        X = {g: cmas[g].ask() for g in args.genera}
        res = batch([(g, x) for g in args.genera for x in X[g]])
        rec = {"generation": gen, "B_champion": show(champ), "B_delta": cs["delta"],
               "B_lb_min": cs["lb_min"], "A": {}}
        i = 0
        for g in args.genera:
            fit = np.empty(args.lam)
            feas_idx = []
            for j in range(args.lam):
                r = res[i]
                i += 1
                if not r["feasible"]:
                    fit[j] = INFEASIBLE_BASE + 100.0 * r["shortfall"]
                    continue
                v = violation(champ, cs["delta"], r, ref)
                fit[j] = (r["phi_over_pi"] - args.lambda_adv * v
                          + args.repair_penalty * (1.0 - r["repair_scale"]))
                r["B_violation"] = v
                if r["repair_scale"] == 0.0:  # collapsed onto the start: nothing new
                    continue
                feas_idx.append(j)
                if r["phi_over_pi"] < best_A[g]["fitness_phi_over_pi"]:
                    best_A[g] = {"fitness_phi_over_pi": r["phi_over_pi"], "u": r["u_eval"],
                                 "feat": r, "generation": gen}
                if v > 1e-9:
                    refutations.append({"generation": gen, "genus": g,
                                        "refuted": show(champ), "delta": cs["delta"],
                                        "violation": v, "phi_over_pi": r["phi_over_pi"]})
            cmas[g].tell(X[g], fit)
            # archive: lowest-Phi feasible and the strongest refuter of this generation
            gres = res[i - args.lam:i]
            if feas_idx:
                lo = min(feas_idx, key=lambda j: gres[j]["phi"])
                archive.add(gres[lo], f"g{g}_gen{gen}_minphi")
                vio = max(feas_idx, key=lambda j: gres[j]["B_violation"])
                if gres[vio]["B_violation"] > 1e-9 and vio != lo:
                    archive.add(gres[vio], f"g{g}_gen{gen}_refuter")
            rec["A"][str(g)] = {
                "n_feasible": len(feas_idx), "sigma": float(cmas[g].sigma),
                "mean_repair_scale": float(np.mean([r["repair_scale"] for r in gres])),
                "best_phi_over_pi_gen": (min(gres[j]["phi_over_pi"] for j in feas_idx)
                                         if feas_idx else None),
                "best_phi_over_pi_so_far": best_A[g]["fitness_phi_over_pi"],
                "max_B_violation": (max(gres[j]["B_violation"] for j in feas_idx)
                                    if feas_idx else None)}
        archive.prune(args.max_archive, n_start)
        popB.step(archive)
        champ, cs = popB.champion
        rec.update(B_new_champion=show(champ), B_new_delta=cs["delta"],
                   B_new_lb_min=cs["lb_min"], B_new_lb_mean=cs["lb_mean"],
                   archive_size=len(archive.J), seconds=round(time.time() - t_gen, 1))
        history.append(rec)
        a_str = " ".join(f"g{g}:{rec['A'][str(g)]['n_feasible']}/{args.lam}"
                         f"->{rec['A'][str(g)]['best_phi_over_pi_so_far']:.5f}"
                         for g in args.genera)
        print(f"[gen {gen:3d}] A {a_str} | B LBmin/pi={cs['lb_min']:.4f} "
              f"delta={cs['delta']:.3f} g={show(champ)} ({rec['seconds']} s)", flush=True)

    # --- held-out validation of B's hall of fame ---------------------------------
    hold_jobs = []
    for g in args.genera:
        for _ in range(args.holdout):
            hold_jobs.append((g, best_A[g]["u"] + 2 * args.sigma0 * rng.standard_normal(dims[g])))
    hold = [h for h in batch(hold_jobs) if h["feasible"] and h["repair_scale"] > 0]
    hof = []
    for tree, sc in list(zip(popB.pop, popB.scores))[:8]:
        if not np.isfinite(sc["fitness"]):
            continue
        hemi = {"J": ref["J_hemi"], "cbar": ref["c_hemi"]}
        hemi_v = violation(tree, sc["delta"], hemi, ref)
        hold_v = [violation(tree, sc["delta"], h, ref) for h in hold]
        with np.errstate(all="ignore"):
            g_hemi = np.broadcast_to(ev(tree, ref["t"], ref["c_hemi"]), ref["t"].shape)
        hemi_lb = 0.5 * np.maximum(g_hemi - sc["delta"], 0).sum() * ref["dA"] / np.pi
        hof.append({
            "g": show(tree), "size": size(tree), "delta": sc["delta"],
            "inequality": f"J(theta, t) >= max(0, {show(tree)} - {sc['delta']:.6g})",
            "certified_phi_over_pi_min": sc["lb_min"],
            "certified_phi_over_pi_mean": sc["lb_mean"],
            "fitness": sc["fitness"],
            "hemisphere_violation": hemi_v,
            "hemisphere_certified_phi_over_pi": float(hemi_lb),
            "holdout_n": len(hold), "holdout_max_violation": max(hold_v) if hold_v else None,
            "holdout_all_valid": bool(hold_v) and max(hold_v) <= 1e-12,
        })

    # --- final certification of A's bests ----------------------------------------
    A_out = {}
    for g in args.genera:
        cf = _filling(g, runs[g], cfg)
        u = best_A[g]["u"]
        ell = cf.lengths(u)
        cert = cf.prob.certify(ell[cf.prob.free], args.strict_tol)
        cert[f"k{args.k_cert}_violation"] = cert.pop("k16_violation")
        A_out[str(g)] = {
            "dim_conformal": dims[g], "found_generation": best_A[g]["generation"],
            "start": strip(starts[g]), "best": strip(best_A[g]["feat"]),
            "improvement_phi_over_pi": starts[g]["phi_over_pi"]
            - best_A[g]["fitness_phi_over_pi"],
            "below_gromov_threshold": bool(best_A[g]["fitness_phi_over_pi"] < 1.0),
            "certification": cert,
            "conformal_factors": u.tolist(), "final_edge_lengths": ell.tolist(),
        }
    ex.shutdown()

    out = {
        "description": "Two-population min-max coevolution: A = CMA-ES on conformal vertex "
                       "factors of the certified n_b = 24 fillings minimizing mean_ball + "
                       "totalCapDeficit (= Area/2) while refuting B; B = GP + DE symbolic "
                       "lower-bound densities g(t, cap_frac) for the footpoint-chart area "
                       "density J(theta, t).",
        "source": str(SRC.relative_to(ROOT)),
        "lean_link": "GromovFillingArea/CapExcessThreshold.lean: "
                     "8 <= mu_H <=> 4 <= meanBall + totalCapDeficit (mu_H units); "
                     "here Phi = mean_ball + cap_deficit in Riemannian units, Phi_muH = "
                     "(4/pi) Phi, threshold Phi/pi >= 1.",
        "definitions": {
            "phi": "mean_ball (exact PL, Tonelli = int cap_frac) + cap_deficit "
                   "(independent quadrature of int (1/2 - cap_frac)); identically Area/2",
            "conservation_residual": "phi - Area/2 (quadrature error of the Lean identity)",
            "J": "area of {footpoint sector, inradius bin} / (dtheta dt); hemisphere: cos t",
            "local_inequality": "J >= max(0, g(t, cbar) - delta) on every chart cell; "
                                "certifies Phi/pi >= (1/2pi) sum max(0, g - delta) dA",
            "delta": "uniform shift making g valid on the whole archive",
            "hemisphere_violation": "same inequality on the round hemisphere's exact cells",
            "holdout": "feasible conformal samples near A's best never seen by B",
        },
        "caveats": [
            "Phi = Area/2 identically, so A's objective is area minimization in a conformal "
            "class; the min-max coupling only enters through B-refutation.",
            "Steiner graphs over-estimate distances: inradius shifts up, caps shrink.",
            "J is a binned estimate; delta absorbs binning noise. Inequalities are empirical.",
        ],
        "config": {**cfg, "radius": R, "n_theta_samples": None},
        "chart": {"t_centres": ref["t"][: args.n_t].tolist(), "cell_measure": ref["dA"],
                  "hemisphere_J": ref["J_hemi"][: args.n_t].tolist()},
        "population_A": A_out,
        "population_B_hall_of_fame": hof,
        "refutations": refutations[:200],
        "n_refutations": len(refutations),
        "archive": {"size": len(archive.J), "tags": archive.tags},
        "history": history,
        "total_seconds": round(time.time() - t_all, 1),
    }
    out["config"]["n_theta_samples"] = len(_filling(args.genera[0], runs[args.genera[0]],
                                                    cfg).src)
    Path(args.out).parent.mkdir(parents=True, exist_ok=True)
    Path(args.out).write_text(json.dumps(out, indent=1, default=float) + "\n")
    print(f"\nSaved {args.out} ({out['total_seconds']} s)")
    for h in hof[:3]:
        print(f"  {h['inequality']}  LBmin/pi={h['certified_phi_over_pi_min']:.4f} "
              f"hemi_viol={h['hemisphere_violation']:.3g} "
              f"holdout_viol={h['holdout_max_violation']}")


if __name__ == "__main__":
    main()
