"""Adversarial hunt: minimize the boundary-averaged half-ball area on certified fillings.

Starting point. For each genus g = 0, 1, 2 the best k = 48 certified, strictly feasible
n_b = 24 intrinsic edge-length metric is loaded from
``benchmarks/extremal_bound_discovery.json`` (``final_edge_lengths`` on
``build_mesh(g, n_b=24)``), as in ``search_genus2_invariant.py``.

Objective. Instead of total area, minimize

    Ball(x) = (1 / n_b) * sum_i Area(B(b_i, pi / 2))

over the free interior edge lengths. On the hemisphere every boundary anchor has
Area(B(b, pi/2)) = pi, and Tonelli (``IncidenceFubini.lean``) gives
mean_i Area(B(b_i, pi/2)) = int_M cap_frac <= Area(M) / 2. So a feasible filling with
Ball < pi would break the "mean half-ball >= pi" route to Area >= 2 pi, which is
what this search is looking for.

Smooth surrogate (used only inside the optimizer). The distance field d(b_i, .) is
computed by Dijkstra on a ``--obj-k`` Steiner graph. Inside each flat face it is
d(b_i, c) = min_q d(b_i, q) + |q - c| over the face's boundary nodes q, evaluated at the
centroids c of the ``--obj-msub``^2 sub-triangles. The sublevel area is

    A_i(t) = sum_f area_f * mean_c ramp((t - d(b_i, c)) / tau),   t = pi / 2,

with ``ramp`` the C^1 smoothstep from 0 to 1 on [-tau, tau]. Its exact gradient has
three parts: Heron (d area_f / dl), the in-face segment |q - c| (law-of-cosines
layout), and d(b_i, q), whose gradient is pushed back along the shortest-path tree
(subtree sums of the node adjoints, computed level by level after pointer-jumping
the tree depths). No finite differences enter the optimizer.

Feasibility penalties (as in ``discover_extremal_metrics.py``):
  * triangle log barrier on l_a + l_b - l_c - 1e-3 (same weight, same stiff C^1
    extension below 1e-3), shifted so it vanishes with zero slope for slack >=
    ``--barrier-cap``: the unshifted -log is unbounded below as slacks grow, and since
    the half-ball area does not grow with the metric scale, it would reward
    inflating every edge (see ``capped_barrier_grad``),
  * w * sum_i max(0, pi + 1e-3 - theta(b_i))^2 on boundary cone angles,
  * w * sum_ij max(0, d_S1(b_i, b_j) - d_16(b_i, b_j))^2 on the k = 16 Steiner graph,
with penalty continuation w = 1e2, 1e3, 1e4 (L-BFGS-B with restarted memory), then a
normalized diminishing-step subgradient polish at w = 1e4 (the Steiner term is only
piecewise smooth), feasibility restoration (radial rescale or blend toward the
certified start, by bisection; the candidate with the smaller surrogate wins), and
certification on the k = 48 Steiner graph at strict tolerance 1e-10.

Reported values (before and after) use the *exact* piecewise-linear sublevel area of
``search_genus2_invariant.py`` (K = 24 Steiner points, 4^2 sub-triangles per face),
not the surrogate:
  * mean_ball_area / pi,
  * total_area / (2 pi),
  * cap_deficit = total_area / 2 - mean_ball_area = int_M (1/2 - cap_frac) >= 0.

A Steiner graph only upper-bounds intrinsic distance, so certification is strong
numerical evidence of feasibility, not a proof.

Usage:  .venv/bin/python3 scripts/adversarial_ball_hunt.py
        .venv/bin/python3 scripts/adversarial_ball_hunt.py --check-grad
"""

from __future__ import annotations

import argparse
import json
import os
import sys
import time
from concurrent.futures import ProcessPoolExecutor, as_completed
from pathlib import Path

import numpy as np
from scipy.sparse.csgraph import dijkstra

sys.path.insert(0, str(Path(__file__).resolve().parent))
from discover_extremal_metrics import (  # noqa: E402
    BARRIER_DELTA,
    BARRIER_STIFF,
    INVALID_VALUE,
    GradFillingProblem,
    GradPathDistance,
    barrier_grad,
)
from explore_genus2 import (  # noqa: E402
    BARRIER,
    EPS_LEN,
    EPS_TRI,
    TWO_PI,
    PathDistance,
    build_mesh,
    heron_area_grad,
)
from search_genus2_invariant import (  # noqa: E402
    best_runs,
    face_layout,
    face_nodes,
    lattice_field,
    sorted_corners,
    sub_lattice,
    sublevel_area,
    weighted_graph,
)

ROOT = Path(__file__).resolve().parent.parent
SRC = ROOT / "benchmarks" / "extremal_bound_discovery.json"
N_B = 24
RADIUS = np.pi / 2
STAGES = (1e2, 1e3, 1e4)


# ---------------------------------------------------------------------------
# Geometry helpers with exact gradients
# ---------------------------------------------------------------------------


def face_frame(lengths: np.ndarray, face_edges: np.ndarray):
    """Planar layout ``A = 0, B = (l_c, 0), C = (x, y)`` and d(x, y)/d(l_a, l_b, l_c)."""
    la, lb, lc = (lengths[face_edges[:, s]] for s in range(3))
    x = (lb * lb + lc * lc - la * la) / (2 * lc)
    y = np.sqrt(np.maximum(lb * lb - x * x, 1e-24))
    dx = np.stack([-la / lc, lb / lc, 1.0 - x / lc], axis=1)
    dy = np.stack([x * la / (lc * y), lb * (1.0 - x / lc) / y,
                   -x * (1.0 - x / lc) / y], axis=1)
    return lc, x, y, dx, dy


def bary_length_grad(frame, dbary: np.ndarray):
    """Length of the in-face vector with barycentric difference ``dbary`` (F, ..., 3).

    Returns ``w`` (F, ...) and ``dw`` (F, ..., 3), the partials w.r.t. the face's
    ``(l_a, l_b, l_c)``.
    """
    lc, x, y, dx, dy = frame
    extra = (None,) * (dbary.ndim - 2)
    sl = (slice(None),) + extra
    d1, d2 = dbary[..., 1], dbary[..., 2]
    vx, vy = d1 * lc[sl] + d2 * x[sl], d2 * y[sl]
    w = np.maximum(np.hypot(vx, vy), 1e-12)
    dvx = d2[..., None] * dx[sl + (slice(None),)]
    dvx[..., 2] += d1
    dvy = d2[..., None] * dy[sl + (slice(None),)]
    dw = (vx[..., None] * dvx + vy[..., None] * dvy) / w[..., None]
    return w, dw


def face_area_grad(lengths: np.ndarray, face_edges: np.ndarray):
    """Per-face Heron area K_f and dK_f / d(l_a, l_b, l_c) = l_a (l_b^2 + l_c^2 - l_a^2) / 8K."""
    la, lb, lc = (lengths[face_edges[:, s]] for s in range(3))
    q = 2 * (la * la * lb * lb + lb * lb * lc * lc + lc * lc * la * la) \
        - la**4 - lb**4 - lc**4
    K = 0.25 * np.sqrt(np.maximum(q, 1e-28))
    dK = np.stack([la * (lb * lb + lc * lc - la * la), lb * (lc * lc + la * la - lb * lb),
                   lc * (la * la + lb * lb - lc * lc)], axis=1) / (8 * K[:, None])
    return K, dK


def smoothstep_ramp(d: np.ndarray, t: float, tau: float):
    """C^1 ramp: 1 for d <= t - tau, 0 for d >= t + tau; value and d/dd."""
    s = np.clip((t + tau - d) / (2 * tau), 0.0, 1.0)
    return s * s * (3 - 2 * s), -6 * s * (1 - s) / (2 * tau)


def tree_subtree_sums(adj: np.ndarray, pred: np.ndarray) -> tuple[np.ndarray, np.ndarray]:
    """Subtree sums of node adjoints on the shortest-path forests ``pred`` (S, N).

    Returns ``(acc, parent)`` on the flattened S * N index. ``acc[v]`` is the sum of
    ``adj`` over the subtree rooted at v, which is the coefficient of the tree segment
    (parent(v), v) in d(sum_n adj_n d_n)/d(segment lengths). Depths come from pointer
    jumping (list ranking), then sums are pushed up one depth level at a time.
    """
    S, N = pred.shape
    idx = np.arange(S * N)
    flat = np.where(pred >= 0, pred + (np.arange(S) * N)[:, None], -1).ravel()
    parent = np.where(flat >= 0, flat, idx)
    dep = (parent != idx).astype(np.int64)
    nxt = parent.copy()
    # invariant: dep[v] = hops from v to nxt[v]; roots are fixed points with dep 0
    while not np.array_equal(nxt[nxt], nxt):
        dep, nxt = dep + dep[nxt], nxt[nxt]
    acc = adj.ravel().astype(float).copy()
    order = np.argsort(-dep, kind="stable")
    dsorted = dep[order]
    bounds = np.flatnonzero(np.diff(dsorted)) + 1
    for grp in np.split(order, bounds):
        if dep[grp[0]] == 0:
            break
        np.add.at(acc, parent[grp], acc[grp])
    return acc, parent


# ---------------------------------------------------------------------------
# Smooth boundary-averaged half-ball area
# ---------------------------------------------------------------------------


class BallSurrogate:
    """``mean_i A_i(pi/2)`` with a smoothstep sublevel ramp and its exact gradient."""

    def __init__(self, mesh, k: int, m_sub: int, tau: float, radius: float = RADIUS):
        self.mesh, self.tau, self.radius = mesh, tau, radius
        self.gpd = GradPathDistance(mesh, k)
        self.N = self.gpd.n_nodes
        self.bnd = np.array(mesh.boundary)
        self.ids, bws = face_nodes(mesh, k)  # (F, Q), (F, Q, 3)
        pts, tris = sub_lattice(m_sub)
        cb = pts[tris].mean(axis=1)  # (C, 3) sub-triangle centroids
        self.dbary = bws[:, :, None, :] - cb[None, None, :, :]  # (F, Q, C, 3)
        self.C = len(cb)

    def distances(self, ell: np.ndarray):
        w, dw = self.gpd.segment_geometry(ell)
        g = self.gpd.graph.copy()
        g.data = w[self.gpd.order]
        dist, pred = dijkstra(g, directed=True, indices=self.bnd, return_predecessors=True)
        return dist, pred, dw

    def value_grad(self, ell: np.ndarray, grad: bool = True):
        fe = self.mesh.face_edges
        F, C, S = len(fe), self.C, len(self.bnd)
        dist, pred, dw = self.distances(ell)
        frame = face_frame(np.maximum(ell, 1e-9), fe)
        e, de = bary_length_grad(frame, self.dbary)  # (F, Q, C), (F, Q, C, 3)
        tot = dist[:, self.ids][..., None] + e[None]  # (S, F, Q, C)
        jstar = tot.argmin(axis=2)  # (S, F, C)
        d = np.take_along_axis(tot, jstar[:, :, None, :], axis=2)[:, :, 0, :]
        r, dr = smoothstep_ramp(d, self.radius, self.tau)
        K, dK = face_area_grad(ell, fe)
        frac = r.mean(axis=2)  # (S, F)
        balls = frac @ K  # (S,)
        val = float(balls.mean())
        if not grad:
            return val, balls
        gl = np.zeros_like(ell)
        coef_k = frac.mean(axis=0)
        gcoef = dr * K[None, :, None] / (C * S)  # d val / d d(b_i, c), (S, F, C)
        fi = np.arange(F)[None, :, None]
        ci = np.arange(C)[None, None, :]
        de_sel = de[fi, jstar, ci]  # (S, F, C, 3)
        inface = np.einsum("sfc,sfck->fk", gcoef, de_sel)
        for s in range(3):
            np.add.at(gl, fe[:, s], coef_k * dK[:, s] + inface[:, s])
        # d(b_i, q*) part: node adjoints pushed back along the shortest-path tree
        nodes = self.ids[fi, jstar]  # (S, F, C)
        adj = np.zeros(S * self.N)
        flat = (np.arange(S)[:, None, None] * self.N + nodes).ravel()
        np.add.at(adj, flat, gcoef.ravel())
        acc, parent = tree_subtree_sums(adj.reshape(S, self.N), pred)
        live = np.flatnonzero((acc != 0) & (parent != np.arange(S * self.N)))
        if len(live):
            v, p = live % self.N, parent[live] % self.N
            seg = self.gpd.key_seg[np.searchsorted(self.gpd.keys, p * self.N + v)]
            seg_coef = np.bincount(seg, weights=acc[live], minlength=len(dw))
            fs = fe[self.gpd.faces_of]
            for s in range(3):
                np.add.at(gl, fs[:, s], seg_coef * dw[:, s])
        return val, gl


# ---------------------------------------------------------------------------
# Exact (PL) evaluator, as in search_genus2_invariant.py
# ---------------------------------------------------------------------------


class ExactBallEvaluator:
    def __init__(self, mesh, k: int = 24, m_sub: int = 4):
        self.mesh = mesh
        self.pd = PathDistance(mesh, k)
        self.ids, self.bws = face_nodes(mesh, k)
        self.lat_bw, self.tris = sub_lattice(m_sub)
        self.bnd = np.array(mesh.boundary)

    def __call__(self, ell: np.ndarray) -> dict:
        fe = self.mesh.face_edges
        area = float(heron_area_grad(ell, fe)[0])
        g = weighted_graph(self.pd, ell)
        d_b = dijkstra(g, directed=True, indices=self.bnd)
        P = face_layout(ell, fe)
        node_xy = np.einsum("fqs,fsd->fqd", self.bws, P)
        lat_xy = np.einsum("ps,fsd->fpd", self.lat_bw, P)
        field = lattice_field(d_b, self.ids, node_xy, lat_xy)
        vals = field[:, :, self.tris].reshape(len(self.bnd), -1, 3)
        xy = lat_xy[:, self.tris, :].reshape(-1, 3, 2)
        v, _, sub_area = sorted_corners(vals, xy)
        balls = sublevel_area(v, sub_area, RADIUS)
        mean = float(balls.mean())
        return {
            "total_area": area,
            "total_area_over_2pi": area / TWO_PI,
            "mean_ball_area": mean,
            "mean_ball_area_over_pi": mean / np.pi,
            "min_ball_area": float(balls.min()),
            "max_ball_area": float(balls.max()),
            "cap_deficit": area / 2 - mean,
            "cap_deficit_over_area": (area / 2 - mean) / area,
            "per_anchor_ball_area": balls.tolist(),
        }


# ---------------------------------------------------------------------------
# Penalized problem
# ---------------------------------------------------------------------------


def capped_barrier_grad(slack: np.ndarray, cap: float, delta: float = BARRIER_DELTA):
    """``barrier_grad`` shifted to vanish, with zero slope, for ``slack >= cap``.

    ``BARRIER * (-log(s / cap) + s / cap - 1)`` on ``[delta, cap]``, 0 above ``cap``,
    and the same linear + ``BARRIER_STIFF`` quadratic continuation below ``delta``.
    The plain ``-log`` keeps decreasing as slacks grow; with total area as the
    objective, area growth stops that, but the half-ball area is bounded, so the
    plain barrier would reward inflating the whole metric.
    """
    inner = np.clip(slack, delta, cap)
    f = BARRIER * (-np.log(inner / cap) + inner / cap - 1.0)
    fp = BARRIER * (-1.0 / inner + 1.0 / cap)
    out = np.maximum(delta - slack, 0.0)
    below = slack < delta
    val = float((f + np.where(below, fp * (slack - inner), 0.0)).sum()
                + BARRIER_STIFF * (out @ out))
    return val, fp - 2.0 * BARRIER_STIFF * out


class BallHuntProblem(GradFillingProblem):
    """``GradFillingProblem`` with Heron area swapped for the half-ball surrogate."""

    def __init__(self, mesh, cfg: dict):
        super().__init__(mesh, cfg["feas_k"], cfg["certify_k"], cfg["angle_margin"])
        self.ball = BallSurrogate(mesh, cfg["obj_k"], cfg["obj_msub"], cfg["tau"])
        self.barrier_cap = cfg["barrier_cap"]

    def objective_grad(self, x: np.ndarray, weight: float):
        val, grad = super().objective_grad(x, weight)
        if val >= INVALID_VALUE:
            return val, grad
        ell = self.lengths(x)
        area, ag = heron_area_grad(ell, self.mesh.face_edges)
        b, bg = self.ball.value_grad(ell)
        slack = self.T @ x + self.T_const
        bval, bd = barrier_grad(slack)
        cval, cd = capped_barrier_grad(slack, self.barrier_cap)
        val = val - area + b - bval + cval
        grad = grad + (bg - ag)[self.free] + self.T.T @ (cd - bd)
        return val, grad

    def surrogate(self, x: np.ndarray) -> float:
        return self.ball.value_grad(self.lengths(x), grad=False)[0]

    def subgradient_polish(self, x: np.ndarray, weight: float, iters: int, step0: float):
        """Normalized subgradient steps ``step0 / sqrt(k + 1)``; keeps the best iterate."""
        t0 = time.time()
        f, g = self.objective_grad(x, weight)
        f_start, best_f, best_x, taken = f, f, x, 0
        for k in range(iters):
            gn = float(np.linalg.norm(g))
            if gn == 0.0:
                break
            xn = np.maximum(x - step0 / np.sqrt(k + 1) * g / gn, EPS_LEN)
            fn, gnew = self.objective_grad(xn, weight)
            if fn >= INVALID_VALUE:
                step0 *= 0.5
                continue
            x, f, g, taken = xn, fn, gnew, taken + 1
            if f < best_f:
                best_f, best_x = f, x
        info = {"iters": iters, "steps_taken": taken, "final_step0": step0,
                "objective_before": float(f_start), "objective_after": float(best_f),
                "seconds": round(time.time() - t0, 2)}
        info.update(self.metrics(best_x))
        info["surrogate_mean_ball"] = self.surrogate(best_x)
        return best_x, info

    def restore_min_ball(self, x: np.ndarray, x_safe: np.ndarray, tol: float,
                         iters: int = 40):
        """Strictly feasible point on the rescale / blend families with least surrogate.

        Same two 1-D families and bisection as ``FillingProblem.restore``; only the
        selection criterion differs (half-ball surrogate instead of Heron area).
        """
        def bisect(path, lo, hi):  # path(lo) infeasible, path(hi) feasible
            for _ in range(iters):
                mid = 0.5 * (lo + hi)
                lo, hi = (lo, mid) if self.ok(path(mid), tol) else (mid, hi)
            return hi

        cands = []
        if self.ok(x, tol):
            cands.append((x, {"mode": "as_is"}))
        else:
            s, step = 1.0, 0.01
            while s < 8.0:
                s_next = s + step
                if self.tri_slack(s_next * x) < EPS_TRI - 1e-9:
                    break
                if self.ok(s_next * x, tol):
                    s = bisect(lambda z: z * x, s, s_next)
                    cands.append((s * x, {"mode": "scale", "scale": s}))
                    break
                s, step = s_next, 2 * step
            t = bisect(lambda z: (1.0 - z) * x + z * x_safe, 0.0, 1.0)
            cands.append(((1.0 - t) * x + t * x_safe, {"mode": "blend_to_start", "t": t}))
        scored = [(self.surrogate(c), c, how) for c, how in cands]
        val, best, how = min(scored, key=lambda s: s[0])
        how = {**how, "surrogate_mean_ball": val,
               "candidates": [{**h, "surrogate_mean_ball": v} for v, _, h in scored]}
        return best, how


# ---------------------------------------------------------------------------
# Gradient check (diagnostic only)
# ---------------------------------------------------------------------------


def check_gradients(genus: int, cfg: dict, h: float = 1e-6, n_dirs: int = 6) -> None:
    data = json.loads(SRC.read_text())
    run = best_runs(data)[genus]
    mesh = build_mesh(genus, n_b=N_B)
    sur = BallSurrogate(mesh, cfg["obj_k"], cfg["obj_msub"], cfg["tau"])
    ell0 = np.array(run["final_edge_lengths"])
    free = ~mesh.bnd_edge_mask
    rng = np.random.default_rng(3)
    for scale in (1.0, 0.9):
        ell = ell0.copy()
        # tiny jitter: some faces sit at triangle slack ~ 1e-3, larger noise breaks them
        ell[free] *= scale * np.exp(1e-4 * rng.standard_normal(free.sum()))
        f, g = sur.value_grad(ell)
        errs = []
        for _ in range(n_dirs):
            v = np.zeros_like(ell)
            v[free] = rng.standard_normal(free.sum())
            v /= np.linalg.norm(v)
            fd = (sur.value_grad(ell + h * v, False)[0]
                  - sur.value_grad(ell - h * v, False)[0]) / (2 * h)
            errs.append(abs(fd - g @ v) / max(1e-8, abs(fd)))
        print(f"genus {genus} scale {scale}: ball={f:.6f} |g|={np.linalg.norm(g):.3e} "
              f"max rel. directional error={max(errs):.2e}", flush=True)


# ---------------------------------------------------------------------------
# Driver
# ---------------------------------------------------------------------------


def hunt_job(genus: int, restart: int, run: dict, cfg: dict) -> dict:
    t_all = time.time()
    tag = f"g={genus} r={restart}"
    mesh = build_mesh(genus, n_b=N_B)
    prob = BallHuntProblem(mesh, cfg)
    evaluator = ExactBallEvaluator(mesh, cfg["eval_k"], cfg["eval_msub"])
    tol = cfg["strict_tol"]
    ell0 = np.array(run["final_edge_lengths"])
    assert len(ell0) == len(mesh.edges), "mesh does not match stored edge vector"
    assert np.allclose(ell0[mesh.bnd_edge_mask], TWO_PI / N_B), "boundary not uniform"
    x_safe = ell0[prob.free]

    before = evaluator(ell0)
    before["surrogate_mean_ball"] = prob.surrogate(x_safe)
    cert0 = prob.certify(x_safe, tol)
    cert0["k_certify_violation"] = cert0.pop("k16_violation")
    print(f"  [{tag}] start ball/pi={before['mean_ball_area_over_pi']:.5f} "
          f"A/2pi={before['total_area_over_2pi']:.5f} "
          f"strict={cert0['strictly_feasible']}", flush=True)

    x = x_safe
    if restart > 0:
        rng = np.random.default_rng(7700 * (genus + 1) + restart)
        x = x_safe * np.exp(cfg["perturb"] * rng.standard_normal(len(x_safe)))

    stages = []
    for w in cfg["stages"]:
        x, info = prob.run_stage(x, w, cfg["maxiter"], max_cycles=cfg["max_cycles"])
        info["surrogate_mean_ball"] = prob.surrogate(x)
        stages.append(info)
        print(f"  [{tag}] w={w:.0e} ball~={info['surrogate_mean_ball']:.5f} "
              f"A={info['area']:.4f} ang={info['min_boundary_angle_over_pi']:.4f}pi "
              f"nit={info['nit']} ({info['seconds']} s)", flush=True)

    x, sub = prob.subgradient_polish(x, cfg["stages"][-1], cfg["subgrad_iters"],
                                     cfg["subgrad_step"])
    print(f"  [{tag}] subgradient ball~={sub['surrogate_mean_ball']:.5f} "
          f"({sub['seconds']} s)", flush=True)

    t0 = time.time()
    x_fin, how = prob.restore_min_ball(x, x_safe, tol)
    final = {**how, "restore_seconds": round(time.time() - t0, 1)}
    final.update(prob.certify(x_fin, tol))
    final["certify_k"] = cfg["certify_k"]
    final["k_certify_violation"] = final.pop("k16_violation")
    ell = prob.lengths(x_fin)
    after = evaluator(ell)
    after["surrogate_mean_ball"] = how["surrogate_mean_ball"]
    print(f"  [{tag}] final ball/pi={after['mean_ball_area_over_pi']:.5f} "
          f"A/2pi={after['total_area_over_2pi']:.5f} "
          f"k{cfg['certify_k']}={final['k_certify_violation']:.1e} "
          f"strict={final['strictly_feasible']} ({round(time.time() - t_all)} s)",
          flush=True)
    return {"genus": genus, "restart": restart, "source_restart": run["restart"],
            "mesh": mesh.info, "start_certification": cert0, "before": before,
            "stages": stages, "subgradient": sub, "final": final, "after": after,
            "final_edge_lengths": ell.tolist(), "seconds": round(time.time() - t_all, 1)}


def print_table(summary: dict) -> None:
    head = (f"{'g':>2} {'r':>2} {'strict':>6} | {'ball/pi before':>14} {'after':>9} | "
            f"{'A/2pi before':>12} {'after':>9} | {'cap_def before':>14} {'after':>9}")
    print("\n" + head)
    print("-" * len(head))
    for g, s in summary.items():
        if s is None:
            print(f"{g:>2}  -- no strictly feasible result")
            continue
        b, a = s["before"], s["after"]
        print(f"{g:>2} {s['restart']:>2} {str(s['strictly_feasible']):>6} | "
              f"{b['mean_ball_area_over_pi']:>14.6f} {a['mean_ball_area_over_pi']:>9.6f} | "
              f"{b['total_area_over_2pi']:>12.6f} {a['total_area_over_2pi']:>9.6f} | "
              f"{b['cap_deficit']:>14.6f} {a['cap_deficit']:>9.6f}")


def main():
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--genera", type=int, nargs="+", default=[0, 1, 2])
    ap.add_argument("--restarts", type=int, default=1,
                    help="restart 0 starts at the certified metric, r > 0 perturbs it")
    ap.add_argument("--perturb", type=float, default=0.03,
                    help="log-normal jitter of interior lengths for restarts r > 0")
    ap.add_argument("--maxiter", type=int, default=1500, help="L-BFGS-B iterations/stage")
    ap.add_argument("--max-cycles", type=int, default=20)
    ap.add_argument("--stages", type=float, nargs="+", default=list(STAGES))
    ap.add_argument("--subgrad-iters", type=int, default=300)
    ap.add_argument("--subgrad-step", type=float, default=2e-3)
    ap.add_argument("--feas-k", type=int, default=16, help="Steiner k of the penalty")
    ap.add_argument("--certify-k", type=int, default=48)
    ap.add_argument("--strict-tol", type=float, default=1e-10)
    ap.add_argument("--angle-margin", type=float, default=1e-3)
    ap.add_argument("--barrier-cap", type=float, default=0.05,
                    help="triangle barrier vanishes (C^1) for slack >= this")
    ap.add_argument("--obj-k", type=int, default=8, help="Steiner k of the ball surrogate")
    ap.add_argument("--obj-msub", type=int, default=4)
    ap.add_argument("--tau", type=float, default=0.05, help="ramp half-width at pi/2")
    ap.add_argument("--eval-k", type=int, default=24)
    ap.add_argument("--eval-msub", type=int, default=4)
    ap.add_argument("--workers", type=int, default=min(4, os.cpu_count() or 1))
    ap.add_argument("--check-grad", action="store_true")
    ap.add_argument("--out", default="benchmarks/adversarial_ball_hunt.json")
    args = ap.parse_args()
    cfg = vars(args)

    if args.check_grad:
        for g in args.genera:
            check_gradients(g, cfg)
        return

    t0 = time.time()
    best = best_runs(json.loads(SRC.read_text()))
    jobs = [(g, r) for g in sorted(args.genera, reverse=True) for r in range(args.restarts)]
    print(f"{len(jobs)} jobs on {min(args.workers, len(jobs))} workers", flush=True)
    runs = []
    with ProcessPoolExecutor(max_workers=min(args.workers, len(jobs))) as ex:
        futs = [ex.submit(hunt_job, g, r, best[g], cfg) for g, r in jobs]
        for fut in as_completed(futs):
            runs.append(fut.result())
    runs.sort(key=lambda r: (r["genus"], r["restart"]))

    summary = {}
    for g in args.genera:
        ok = [r for r in runs if r["genus"] == g and r["final"]["strictly_feasible"]]
        if not ok:
            summary[str(g)] = None
            continue
        b = min(ok, key=lambda r: r["after"]["mean_ball_area"])
        strip = ("per_anchor_ball_area",)
        summary[str(g)] = {
            "restart": b["restart"], "strictly_feasible": True,
            "k_certify_violation": b["final"]["k_certify_violation"],
            "exact_lower_bound": b["final"]["exact_lower_bound"],
            "min_boundary_angle_over_pi": b["final"]["min_boundary_angle_over_pi"],
            "before": {k: v for k, v in b["before"].items() if k not in strip},
            "after": {k: v for k, v in b["after"].items() if k not in strip},
            "mean_ball_below_pi": b["after"]["mean_ball_area"] < np.pi,
        }
    print_table(summary)

    out = {
        "description": "Adversarial L-BFGS-B + subgradient hunt minimizing the "
                       "boundary-averaged half-ball area (1/n_b) sum_i Area(B(b_i, pi/2)) "
                       "over the certified n_b = 24 fillings (genus 0-2), with the "
                       "total-area search's feasibility penalties and k = 48 certification.",
        "source": str(SRC.relative_to(ROOT)),
        "definitions": {
            "mean_ball_area": "exact PL sublevel area of d(b_i, .) < pi/2, mean over b_i "
                              "(K = eval_k Steiner graph, eval_msub^2 sub-triangles/face)",
            "cap_deficit": "total_area / 2 - mean_ball_area = int_M (1/2 - cap_frac)",
            "surrogate_mean_ball": "smoothstep-ramped centroid quadrature used by the "
                                   "optimizer (obj_k, obj_msub, tau)",
        },
        "config": {**cfg, "radius": RADIUS, "eps_tri": EPS_TRI, "eps_length": EPS_LEN},
        "reference": {"pi": np.pi, "two_pi": TWO_PI},
        "summary": summary,
        "runs": runs,
        "total_seconds": round(time.time() - t0, 1),
    }
    Path(args.out).parent.mkdir(parents=True, exist_ok=True)
    Path(args.out).write_text(json.dumps(out, indent=1) + "\n")
    print(f"\nSaved {args.out} ({out['total_seconds']} s)")


if __name__ == "__main__":
    main()
