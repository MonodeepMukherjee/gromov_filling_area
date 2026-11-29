"""Midpoint-subdivision warm starts (genus 0-2, N_b = 48) and proportional-ring L^inf_n ceilings.

Part A -- 1-to-4 midpoint-subdivision warm start. The best strictly feasible N_b = 24
metrics of ``benchmarks/extremal_bound_discovery.json`` (certified on k = 48) are refined
by the exact 1-to-4 midpoint subdivision of every flat triangle: each edge is split into
two halves, and each face gets three mid-segments of half the length of the parallel side.
The refined piecewise-flat surface is *the same metric space*, so its area is exactly the
coarse area. The boundary doubles to 48 vertices, and every boundary edge has length
2 pi / 48, so the refined metric has the boundary data of the N_b = 48 problem.

The refinement does *not* automatically satisfy the N_b = 48 constraints:

* the new boundary midpoints must satisfy d_int(m, b) >= d_S1(m, b) for all boundary
  pairs, which the coarse constraints (stated only at the 24 old vertices) do not imply;
* every triangle slack halves, and the strict margin EPS_TRI = 1e-3 is absolute;
* each new boundary midpoint has cone angle exactly pi (strictness is tested with >=).

So each start is tested as is and, if needed, restored by the smallest uniform scale of
the interior edges that is strictly feasible. Interior edges grow while boundary edges stay
fixed, which raises every boundary cone angle. The start's area increase is recorded.

Trajectory 0 of each genus starts from the exact refinement. The others apply a smooth
discrete conformal jitter (per-vertex log factor, zero on the boundary) of amplitude
0.005-0.04 before the feasibility scaling. Each trajectory runs the exact-subgradient engine
(L-BFGS-B alternated with normalized subgradient kicks) at penalty weights 1e3 and 1e4 on
the k = 16 Steiner graph within a stage budget (triangle log-barrier weight 1e-2 / 16, see
``make_problem``), a feasibility restore bounded by 300 s on the edge + k = 16 graphs, and a
certification session: the k = 64 Steiner graph is built on demand (at most ``--cert-slots``
at a time, for memory); the optimized point and the start are each rescaled by the smallest
bisected interior scale that is strictly feasible at tolerance 1e-10, the smaller certified
area is kept, and the exact corner-cut test is applied.

History: a first run trained on k = 8 (16 trajectories per genus, 2 certification slots).
k = 8 misses shortcuts that k = 64 finds on the refined mesh, so its optimized metrics needed
a 1.4-3.6 % interior rescale at certification; it also swapped. It was stopped after 4 Part A
and 4 Part B (n = 15) runs. Its partial output is kept in
``benchmarks/midpoint_subdivision_sprint_v1_partial.json``, and its n = 15 runs (same Part B
configuration) are merged into this run.

Part B -- proportional-ring L^inf_n ceilings. Minimal mu_H^2 area (Mathlib units: round
hemisphere = 8) of triangulated disks spanning the equidistant n-anchor Kuratowski curve,
odd n in {3, ..., 15}, with M = 2 n round(128 / 2n) boundary vertices and R = 8 rings
(1 + 7 M interior vertices, about 1024 vertices in all) instead of 4 rings at N_b ~ 192.
Each value is an UPPER bound ("ceiling") on the minimal filling area of gamma_n.

Every job has a hard wall-clock budget. Steiner certification is numerical evidence of
feasibility, not a proof.

Usage:  .venv/bin/python3 scripts/midpoint_subdivision_sprint.py --workers 7
        .venv/bin/python3 scripts/midpoint_subdivision_sprint.py --probe 2
"""

from __future__ import annotations

import argparse
import json
import os
import resource
import sys
import time
from concurrent.futures import ProcessPoolExecutor, as_completed
from pathlib import Path

for _var in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS",
             "VECLIB_MAXIMUM_THREADS", "NUMEXPR_NUM_THREADS"):
    os.environ.setdefault(_var, "1")

import numpy as np  # noqa: E402

sys.path.insert(0, str(Path(__file__).resolve().parent))
from explore_genus2 import (  # noqa: E402
    EPS_TRI, TWO_PI, Mesh, PathDistance, build_mesh, validate)
from intense_two_hour_discovery import FastWarm  # noqa: E402
from overnight_systolic_discovery import WarmProblem as WarmRestore  # noqa: E402
from overnight_systolic_discovery import linf_job, summarize_a  # noqa: E402

SOURCE = Path("benchmarks/extremal_bound_discovery.json")
PART_A_STAGES = (1e3, 1e4)


# ---------------------------------------------------------------------------
# Exact 1-to-4 midpoint subdivision of a piecewise-flat metric
# ---------------------------------------------------------------------------


def mesh_from_faces(genus: int, faces: list[tuple[int, int, int]], bnd: list[int]) -> Mesh:
    """``build_mesh`` post-processing (relabel, edges, face_edges, validation)."""
    verts = sorted({v for f in faces for v in f})
    relabel = {v: i for i, v in enumerate(verts)}
    F = np.array([[relabel[v] for v in f] for f in faces], dtype=int)
    bnd = [relabel[v] for v in bnd]
    eidx: dict[tuple[int, int], int] = {}
    face_edges = np.zeros_like(F)
    for fi, (a, b, c) in enumerate(F):
        for slot, (u, v) in enumerate(((b, c), (c, a), (a, b))):
            key = (min(u, v), max(u, v))
            if key not in eidx:
                eidx[key] = len(eidx)
            face_edges[fi, slot] = eidx[key]
    edges = np.array(sorted(eidx, key=eidx.get), dtype=int)
    n_b = len(bnd)
    bnd_pairs = {(min(bnd[i], bnd[(i + 1) % n_b]), max(bnd[i], bnd[(i + 1) % n_b]))
                 for i in range(n_b)}
    mask = np.array([tuple(e) in bnd_pairs for e in edges])
    mesh = Mesh(genus, F, edges, face_edges, bnd, mask, len(verts))
    validate(mesh, set(bnd))
    return mesh


def subdivide_metric(mesh: Mesh, ell: np.ndarray) -> tuple[Mesh, np.ndarray]:
    """Exact 1-to-4 midpoint subdivision of the flat metric ``ell`` on ``mesh``.

    Returns the refined mesh (boundary interleaved ``b_0, m_01, b_1, ...``, so boundary
    vertex ``k`` sits at angle ``2 pi k / 2 n_b``) and its edge lengths."""
    eid = {tuple(e): i for i, e in enumerate(mesh.edges.tolist())}

    def L(u, v):
        return ell[eid[(min(u, v), max(u, v))]]

    nv = mesh.n_vertices
    mid: dict[tuple[int, int], int] = {}

    def m(u, v):
        nonlocal nv
        key = (min(u, v), max(u, v))
        if key not in mid:
            mid[key] = nv
            nv += 1
        return mid[key]

    faces, length = [], {}

    def put(u, v, val):
        key = (min(u, v), max(u, v))
        if key in length:
            assert abs(length[key] - val) < 1e-12
        length[key] = val

    for a, b, c in mesh.faces.tolist():
        ab, bc, ca = m(a, b), m(b, c), m(c, a)
        faces += [(a, ab, ca), (ab, b, bc), (ca, bc, c), (ab, bc, ca)]
        for u, v in ((a, b), (b, c), (c, a)):
            put(u, m(u, v), 0.5 * L(u, v))
            put(m(u, v), v, 0.5 * L(u, v))
        put(ab, bc, 0.5 * L(c, a))  # mid-segment parallel to ca
        put(bc, ca, 0.5 * L(a, b))
        put(ca, ab, 0.5 * L(b, c))
    bnd = mesh.boundary
    n_b = len(bnd)
    new_bnd = []
    for i in range(n_b):
        new_bnd += [bnd[i], m(bnd[i], bnd[(i + 1) % n_b])]
    fine = mesh_from_faces(mesh.genus, faces, new_bnd)
    # mesh_from_faces relabels with sorted vertex ids; ids are already 0..nv-1
    ell_f = np.array([length[tuple(e)] for e in fine.edges.tolist()])
    return fine, ell_f


def best_coarse(genus: int) -> dict:
    runs = json.loads(SOURCE.read_text())["metric"]["runs"]
    ok = [r for r in runs if r["genus"] == genus and r["final"]["strictly_feasible"]]
    return min(ok, key=lambda r: r["final"]["area"])


def heron(ell, fe):
    la, lb, lc = (ell[fe[:, s]] for s in range(3))
    q = 2 * (la**2 * lb**2 + lb**2 * lc**2 + lc**2 * la**2) - la**4 - lb**4 - lc**4
    return float(0.25 * np.sqrt(np.maximum(q, 0.0)).sum())


# ---------------------------------------------------------------------------
# Part A
# ---------------------------------------------------------------------------


class LeanPathDistance(PathDistance):
    """Memory-lean, vectorized build of the same Steiner graph as ``PathDistance``.

    The stock builder keeps a Python set of all node pairs and int64/float64 arrays (about
    2.8 GB at k = 64 on the 904-face genus-2 refinement). Pairs inside one face are unique
    to that face, except pairs of nodes on a common edge, which are kept only by the first
    face containing that edge (as in the stock builder). Index arrays are int32 (weights stay
    float64, so distances match the stock builder exactly), and the CSR data is overwritten
    in place on each call."""

    def __init__(self, mesh: Mesh, k: int):  # noqa: D107 -- no super().__init__ on purpose
        self.mesh, self.k = mesh, k
        V, E, F = mesh.n_vertices, len(mesh.edges), len(mesh.faces)
        self.n_nodes = n = V + E * k
        nloc = 3 + 3 * k
        ts = np.arange(1, k + 1) / (k + 1)
        gid = np.zeros((F, nloc), dtype=np.int64)
        W = np.zeros((F, nloc, 3))
        on_edge = np.full(nloc, -1)  # local edge slot of each Steiner node
        faces = mesh.faces
        gid[:, :3] = faces
        for s_ in range(3):
            W[:, s_, s_] = 1.0
        owner = np.full(E, -1)
        for fi in range(F):
            for s_ in range(3):
                e = mesh.face_edges[fi, s_]
                if owner[e] < 0:
                    owner[e] = fi
        for slot, (p, q) in enumerate(((1, 2), (2, 0), (0, 1))):
            ek = mesh.face_edges[:, slot]
            u = mesh.edges[ek, 0]
            fwd = faces[:, p] == u  # t measured from vertex p (else from q)
            for t_i, t in enumerate(ts):
                c = 3 + slot * k + t_i
                gid[:, c] = V + ek * k + t_i
                on_edge[c] = slot
                W[:, c, p] = np.where(fwd, 1.0 - t, t)
                W[:, c, q] = np.where(fwd, t, 1.0 - t)
        xs, ys = np.triu_indices(nloc, 1)
        ends = {0: (1, 2), 1: (2, 0), 2: (0, 1)}  # endpoints of the edge in each slot

        def edge_of(a):  # local edge slots containing local node a
            return {int(on_edge[a])} if on_edge[a] >= 0 else {
                sl for sl, (p, q) in ends.items() if a in (p, q)}
        shared = np.array([bool(edge_of(a) & edge_of(b)) for a, b in zip(xs, ys)])
        sh_slot = np.array([min(edge_of(a) & edge_of(b)) if sh else -1
                            for a, b, sh in zip(xs, ys, shared)])
        keep = np.ones((F, len(xs)), dtype=bool)
        for sl in range(3):
            cols_ = np.flatnonzero(sh_slot == sl)
            not_owner = owner[mesh.face_edges[:, sl]] != np.arange(F)
            keep[np.ix_(not_owner, cols_)] = False
        fi_idx, pi_idx = np.nonzero(keep)
        a, b = gid[fi_idx, xs[pi_idx]], gid[fi_idx, ys[pi_idx]]
        self.faces_of = fi_idx.astype(np.int32)
        self.dw = W[fi_idx, xs[pi_idx]] - W[fi_idx, ys[pi_idx]]
        del W, keep
        m = len(a)
        r = np.concatenate([np.minimum(a, b), np.maximum(a, b)])
        c = np.concatenate([np.maximum(a, b), np.minimum(a, b)])
        del a, b
        from scipy.sparse import csr_matrix
        pat = csr_matrix((np.arange(1, 2 * m + 1, dtype=np.float64), (r, c)), shape=(n, n))
        del r, c
        pat.sort_indices()
        self.order = ((pat.data.astype(np.int64) - 1) % m).astype(np.int32)
        self.graph = pat
        from explore_genus2 import boundary_targets
        self.ii, self.jj, self.target = boundary_targets(len(mesh.boundary))
        self.bnd = np.array(mesh.boundary)
        self.n_segments = m

    def __call__(self, lengths: np.ndarray, chunk: int = 2_000_000) -> np.ndarray:
        from scipy.sparse.csgraph import shortest_path
        fe = self.mesh.face_edges
        lengths = np.maximum(lengths, 1e-9)
        la, lb, lc = (lengths[fe[:, s]] for s in range(3))
        x = (lb * lb + lc * lc - la * la) / (2 * lc)
        y = np.sqrt(np.maximum(lb * lb - x * x, 0.0))
        w = np.empty(self.n_segments)
        for i in range(0, self.n_segments, chunk):  # bounded temporaries
            f = self.faces_of[i:i + chunk]
            d1, d2 = self.dw[i:i + chunk, 1], self.dw[i:i + chunk, 2]
            w[i:i + chunk] = np.maximum(np.hypot(d1 * lc[f] + d2 * x[f], d2 * y[f]), 1e-12)
        self.graph.data[:] = w[self.order]
        del w
        dist = shortest_path(self.graph, method="D", directed=True, indices=self.bnd)
        return dist[self.ii, self.bnd[self.jj]]


_CERT_SEM = None


def _init_worker(sem):
    global _CERT_SEM
    _CERT_SEM = sem


class SubdivisionProblem(FastWarm):
    """Warm start from the refined coarse metric (optionally conformally jittered).

    Built with ``certify_k = steiner_k`` so that no k = 64 graph is held during the
    optimization; ``certification_session`` builds it on demand (under a semaphore)."""

    x_sub: np.ndarray

    def jittered(self, rng, amp: float) -> np.ndarray:
        if rng is None or amp == 0.0:
            return self.x_sub.copy()
        sigma = amp * rng.standard_normal(self.mesh.n_vertices)
        sigma[self.bnd] = 0.0
        e = self.mesh.edges
        factor = np.exp(0.5 * (sigma[e[:, 0]] + sigma[e[:, 1]]))[self.free]
        return self.x_sub * factor

    def min_fast_scale(self, prof, tol, iters: int = 30):
        """Smallest ``c >= 1`` with ``c * prof`` passing the fast (edge + k_train) checks."""
        self._fast = True
        try:
            c_hi, step = 1.0, 1e-4
            while not self.ok(c_hi * prof, tol):
                c_hi, step = c_hi + step, 2 * step
                if c_hi > 4.0:
                    raise RuntimeError("no feasible scale for the refined start")
            if c_hi > 1.0:
                lo = 1.0
                for _ in range(iters):
                    mid = 0.5 * (lo + c_hi)
                    lo, c_hi = (lo, mid) if self.ok(mid * prof, tol) else (mid, c_hi)
        finally:
            self._fast = False
        return c_hi

    def feasible_start(self, tol, rng=None, jitter: float = 0.0, **kw):
        prof = self.jittered(rng, jitter)
        c = self.min_fast_scale(prof, tol)
        return c * prof, c

    def cert_check(self, x, tol) -> bool:
        """Strict feasibility with at most one certification-graph evaluation (cached)."""
        if self.tri_slack(x) < EPS_TRI - 1e-9 or self.boundary_angles(x).min() < np.pi:
            return False
        ell = self.lengths(x)
        if self._viol(self.pd0, ell) > tol or self._viol(self.pd, ell) > tol:
            return False
        return self.k16_violation(x) <= tol

    def k16_violation(self, x) -> float:  # cached: certify() reuses the last check
        key = hash(np.asarray(x).tobytes())
        cache = self.__dict__.setdefault("_vcache", {})
        if key not in cache:
            self.cert_evals = getattr(self, "cert_evals", 0) + 1
            cache[key] = self._viol(self.cert, self.lengths(x))
        return cache[key]

    def k_confirm(self, x, tol, deadline, bisect_steps: int = 4):
        """Smallest scale ``c >= 1`` (bracket shrunk ``2^bisect_steps`` times) with ``c x``
        strictly feasible on the certification graph. Returns ``(c x, c)`` or
        ``(None, c)`` when the deadline passes or no ``c <= 2`` works."""
        if self.cert_check(x, tol):
            return x, 1.0
        viol = self.k16_violation(x)
        h = TWO_PI / len(self.bnd)
        lo, hi = 1.0, 1.0 + max(2e-4, 1.5 * viol / h)
        while not self.cert_check(hi * x, tol):
            if time.time() > deadline or hi > 2.0:
                return None, hi
            lo, hi = hi, 1.0 + 2.0 * (hi - 1.0)
        for _ in range(bisect_steps):
            if time.time() > deadline:
                break
            mid = 0.5 * (lo + hi)
            lo, hi = (lo, mid) if self.cert_check(mid * x, tol) else (mid, hi)
        return hi * x, hi

    def certification_session(self, candidates, tol, k_cert: int, timeout: float):
        """Build the k_cert graph (under the worker semaphore), confirm the candidates in
        order by minimal rescaling, certify the first that passes, then free the graph."""
        t_wait = time.time()
        if _CERT_SEM is not None:
            _CERT_SEM.acquire()
        try:
            waited = time.time() - t_wait
            t0 = time.time()
            fast_cert, fast_k = self.cert, self.certify_k
            self.cert, self.certify_k = LeanPathDistance(self.mesh, k_cert), k_cert
            build_s = time.time() - t0
            deadline = time.time() + timeout
            log = []
            self._vcache, self.cert_evals = {}, 0
            best = None  # (area, xc, name, c)
            # smallest unscaled area first; scaling only raises the area, so a candidate
            # whose unscaled area is already above the best certified area is skipped
            for name, x in sorted(candidates, key=lambda nx: self.area(nx[1])):
                if best is not None and self.area(x) >= best[0]:
                    log.append({"candidate": name, "skipped": "unscaled area above best"})
                    continue
                xc, c = self.k_confirm(x, tol, deadline)
                log.append({"candidate": name, "unscaled_area_over_2pi":
                            self.area(x) / TWO_PI, "scale": c, "evals": self.cert_evals,
                            "confirmed": xc is not None})
                if xc is not None and (best is None or self.area(xc) < best[0]):
                    best = (self.area(xc), xc, name, c)
            rss = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 2**20
            sess = {"waited_s": round(waited, 1), "build_s": round(build_s, 1),
                    "seconds": round(time.time() - t0, 1), "log": log,
                    "cert_evals": self.cert_evals, "segments": self.cert.n_segments,
                    "max_rss_mb": round(rss)}
            if best is None:
                return None, None, None, None, sess
            _, xc, name, c = best
            out = self.certify(xc, tol)
            out[f"k{k_cert}_violation"] = out.pop("k16_violation")
            return xc, name, c, out, sess
        finally:
            self.cert, self.certify_k = fast_cert, fast_k
            self._vcache = {}
            import gc
            gc.collect()
            if _CERT_SEM is not None:
                _CERT_SEM.release()


def make_problem(genus: int, cfg: dict):
    # The triangle log barrier is an optimizer device (certification tests the slacks
    # directly). Its weight was tuned on the coarse meshes; the 1-to-4 refinement has 4x the
    # slacks, each halved, and at the stock weight the barrier gradient is about twice the
    # area gradient (stage w = 1e3 then *raises* the area). Scale it down by 16.
    import discover_extremal_metrics as dem
    dem.BARRIER = cfg.get("barrier_weight", 1e-2 / 16)
    coarse_run = best_coarse(genus)
    coarse_mesh = build_mesh(genus, n_b=24)
    ell = np.array(coarse_run["final_edge_lengths"])
    fine, ell_f = subdivide_metric(coarse_mesh, ell)
    prob = SubdivisionProblem(fine, cfg["steiner_k"], cfg["steiner_k"], cfg["angle_margin"])
    assert np.allclose(ell_f[fine.bnd_edge_mask], TWO_PI / len(fine.boundary))
    prob.x_sub = ell_f[prob.free]
    coarse_area = heron(ell, coarse_mesh.face_edges)
    raw = {"coarse_restart": coarse_run["restart"],
           "coarse_area_over_2pi": coarse_area / TWO_PI,
           "refined_area_over_2pi": prob.area(prob.x_sub) / TWO_PI,
           "refined_mesh": fine.info}
    return prob, raw


def raw_diagnostics(prob, pd_cert=None) -> dict:
    """Constraint status of the unscaled refinement."""
    x = prob.x_sub
    ell = prob.lengths(x)
    out = {"min_triangle_slack": float((prob.T_full @ ell).min()),
           "min_boundary_angle_minus_pi": float(prob.boundary_angles(x).min() - np.pi),
           "violation_edge_graph": prob._viol(prob.pd0, ell),
           f"violation_k{prob.steiner_k}": prob._viol(prob.pd, ell)}
    if pd_cert is not None:
        out[f"violation_k{pd_cert.k}"] = prob._viol(pd_cert, ell)
    return out


def genus_job(genus: int, restart: int, cfg: dict) -> dict:
    t_all = time.time()
    prob, raw = make_problem(genus, cfg)
    tol = cfg["strict_tol"]
    seed = 64000 + 1000 * genus + restart
    rng = None if restart == 0 else np.random.default_rng(seed)
    n_jit = max(1, cfg["trajectories"] - 1)
    amp = 0.0 if restart == 0 else float(np.linspace(0.005, 0.04, n_jit)[(restart - 1) % n_jit])
    tag = f"A g={genus} r={restart}"
    if restart == 0:
        raw["unscaled"] = raw_diagnostics(prob)
    x0, c0 = prob.feasible_start(tol, rng, jitter=amp)
    start = {"jitter": amp, "fast_scale_c": c0, "area_over_2pi": prob.area(x0) / TWO_PI,
             "seconds": round(time.time() - t_all, 1)}
    print(f"  [{tag} start ] refined {raw['refined_area_over_2pi']:.5f} -> fast-feasible "
          f"{start['area_over_2pi']:.5f} (c={c0:.6f}, {start['seconds']} s)", flush=True)

    deadline = time.time() + cfg["stage_budget"]
    x, stages, sec_per_it = x0, [], 0.5
    prob.kick_steps = cfg["kick_steps"]
    for i, w in enumerate(PART_A_STAGES):
        remaining = deadline - time.time()
        if remaining <= 0:
            stages.append({"penalty_weight": w, "skipped": "stage budget exhausted"})
            continue
        slice_s = remaining / (len(PART_A_STAGES) - i)
        it = int(max(50, min(cfg["maxiter"], slice_s / sec_per_it)))
        prob.rounds = 1
        x, info = prob.run_stage(x, w, it, max_cycles=cfg["max_cycles"])
        info["maxiter_used"] = it
        sec_per_it = max(0.02, info["seconds"] / max(1, info["nit"]))
        stages.append(info)
        print(f"  [{tag} w={w:.0e}] A/2pi={info['area'] / TWO_PI:.5f} nit={info['nit']} "
              f"({info['seconds']} s)", flush=True)

    t0 = time.time()
    prob._fast = True  # bounded restore on the edge + k_train graphs only
    try:
        x_fin, how = WarmRestore.bounded_restore(prob, x, x0, tol, cfg["restore_timeout"])
    finally:
        prob._fast = False
    restore = {**how, "seconds": round(time.time() - t0, 1),
               "area_over_2pi": prob.area(x_fin) / TWO_PI}
    xc, name, c, final, sess = prob.certification_session(
        [("optimized", x_fin), ("start", x0)], tol, cfg["certify_k"], cfg["cert_timeout"])
    if xc is None:
        final = {"strictly_feasible": False, "certified": False, "area_over_2pi": None}
    final.update({"certified_candidate": name, "cert_scale": c,
                  "certify_k": cfg["certify_k"], "session": sess})
    a = final["area_over_2pi"]
    print(f"  [{tag} final ] restore {restore['area_over_2pi']:.5f} ({how['mode']}"
          f"{' TIMEOUT' if how['restore_timed_out'] else ''}) -> k{cfg['certify_k']} "
          f"{name} c={c} A/2pi={a if a is None else round(a, 5)} strict="
          f"{final['strictly_feasible']} ({round(time.time() - t_all)} s)", flush=True)
    return {"part": "A", "genus": genus, "restart": restart, "seed": seed, "warm": raw,
            "mesh": prob.mesh.info, "feasible_start": start, "stages": stages,
            "restore": restore, "final": final,
            "final_edge_lengths": None if xc is None else prob.lengths(xc).tolist(),
            "max_rss_mb": resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 2**20,
            "seconds": round(time.time() - t_all, 1)}


def summarize_genus(runs: list[dict]) -> dict:
    out = {}
    for g in sorted({r["genus"] for r in runs}):
        mine = [r for r in runs if r["genus"] == g]
        ok = [r for r in mine if r["final"]["strictly_feasible"]]
        a = sorted(r["final"]["area_over_2pi"] for r in ok)
        r0 = next((r for r in mine if r["restart"] == 0), None)
        out[str(g)] = {
            "trajectories": len(mine), "strictly_feasible": len(ok),
            "best_area_over_2pi": a[0] if a else None,
            "median_area_over_2pi": float(np.median(a)) if a else None,
            "areas_over_2pi": a,
            "coarse_area_over_2pi": mine[0]["warm"]["coarse_area_over_2pi"],
            "refined_area_over_2pi": mine[0]["warm"]["refined_area_over_2pi"],
            "exact_start_feasible_area_over_2pi":
                r0["feasible_start"]["area_over_2pi"] if r0 else None,
            "unscaled_refinement": r0["warm"].get("unscaled") if r0 else None,
            "certified_from_start_fallback":
                sum(r["final"].get("certified_candidate") == "start" for r in mine),
            "best_cert_scale": next((r["final"]["cert_scale"] for r in ok
                                     if r["final"]["area_over_2pi"] == a[0]), None),
            "best_improves_coarse": bool(a and a[0] < mine[0]["warm"]["coarse_area_over_2pi"]),
            "all_above_2pi": bool(a and a[0] > 1.0),
        }
    return out


# ---------------------------------------------------------------------------
# Driver
# ---------------------------------------------------------------------------


def probe(genus: int, cfg: dict) -> None:
    rss = lambda: resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 2**20  # noqa: E731
    t0 = time.time()
    prob, raw = make_problem(genus, cfg)
    print("built", json.dumps(raw), f"{time.time() - t0:.1f} s, rss {rss():.0f} MB", flush=True)
    ell = prob.lengths(prob.x_sub)
    t0 = time.time()
    for _ in range(5):
        prob.objective_grad(prob.x_sub, 1e4)
    print(f"objective+grad (k={cfg['steiner_k']}) {(time.time() - t0) / 5:.3f} s/eval",
          flush=True)
    if genus == 0:  # lean builder == stock builder (k = 12)
        d_stock, d_lean = PathDistance(prob.mesh, 12)(ell), LeanPathDistance(prob.mesh, 12)(ell)
        print(f"lean vs stock k=12: max |diff| = {np.abs(d_stock - d_lean).max():.2e}",
              flush=True)
    t0 = time.time()
    lean = LeanPathDistance(prob.mesh, cfg["certify_k"])
    print(f"lean k={cfg['certify_k']} build {time.time() - t0:.1f} s, {lean.n_segments} "
          f"segments, rss {rss():.0f} MB", flush=True)
    t0 = time.time()
    print("raw", json.dumps(raw_diagnostics(prob, lean)), flush=True)
    print(f"k={cfg['certify_k']} eval {time.time() - t0:.1f} s, rss {rss():.0f} MB", flush=True)


def main():
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--genera", type=int, nargs="+", default=[0, 1, 2])
    ap.add_argument("--trajectories", type=int, default=6)
    ap.add_argument("--maxiter", type=int, default=4000)
    ap.add_argument("--max-cycles", type=int, default=20)
    ap.add_argument("--kick-steps", type=int, default=30)
    ap.add_argument("--stage-budget", type=float, default=420.0)
    ap.add_argument("--restore-timeout", type=float, default=300.0)
    ap.add_argument("--cert-timeout", type=float, default=420.0)
    ap.add_argument("--cert-slots", type=int, default=1)
    ap.add_argument("--angle-margin", type=float, default=1e-3)
    ap.add_argument("--barrier-weight", type=float, default=1e-2 / 16)
    ap.add_argument("--strict-tol", type=float, default=1e-10)
    ap.add_argument("--steiner-k", type=int, default=16)
    ap.add_argument("--certify-k", type=int, default=64)
    ap.add_argument("--ns", type=int, nargs="+", default=[3, 5, 7, 9, 11, 13])
    ap.add_argument("--merge-b-from",
                    default="benchmarks/midpoint_subdivision_sprint_v1_partial.json")
    ap.add_argument("--linf-restarts", type=int, default=4)
    ap.add_argument("--boundary-target", type=int, default=128)
    ap.add_argument("--rings", type=int, default=8)
    ap.add_argument("--linf-maxiter", type=int, default=40000)
    ap.add_argument("--linf-timeout", type=float, default=600.0)
    ap.add_argument("--workers", type=int, default=7)
    ap.add_argument("--skip-a", action="store_true")
    ap.add_argument("--skip-b", action="store_true")
    ap.add_argument("--probe", type=int, default=None, metavar="GENUS")
    ap.add_argument("--out", default="benchmarks/midpoint_subdivision_sprint.json")
    args = ap.parse_args()
    cfg = vars(args)
    if args.probe is not None:
        probe(args.probe, cfg)
        return

    t0 = time.time()
    jobs_b = [] if args.skip_b else [("B", n, r) for n in sorted(args.ns, reverse=True)
                                     for r in range(args.linf_restarts)]
    jobs_a = [] if args.skip_a else [("A", g, r) for r in range(args.trajectories)
                                     for g in sorted(args.genera, reverse=True)]
    # interleave so that certification sessions (Part A only) are spread over the run
    jobs, ia, ib = [], 0, 0
    while ia < len(jobs_a) or ib < len(jobs_b):
        for _ in range(2):
            if ia < len(jobs_a):
                jobs.append(jobs_a[ia])
                ia += 1
        if ib < len(jobs_b):
            jobs.append(jobs_b[ib])
            ib += 1
    print(f"{len(jobs)} jobs on {args.workers} workers", flush=True)
    runs_a, runs_b, failures = [], [], []
    merged_b = []  # finished Part B runs of an earlier (stopped) run with the same B config
    if args.merge_b_from and Path(args.merge_b_from).exists() and not args.skip_b:
        old = json.loads(Path(args.merge_b_from).read_text())
        oc = old["config"]
        if (oc["rings"], oc["boundary_target"], oc["linf_timeout"]) == (
                args.rings, args.boundary_target, args.linf_timeout):
            merged_b = [r | {"merged_from": args.merge_b_from} for r in old["runs_b"]
                        if r["n"] not in args.ns]
            runs_b += merged_b
            print(f"merged {len(merged_b)} Part B runs from {args.merge_b_from}", flush=True)

    def dump(final: bool):
        out = {"description": __doc__.split("\n\n")[0], "partial": not final,
               "config": cfg | {"part_a_stages": list(PART_A_STAGES)},
               "reference": {"two_pi": TWO_PI, "hemisphere_muH": 8.0,
                             "source_nb24_k48": str(SOURCE),
                             "previous_best_k48_nb24": {"0": 1.0094, "1": 1.0431, "2": 1.0942},
                             "previous_best_nb48_k64": {"0": 1.0848, "1": 1.1766, "2": 1.2333},
                             "previous_linf_nb192_r4": {"3": 6.001, "5": 6.868, "7": 7.251,
                                                        "9": 7.468, "11": 7.618, "13": 7.707,
                                                        "15": 7.786}},
               "part_a_subdivision": summarize_genus(runs_a) if runs_a else None,
               "part_b_linf": summarize_a(runs_b) if runs_b else None,
               "failures": failures,
               "runs_a": sorted(runs_a, key=lambda r: (r["genus"], r["restart"])),
               "runs_b": sorted(runs_b, key=lambda r: (r["n"], r["restart"])),
               "total_seconds": round(time.time() - t0, 1)}
        Path(args.out).write_text(json.dumps(out, indent=1 if final else None) + "\n")
        return out

    import multiprocessing as mp
    sem = mp.get_context("spawn").Semaphore(args.cert_slots)
    with ProcessPoolExecutor(max_workers=args.workers, mp_context=mp.get_context("spawn"),
                             initializer=_init_worker, initargs=(sem,)) as ex:
        futs = {}
        for kind, a, r in jobs:
            fn = genus_job if kind == "A" else linf_job
            futs[ex.submit(fn, a, r, cfg)] = (kind, a, r)
        for fut in as_completed(futs):
            kind, a, r = futs[fut]
            try:
                res = fut.result()
            except Exception as e:  # one failed job must not lose the run
                failures.append({"experiment": kind, "arg": a, "restart": r, "error": repr(e)})
                print(f"  [{kind} {a} r={r}] FAILED: {e!r}", flush=True)
                continue
            (runs_a if kind == "A" else runs_b).append(res)
            dump(final=False)
    out = dump(final=True)
    if out["part_a_subdivision"]:
        for g, v in out["part_a_subdivision"].items():
            print(f"A genus {g}: {v['strictly_feasible']}/{v['trajectories']} best "
                  f"{v['best_area_over_2pi']} median {v['median_area_over_2pi']} "
                  f"(coarse {v['coarse_area_over_2pi']:.5f})")
    if out["part_b_linf"]:
        for n, v in out["part_b_linf"]["by_n"].items():
            print(f"B n={n}: ceiling {v['ceiling']:.4f} (median {v['median']:.4f}, M={v['M']})")
        print("B fits:", json.dumps(out["part_b_linf"]["fits"]))
    print(f"\nSaved {args.out} ({out['total_seconds']} s)")


if __name__ == "__main__":
    main()
