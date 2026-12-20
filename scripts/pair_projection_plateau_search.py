#!/usr/bin/env python3
"""Hypercompute Phase 3: probing the 2 pi^2 / 3 pair-projection plateau.

All areas are in Mathlib's unnormalized ``mu_H^2`` (the round hemisphere has ``mu_H^2 = 8``; on
the sup-norm plane ``mu_H^2`` is Lebesgue area). ``2 pi^2/3 ~ 6.5797`` is the supremum of the
uniformly weighted *unsigned* pair calibrations formalized in ``NAnchorBound.lean``.

Prong A -- oriented (signed) constant calibrations
--------------------------------------------------
Coordinates ``f_1, ..., f_m`` are distance functions to sets of boundary points (1-Lipschitz on
any filling), so ``F = (f_k) : M -> l^inf_m`` is 1-Lipschitz. A constant 2-form
``omega = sum_{u<v} W_uv dx_u ^ dx_v`` whose comass for the Busemann-Hausdorff density is <= 1,

    |sum_{u<v} W_uv p_uv(P)| * lambda(B_P) / 4 <= 1   for every 2-plane P   (p = Pluecker),

gives, for every *oriented rectifiable* filling ``M``,

    mu_H^2(M) >= Mass(F_# [M]) >= |F_#[M](omega)| = |sum_{u<v} W_uv S_uv|,

with ``S_uv`` the signed area enclosed by the boundary curve projected to coordinates ``(u, v)``
(Stokes). The repository's LP (``extended_campaign.lp_job``) instead imposes ``W >= 0`` and uses
``|p_uv|`` (an unoriented covering argument). The signed LP is the oriented relaxation: every
unsigned certificate is a signed one, so ``signed >= unsigned``. A *valid* use of signed weights
needs orientation (currents); with ``|p_uv|`` in the constraint, negative weights would be unsound.
The semi-infinite LP is solved by cutting planes with a Nelder-Mead separation oracle over the
Grassmannian: the reported ``bound = objective / max_ratio`` is numerical evidence, not a proof.
Rotation invariance makes circulant weights optimal, so the LP has one variable per pair orbit.

Families: ``windows = (1,)`` are the n anchors; ``(2,)`` are minima over two consecutive anchors
(order statistics over arcs); ``(1, 2)`` combine both.

A ceiling. Any bound obtained through ``q : M -> l^inf_n`` is at most the filling area of the
anchor curve in ``l^inf_n``, which ``marathon_24h`` bounds above by explicit polyhedral fillings
(``6.808, 7.157, 7.352, 7.477`` for ``n = 5, 7, 9, 11``). Composing with further 1-Lipschitz maps
cannot raise it. So no method of this type reaches ``7.5`` for ``n <= 11``.

Prong B -- the antipodal quotient on certified meshes
----------------------------------------------------
For the best certified genus 0-2 piecewise-flat fillings of ``benchmarks/extremal_discovery.json``
(edge lengths; mesh rebuilt by ``explore_genus2.build_mesh``), with Steiner-graph distances:
the quotient metric ``D = min(d, inf_theta d(., b_theta) + d(b_{theta+pi}, .))`` of
``AntipodalQuotientRP2.lean``, a check of its local isometry at scale ``pi/2``, the seam systole
``min_theta d(b_theta, b_{theta+pi})``, inradius, Euler characteristic of ``M/~`` and of its
orientation double cover (genus ``2g``: the BCIK hyperelliptic surface for ``g = 1``), Pu ratios,
and the Busemann area of the image of each mesh under the anchor map. Order-statistic and
window-min maps into the sup-norm plane are tested against the isoperimetric cap ``pi^2/2``.

Prong C -- integer relations
----------------------------
Every bound and LP value is searched for an integer relation with ``pi^2, pi, 1, zeta(3)`` (PSLQ via
``mpmath`` when installed, otherwise an exact-integer LLL relation finder). Relations whose
coefficients exceed the spurious-relation scale of the data's precision are flagged as such.

Outputs: ``benchmarks/hypercompute_breakthrough.json`` and ``.md``.
"""

from __future__ import annotations

import argparse
import itertools
import json
import math
import os
import sys
import time
from concurrent.futures import ProcessPoolExecutor, as_completed
from fractions import Fraction
from pathlib import Path

import numpy as np
from scipy.optimize import linprog, minimize
from scipy.sparse.csgraph import shortest_path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(HERE))

from discover_extremal_bound import ball_area  # noqa: E402
from explore_genus2 import PathDistance, build_mesh  # noqa: E402

PI = math.pi
TWO_PI = 2.0 * PI
TWO_PI_SQ_3 = 2.0 * PI ** 2 / 3.0
PI_SQ_2 = PI ** 2 / 2.0
ZETA3 = 1.2020569031595942853997381615114


def unsigned_closed_form(n: int) -> float:
    """``(2 pi^2/3)(1 - 1/n^2)``: the unsigned uniform pair calibration (``NAnchorBound``)."""
    return TWO_PI_SQ_3 * (1.0 - 1.0 / n ** 2)


# ---------------------------------------------------------------------------------------------
# Boundary coordinates
# ---------------------------------------------------------------------------------------------


def circ(t, a):
    d = np.abs(t - a) % TWO_PI
    return np.minimum(d, TWO_PI - d)


def family_coords(n: int, windows: tuple[int, ...]) -> list[tuple[int, int]]:
    """Coordinates ``(r, k)``: ``f_{r,k}(t) = min_{0 <= i < r} circ(t, a_{k+i})``."""
    return [(r, k) for r in windows for k in range(n)]


def boundary_curve(n: int, coords, refine: int = 8) -> np.ndarray:
    """Coordinate values on a grid containing every breakpoint (all multiples of ``pi/n``)."""
    N = 2 * n * refine
    t = np.arange(N) * (TWO_PI / N)
    anchors = TWO_PI * np.arange(n) / n
    cols = []
    for r, k in coords:
        idx = [(k + i) % n for i in range(r)]
        cols.append(np.min(circ(t[:, None], anchors[idx][None, :]), axis=1))
    return np.stack(cols, axis=1)


def signed_areas(C: np.ndarray) -> np.ndarray:
    """``S[u, v]``: signed area enclosed by the closed polygon ``(C[:, u], C[:, v])``."""
    Cn = np.roll(C, -1, axis=0)
    return 0.5 * (C.T @ Cn - Cn.T @ C)


def pair_orbits(n: int, coords):
    """Orbits of coordinate pairs under the rotation ``t -> t + 2 pi / n``.

    Returns ``pairs`` (canonical ``u < v``) and the sign matrix ``G`` (orbits x pairs) with
    ``W_full = G.T @ c`` for orbit weights ``c``. Orbits forced to vanish are dropped."""
    m = len(coords)
    index = {c: i for i, c in enumerate(coords)}

    def rot(u):
        r, k = coords[u]
        return index[(r, (k + 1) % n)]

    pairs = list(itertools.combinations(range(m), 2))
    pidx = {p: i for i, p in enumerate(pairs)}
    orbit_of = np.full(len(pairs), -1)
    sign_of = np.zeros(len(pairs))
    rows = []
    for p0 in range(len(pairs)):
        if orbit_of[p0] >= 0:
            continue
        oid = len(rows)
        u, v = pairs[p0]
        members, conflict = [], False
        for _ in range(n):
            q = pidx[(min(u, v), max(u, v))]
            s = 1.0 if u < v else -1.0
            if orbit_of[q] == oid:
                conflict |= sign_of[q] != s
            elif orbit_of[q] < 0:
                orbit_of[q], sign_of[q] = oid, s
                members.append(q)
            u, v = rot(u), rot(v)
        row = np.zeros(len(pairs))
        if not conflict:
            row[members] = sign_of[members]
        rows.append(row)
    G = np.array([r for r in rows if np.any(r)])
    return np.array(pairs), G


# ---------------------------------------------------------------------------------------------
# Grassmannian sampling and the comass ratio
# ---------------------------------------------------------------------------------------------


def random_frames(K: int, m: int, rng: np.random.Generator):
    Q, _ = np.linalg.qr(rng.standard_normal((K, m, 2)))
    return Q[:, :, 0], Q[:, :, 1]


def ball_area_approx(a: np.ndarray, b: np.ndarray, n_theta: int = 384) -> np.ndarray:
    """Batch ``lambda(B_P) = int_0^pi h(theta)^-2 dtheta`` (midpoint rule; for screening only)."""
    th = (np.arange(n_theta) + 0.5) * (PI / n_theta)
    h = np.abs(a[:, :, None] * np.cos(th) + b[:, :, None] * np.sin(th)).max(axis=1)
    return (PI / n_theta) * np.sum(1.0 / h ** 2, axis=1)


def frame(v: np.ndarray, m: int):
    q, _ = np.linalg.qr(v.reshape(2, m).T)
    return q[:, 0], q[:, 1]


class Comass:
    """Ratio ``(weighted Pluecker functional) * lambda(B_P) / 4`` for a weight vector."""

    def __init__(self, pairs: np.ndarray, m: int, signed: bool):
        self.I, self.J, self.m, self.signed = pairs[:, 0], pairs[:, 1], m, signed

    def pl(self, a, b):
        return a[..., self.I] * b[..., self.J] - a[..., self.J] * b[..., self.I]

    def rows(self, a, b, lam, G):
        """Constraint rows (per orbit) for frames ``a, b`` with ball areas ``lam``."""
        p = self.pl(a, b)
        p = p if self.signed else np.abs(p)
        return (p @ G.T) * (np.asarray(lam)[..., None] / 4.0)

    def ratio_exact(self, v, wfull):
        a, b = frame(v, self.m)
        p = self.pl(a, b)
        val = float(p @ wfull) if self.signed else float(np.abs(p) @ wfull)
        return abs(val) * ball_area(a, b) / 4.0

    def ratio_batch(self, a, b, wfull):
        p = self.pl(a, b)
        val = p @ wfull if self.signed else np.abs(p) @ wfull
        return np.abs(val) * ball_area_approx(a, b) / 4.0


def max_ratio_search(cm: Comass, wfull, rng, pool: int, starts: int, warm, deadline,
                     nm_iter: int):
    """Screen ``pool`` random planes, refine the best ``starts`` (and warm starts) exactly."""
    m = cm.m
    best = []
    batch = 512
    for lo in range(0, pool, batch):
        a, b = random_frames(min(batch, pool - lo), m, rng)
        r = cm.ratio_batch(a, b, wfull)
        top = np.argsort(-r)[:starts]
        best += [(r[i], np.r_[a[i], b[i]]) for i in top]
    best.sort(key=lambda x: -x[0])
    cands = [v for _, v in best[:starts]] + list(warm)
    found = []
    for v0 in cands:
        if time.time() > deadline:
            break
        res = minimize(lambda v: -cm.ratio_exact(v, wfull), v0, method="Nelder-Mead",
                       options={"maxiter": nm_iter * 2 * m, "xatol": 1e-10, "fatol": 1e-13,
                                "adaptive": True})
        found.append((-res.fun, res.x))
    found.sort(key=lambda x: -x[0])
    return found


def calibration_job(spec: dict, cfg: dict) -> dict:
    """Cutting-plane solution of the (signed or unsigned) constant-calibration LP."""
    t0 = time.time()
    n, windows, signed = spec["n"], tuple(spec["windows"]), spec["signed"]
    deadline = t0 + cfg["cap"]
    rng = np.random.default_rng(cfg["seed"] + 101 * n + 7 * sum(windows) + int(signed))
    coords = family_coords(n, windows)
    m = len(coords)
    S = signed_areas(boundary_curve(n, coords))
    pairs, G = pair_orbits(n, coords)
    Svec = S[pairs[:, 0], pairs[:, 1]]
    if signed:
        Gm, obj = G, G @ Svec
    else:
        Gm = np.abs(G)
        obj = Gm @ np.abs(Svec)
    cm = Comass(pairs, m, signed)
    cuts = []
    for u, v in pairs:  # coordinate planes: |W_uv| <= 1
        a, b = np.zeros(m), np.zeros(m)
        a[u], b[v] = 1.0, 1.0
        cuts.append(cm.rows(a, b, 4.0, Gm))
    a, b = random_frames(8 * m, m, rng)
    lam = np.array([ball_area(a[i], b[i]) for i in range(len(a))])
    cuts += list(cm.rows(a, b, lam, Gm))
    warm, history = [], []
    best = {"bound": 0.0}
    converged = timed_out = False
    c = None
    for rnd in range(cfg["rounds"]):
        A = np.array(cuts)
        if signed:
            res = linprog(-obj, A_ub=np.vstack([A, -A]), b_ub=np.ones(2 * len(A)),
                          bounds=[(None, None)] * len(obj), method="highs")
        else:
            res = linprog(-obj, A_ub=A, b_ub=np.ones(len(A)), bounds=[(0, None)] * len(obj),
                          method="highs")
        if res.status != 0:
            history.append({"round": rnd, "lp_status": int(res.status)})
            break
        c = res.x
        lp_value = float(-res.fun)
        wfull = Gm.T @ c
        found = max_ratio_search(cm, wfull, rng, cfg["pool"], cfg["starts"], warm[-6:],
                                 deadline, cfg["nm_iter"])
        if not found:
            timed_out = True
            break
        max_r = found[0][0]
        history.append({"round": rnd, "lp_value": lp_value, "max_ratio": max_r})
        if time.time() < deadline:
            bound = lp_value / max(1.0, max_r)
            if bound > best["bound"]:
                best = {"bound": bound, "round": rnd, "lp_value": lp_value, "max_ratio": max_r,
                        "weights": c.tolist()}
        if max_r <= 1 + cfg["tol"]:
            converged = True
            break
        if time.time() > deadline:
            timed_out = True
            break
        added = 0
        for r, v in found:
            if r <= 1 + cfg["tol"] or added >= 6:
                break
            aa, bb = frame(v, m)
            cuts.append(cm.rows(aa, bb, ball_area(aa, bb), Gm))
            warm.append(v)
            added += 1
    # final, heavier verification of the best weights
    final = {}
    if best.get("weights") is not None:
        wfull = Gm.T @ np.array(best["weights"])
        found = max_ratio_search(cm, wfull, rng, 4 * cfg["pool"], 2 * cfg["starts"], warm[-12:],
                                 time.time() + cfg["verify_cap"], cfg["nm_iter"])
        vmax = max([best["max_ratio"]] + [r for r, _ in found])
        final = {"verify_max_ratio": vmax, "verified_bound": best["lp_value"] / max(1.0, vmax)}
    return {
        "kind": "calibration", "n": n, "windows": list(windows), "signed": signed, "m": m,
        "orbits": int(len(obj)), "objective_coeffs": obj.tolist(),
        "unsigned_closed_form": unsigned_closed_form(n), "best": best, **final,
        "converged": converged, "timed_out": timed_out, "rounds": len(history),
        "cuts": len(cuts), "history": history[-40:], "seconds": round(time.time() - t0, 1),
    }


# ---------------------------------------------------------------------------------------------
# Prong A, strong stage: structured candidate planes and a precomputed plane pool
# ---------------------------------------------------------------------------------------------


def orthonormal_pairs(U: np.ndarray, V: np.ndarray):
    """Batch Gram-Schmidt of the pairs ``(U[k], V[k])``; drops (near-)degenerate pairs."""
    nu = np.linalg.norm(U, axis=1)
    a = U / np.maximum(nu, 1e-300)[:, None]
    w = V - np.sum(V * a, axis=1)[:, None] * a
    nw = np.linalg.norm(w, axis=1)
    ok = (nu > 1e-9) & (nw > 1e-6 * np.maximum(np.linalg.norm(V, axis=1), 1e-300))
    return a[ok], (w[ok] / nw[ok][:, None])


def structured_frames(m: int, rng: np.random.Generator, comb_cap: int):
    """Fourier / two-frequency planes and planes spanned by two vectors in ``{-1, 0, 1}^m``."""
    i = np.arange(m)
    U, V = [], []
    for s in range(1, m // 2 + 1):
        for t in range(s, m // 2 + 1):
            for beta in np.linspace(0, PI, 24, endpoint=False):
                for g in (np.cos, np.sin):
                    U.append(np.cos(TWO_PI * s * i / m))
                    V.append(g(TWO_PI * t * i / m + beta))
    vecs = np.array([v for v in itertools.product((-1.0, 0.0, 1.0), repeat=m)
                     if any(v) and next(x for x in v if x) > 0])
    k = len(vecs)
    if k * (k - 1) // 2 <= comb_cap:
        I, J = np.triu_indices(k, 1)
    else:
        I = rng.integers(0, k, comb_cap)
        J = rng.integers(0, k, comb_cap)
    U = np.vstack([np.array(U), vecs[I]])
    V = np.vstack([np.array(V), vecs[J]])
    return orthonormal_pairs(U, V)


class PlanePool:
    """Precomputed Pluecker vectors and approximate ball areas of many planes."""

    def __init__(self, cm: "Comass", frames, batch: int = 1024):
        a_all, b_all = frames
        P, L = [], []
        for lo in range(0, len(a_all), batch):
            a, b = a_all[lo:lo + batch], b_all[lo:lo + batch]
            p = cm.pl(a, b)
            P.append((p if cm.signed else np.abs(p)).astype(np.float32))
            L.append(ball_area_approx(a, b).astype(np.float32))
        self.P, self.L = np.vstack(P), np.concatenate(L)
        self.a, self.b = a_all, b_all

    def top(self, wfull: np.ndarray, k: int):
        r = np.abs(self.P @ wfull.astype(np.float32)) * self.L / 4.0
        idx = np.argpartition(-r, min(k, len(r) - 1))[:k]
        idx = idx[np.argsort(-r[idx])]
        return [(float(r[j]), np.r_[self.a[j], self.b[j]]) for j in idx]


def refine_planes(cm: "Comass", wfull, cands, deadline, nm_iter: int):
    out = []
    for _, v0 in cands:
        if time.time() > deadline:
            break
        res = minimize(lambda v: -cm.ratio_exact(v, wfull), v0, method="Nelder-Mead",
                       options={"maxiter": nm_iter * 2 * cm.m, "xatol": 1e-11, "fatol": 1e-14,
                                "adaptive": True})
        out.append((-res.fun, res.x))
    out.sort(key=lambda x: -x[0])
    return out


def strong_job(spec: dict, cfg: dict) -> dict:
    """Cutting planes with the structured + pooled oracle, then a heavy fresh verification."""
    t0 = time.time()
    n, windows, signed = spec["n"], tuple(spec["windows"]), spec["signed"]
    deadline = t0 + cfg["strong_cap"]
    rng = np.random.default_rng(cfg["seed"] + 7919 * n + int(signed))
    coords = family_coords(n, windows)
    m = len(coords)
    S = signed_areas(boundary_curve(n, coords))
    pairs, G = pair_orbits(n, coords)
    Svec = S[pairs[:, 0], pairs[:, 1]]
    Gm = G if signed else np.abs(G)
    obj = G @ Svec if signed else Gm @ np.abs(Svec)
    cm = Comass(pairs, m, signed)
    sa, sb = structured_frames(m, rng, cfg["comb_cap"])
    ra, rb = random_frames(cfg["pool_fixed"], m, rng)
    pool = PlanePool(cm, (np.vstack([sa, ra]), np.vstack([sb, rb])))
    cuts = []
    for u, v in pairs:
        a, b = np.zeros(m), np.zeros(m)
        a[u], b[v] = 1.0, 1.0
        cuts.append(cm.rows(a, b, 4.0, Gm))
    history, best = [], {}
    converged = False
    for rnd in range(cfg["rounds"]):
        A = np.array(cuts)
        if signed:
            res = linprog(-obj, A_ub=np.vstack([A, -A]), b_ub=np.ones(2 * len(A)),
                          bounds=[(None, None)] * len(obj), method="highs")
        else:
            res = linprog(-obj, A_ub=A, b_ub=np.ones(len(A)), bounds=[(0, None)] * len(obj),
                          method="highs")
        c = res.x
        wfull = Gm.T @ c
        cands = pool.top(wfull, cfg["screen_top"])
        # exact values of the screened planes, then refinement of the best few
        exact = sorted(((cm.ratio_exact(v, wfull), v) for _, v in cands), key=lambda x: -x[0])
        found = exact[:cfg["exact_cuts"]] + refine_planes(cm, wfull, exact[:cfg["refine"]],
                                                          deadline, cfg["nm_iter"])
        found.sort(key=lambda x: -x[0])
        max_r = found[0][0]
        lp_value = float(-res.fun)
        history.append({"round": rnd, "lp_value": lp_value, "max_ratio": max_r,
                        "cuts": len(cuts)})
        best = {"lp_value": lp_value, "max_ratio": max_r, "weights": c.tolist(), "round": rnd}
        if max_r <= 1 + cfg["tol"]:
            converged = True
            break
        if time.time() > deadline:
            break
        for r, v in found:
            if r > 1 + cfg["tol"]:
                aa, bb = frame(v, m)
                cuts.append(cm.rows(aa, bb, ball_area(aa, bb), Gm))
    # heavy verification with a fresh random pool and the structured planes
    wfull = Gm.T @ np.array(best["weights"])
    vt = time.time()
    fresh = PlanePool(cm, random_frames(cfg["pool_verify"], m, rng))
    cands = sorted(pool.top(wfull, cfg["screen_top"]) + fresh.top(wfull, cfg["screen_top"]),
                   key=lambda x: -x[0])
    found = refine_planes(cm, wfull, cands[:cfg["verify_refine"]],
                          time.time() + cfg["verify_cap"], cfg["nm_iter"])
    vmax = max([best["max_ratio"]] + [r for r, _ in found])
    return {"kind": "strong", "n": n, "windows": list(windows), "signed": signed, "m": m,
            "objective_coeffs": obj.tolist(), "pool_planes": int(len(pool.L)),
            "structured_planes": int(len(sa)), "best": best, "converged": converged,
            "rounds": len(history), "cuts": len(cuts), "history": history[-30:],
            "verify_planes": int(len(fresh.L)), "verify_refined": len(found),
            "verify_seconds": round(time.time() - vt, 1), "verify_max_ratio": vmax,
            "verified_bound": best["lp_value"] / max(1.0, vmax),
            "unsigned_closed_form": unsigned_closed_form(n),
            "seconds": round(time.time() - t0, 1)}


# ---------------------------------------------------------------------------------------------
# Prong B: certified meshes, the antipodal quotient, and 1-Lipschitz maps
# ---------------------------------------------------------------------------------------------


def heron(lengths: np.ndarray, face_edges: np.ndarray) -> np.ndarray:
    la, lb, lc = (lengths[face_edges[:, s]] for s in range(3))
    s = 0.5 * (la + lb + lc)
    return np.sqrt(np.maximum(s * (s - la) * (s - lb) * (s - lc), 0.0))


def steiner_graph(mesh, lengths: np.ndarray, k: int):
    pd = PathDistance(mesh, k)
    fe = mesh.face_edges
    lengths = np.maximum(lengths, 1e-9)
    la, lb, lc = (lengths[fe[:, s]] for s in range(3))
    x = (lb * lb + lc * lc - la * la) / (2 * lc)
    y = np.sqrt(np.maximum(lb * lb - x * x, 0.0))
    f = pd.faces_of
    d1, d2 = pd.dw[:, 1], pd.dw[:, 2]
    w = np.maximum(np.hypot(d1 * lc[f] + d2 * x[f], d2 * y[f]), 1e-12)
    g = pd.graph.copy()
    g.data = w[pd.order]
    return g


def boundary_nodes(mesh, k: int) -> list[int]:
    """Boundary vertices and boundary Steiner nodes in cyclic order (equally spaced)."""
    V = mesh.n_vertices
    eid = {tuple(e): i for i, e in enumerate(mesh.edges.tolist())}
    bnd, out = mesh.boundary, []
    for i in range(len(bnd)):
        u, v = bnd[i], bnd[(i + 1) % len(bnd)]
        e = eid[(min(u, v), max(u, v))]
        steps = [V + e * k + j for j in range(k)]
        out.append(u)
        out += steps if mesh.edges[e][0] == u else steps[::-1]
    return out


def mesh_job(genus: int, cfg: dict) -> dict:
    t0 = time.time()
    data = json.loads((ROOT / "benchmarks" / "extremal_discovery.json").read_text())
    rec = data["best_strictly_feasible"][str(genus)]
    run = next(r for r in data["runs"] if r["genus"] == genus and r["restart"] == rec["restart"])
    ell = np.array(run["final_edge_lengths"])
    n_b = data["config"]["n_boundary"]
    mesh = build_mesh(genus, n_b)
    assert len(mesh.edges) == len(ell), (len(mesh.edges), len(ell))
    k = cfg["steiner_k"]
    g = steiner_graph(mesh, ell, k)
    V = mesh.n_vertices
    bn = boundary_nodes(mesh, k)
    N = len(bn)
    sources = list(range(V)) + [b for b in bn if b >= V]
    dist = shortest_path(g, method="D", directed=True, indices=sources)
    row = {s: i for i, s in enumerate(sources)}
    Dvv = dist[:V][:, :V]
    Dvb = dist[:V][:, bn]
    Dbb = dist[[row[b] for b in bn]][:, bn]
    theta = TWO_PI * np.arange(N) / N
    arc = circ(theta[:, None], theta[None, :])
    half = N // 2
    anti = (np.arange(N) + half) % N
    jump = np.full((V, V), np.inf)
    for j in range(N):
        jump = np.minimum(jump, Dvb[:, j][:, None] + Dvb[:, anti[j]][None, :])
    Dq = np.minimum(Dvv, jump)
    near = Dvv <= PI / 2
    glued = (~near) & (Dq < Dvv - 1e-9)
    area = float(heron(ell, mesh.face_edges).sum())
    F, E = len(mesh.faces), len(mesh.edges)
    chi = V - E + F
    seam = Dbb[np.arange(N), anti]
    res = {
        "kind": "mesh", "genus": genus, "restart": rec["restart"], "n_boundary": n_b,
        "steiner_k": k, "V": V, "E": E, "F": F, "boundary_samples": N,
        "boundary_edge_max_dev": float(np.max(np.abs(ell[mesh.bnd_edge_mask] - TWO_PI / n_b))),
        "area": area, "area_over_2pi": area / TWO_PI, "muH2": 4 * area / PI,
        "boundary_isometry_violation_max": float(np.max(arc - Dbb)),
        "seam_systole": float(seam.min()), "seam_systole_over_pi": float(seam.min() / PI),
        "local_isometry_max_defect": float(np.max(np.where(near, Dvv - Dq, 0.0))),
        "glued_pairs_fraction": float(glued.mean()),
        "max_gluing_shortcut": float(np.max(np.where(glued, Dvv - Dq, 0.0))),
        "inradius": float(Dvb.min(axis=1).max()),
        "quotient_diameter": float(Dq.max()), "filling_diameter": float(Dvv.max()),
        "chi_M": chi, "chi_quotient": chi, "quotient_nonorientable_genus": 2 - chi,
        "double_cover_genus": 1 - chi,
        "pu_ratio_quotient": area / ((2 / PI) * seam.min() ** 2),
    }
    # Busemann area of the anchor-map image (vertex-interpolated, coarse) for anchors at
    # boundary samples nearest to 2 pi i / n.
    images = {}
    for n in cfg["mesh_ns"]:
        idx = np.round(np.arange(n) * N / n).astype(int) % N
        Q = Dvb[:, idx]  # (V, n) anchor coordinates
        tot = 0.0
        for fa in mesh.faces:
            p0, p1, p2 = Q[fa[0]], Q[fa[1]], Q[fa[2]]
            e1, e2 = p1 - p0, p2 - p0
            gram = np.array([[e1 @ e1, e1 @ e2], [e1 @ e2, e2 @ e2]])
            det = np.linalg.det(gram)
            if det <= 1e-18:
                continue
            q, _ = np.linalg.qr(np.c_[e1, e2])
            tot += 0.5 * math.sqrt(det) * 4.0 / ball_area(q[:, 0], q[:, 1])
        images[str(n)] = {"anchor_offset_max": float(np.max(np.abs(idx * TWO_PI / N - TWO_PI
                                                                    * np.arange(n) / n))),
                          "image_muH2_coarse": tot}
    res["anchor_image_muH2"] = images
    res["seconds"] = round(time.time() - t0, 1)
    return res


def winding_area(x: np.ndarray, y: np.ndarray, res: int = 500) -> float:
    """Area of ``{p : wind(curve, p) != 0}`` for a closed polygon (raster estimate)."""
    lo, hi = min(x.min(), y.min()) - 1e-3, max(x.max(), y.max()) + 1e-3
    g = np.linspace(lo, hi, res)
    X, Y = np.meshgrid(g, g)
    px, py = X.ravel(), Y.ravel()
    wind = np.zeros(px.shape)
    xn, yn = np.roll(x, -1), np.roll(y, -1)
    for x0, y0, x1, y1 in zip(x, y, xn, yn):
        up = (y0 <= py) & (y1 > py)
        down = (y0 > py) & (y1 <= py)
        cross = (x1 - x0) * (py - y0) - (px - x0) * (y1 - y0)
        wind += np.where(up & (cross > 0), 1, 0) - np.where(down & (cross < 0), 1, 0)
    cell = ((hi - lo) / (res - 1)) ** 2
    return float(np.count_nonzero(wind) * cell)


def plane_map_job(cfg: dict) -> dict:
    """Single 1-Lipschitz maps into the sup-norm plane: certified covered area vs ``pi^2/2``."""
    out = []
    n = 16
    N = 2 * n * 8
    t = np.arange(N) * (TWO_PI / N)
    anchors = TWO_PI * np.arange(n) / n
    D = circ(t[:, None], anchors[None, :])
    srt = np.sort(D, axis=1)
    cands = {}
    cands["quarter pair (q_0, q_4)"] = (D[:, 0], D[:, 4])
    cands["antipodal pair (q_0, q_8)"] = (D[:, 0], D[:, 8])
    for k, l in [(0, 1), (0, 15), (1, 2), (3, 12)]:
        cands[f"order statistics (x_({k}), x_({l}))"] = (srt[:, k], srt[:, l])
    for r in (2, 4, 8):
        w = [np.min(D[:, [(s + i) % n for i in range(r)]], axis=1) for s in range(n)]
        cands[f"window-{r} minima (w_0, w_{n // 4})"] = (w[0], w[n // 4])
    half = [np.min(D[:, 0:8], axis=1), np.min(D[:, 8:16], axis=1)]
    cands["half-circle minima"] = (half[0], half[1])
    cands["min/max of anchor distances"] = (srt[:, 0], srt[:, -1])
    cands["mean of window-4 coords (1-Lipschitz)"] = (
        np.mean(D[:, 0:4], axis=1), np.mean(D[:, 4:8], axis=1))
    for name, (x, y) in cands.items():
        signed = 0.5 * float(np.sum(x * np.roll(y, -1) - np.roll(x, -1) * y))
        out.append({"map": name, "signed_area": signed,
                    "covered_area": winding_area(x, y, cfg["raster"])})
    best = max(out, key=lambda r: r["covered_area"])
    return {"kind": "plane_maps", "isoperimetric_cap": PI_SQ_2, "maps": out,
            "best_map": best["map"], "best_covered": best["covered_area"]}


# ---------------------------------------------------------------------------------------------
# Prong C: integer relations
# ---------------------------------------------------------------------------------------------


def lll(B: list[list[int]], delta: Fraction = Fraction(3, 4)) -> list[list[int]]:
    """Textbook LLL with exact rational Gram-Schmidt (small dimensions only)."""
    B = [list(map(int, b)) for b in B]
    n = len(B)

    def dot(u, v):
        return sum(a * b for a, b in zip(u, v))

    def gso(B):
        Bs, mu = [], [[Fraction(0)] * n for _ in range(n)]
        for i in range(n):
            v = [Fraction(x) for x in B[i]]
            for j in range(i):
                mu[i][j] = Fraction(dot(B[i], Bs[j])) / dot(Bs[j], Bs[j])
                v = [a - mu[i][j] * b for a, b in zip(v, Bs[j])]
            Bs.append(v)
        return Bs, mu

    Bs, mu = gso(B)
    k = 1
    while k < n:
        for j in range(k - 1, -1, -1):
            q = round(mu[k][j])
            if q:
                B[k] = [a - q * b for a, b in zip(B[k], B[j])]
                Bs, mu = gso(B)
        if dot(Bs[k], Bs[k]) >= (delta - mu[k][k - 1] ** 2) * dot(Bs[k - 1], Bs[k - 1]):
            k += 1
        else:
            B[k], B[k - 1] = B[k - 1], B[k]
            Bs, mu = gso(B)
            k = max(k - 1, 1)
    return B


def integer_relation(xs: list[float], tol: float, max_coeff: int = 10 ** 6):
    try:
        import mpmath  # noqa: F401
        from mpmath import mp, pslq
        mp.dps = 30
        rel = pslq([mp.mpf(x) for x in xs], tol=tol, maxcoeff=max_coeff, maxsteps=10 ** 5)
        return (list(rel) if rel else None), "mpmath.pslq"
    except ImportError:
        pass
    scale = 1.0 / tol
    rows = []
    for i, x in enumerate(xs):
        e = [0] * len(xs)
        e[i] = 1
        rows.append(e + [int(round(x * scale))])
    red = lll(rows)
    coeffs = red[0][:-1]
    if not any(coeffs):
        return None, "lll"
    return coeffs, "lll (mpmath not installed)"


def identify(name: str, x: float, tol_abs: float) -> dict:
    """Search ``x`` for integer relations with several bases.

    ``tol_abs`` is the absolute uncertainty of ``x``. A relation ``c0 x + sum c_i b_i = 0`` is
    called plausible only if its residual is within ``2 |c0| tol_abs`` and its coefficients are
    well below ``tol_rel^(-1/d)`` (``d`` numbers), the size at which relations appear by chance."""
    bases = {
        "pi^2": [PI ** 2],
        "pi^2, 1": [PI ** 2, 1.0],
        "pi^2, pi, 1": [PI ** 2, PI, 1.0],
        "pi^2, zeta(3)": [PI ** 2, ZETA3],
        "pi^2, pi, 1, zeta(3)": [PI ** 2, PI, 1.0, ZETA3],
    }
    tol = max(tol_abs, 1e-12)
    tol_rel = tol / max(abs(x), 1.0)
    found = []
    for bname, basis in bases.items():
        rel, method = integer_relation([x] + basis, tol)
        if not rel or rel[0] == 0:
            continue
        c0 = rel[0]
        resid = abs(sum(c * v for c, v in zip(rel, [x] + basis)))
        size = max(abs(c) for c in rel)
        spurious = tol_rel ** (-1.0 / (len(basis) + 1))
        terms = " + ".join(f"({Fraction(-c, c0)})*{b}" for c, b in zip(rel[1:], bname.split(", "))
                           if c) or "0"
        found.append({"basis": bname, "relation": [int(c) for c in rel], "method": method,
                      "residual": resid, "max_coeff": size, "spurious_scale": spurious,
                      "plausible": bool(size <= spurious / 10 and resid <= 2 * abs(c0) * tol),
                      "closed_form": f"x = {terms}"})
    return {"name": name, "value": x, "abs_uncertainty": tol, "relations": found}


# ---------------------------------------------------------------------------------------------
# Fourier-plane relaxation of the signed LP (an upper bound for the whole method)
# ---------------------------------------------------------------------------------------------


def fourier_relaxation(n: int) -> float:
    """Upper bound for every signed circulant calibration of the ``n``-anchor curve.

    On the Fourier plane ``P_s = span(cos(2 pi s i/n), sin(2 pi s i/n))`` the circulant form takes
    the value ``mu_s = 2 sum_k c_k sin(2 pi s k/n)`` (a discrete sine transform of the weights),
    and ``B_{P_s}`` is a regular ``2n/g``-gon of inradius ``sqrt(n/2)``, area
    ``(n^2/g) tan(pi g/(2n))`` with ``g = gcd(s, n)``. The objective is
    ``n sum_k c_k A_k = 2 sum_s mu_s Ahat_s``, ``Ahat_s = sum_k A_k sin(2 pi s k/n)``. Keeping only
    the Fourier-plane constraints ``|mu_s| lambda_s / 4 <= 1`` separates the LP:
    ``R_n = 8 sum_s |Ahat_s| / lambda_s``. As ``n -> oo``, ``Ahat_s ~ (n/2pi) 8/s^3`` for odd ``s``
    and ``lambda_s ~ n pi/2``, so ``R_n -> (64/pi^2) sum_{s odd} s^-3 = 56 zeta(3)/pi^2``."""
    K = (n - 1) // 2
    k = np.arange(1, K + 1)
    phi = TWO_PI * k / n
    A = 2 * phi * (PI - phi)
    s = np.arange(1, K + 1)
    Ahat = (A[None, :] * np.sin(TWO_PI * np.outer(s, k) / n)).sum(axis=1)
    g = np.gcd(s, n)
    lam = (n * n / g) * np.tan(PI * g / (2 * n))
    return float(8 * np.sum(np.abs(Ahat) / lam))


def fourier_report() -> dict:
    ns = [3, 5, 7, 9, 11, 13, 15, 21, 31, 51, 101]
    table = {str(n): fourier_relaxation(n) for n in ns}
    big = [201, 401, 801, 1601]
    vals = np.array([fourier_relaxation(n) for n in big])
    X = np.array([[1.0, n ** -2.0, n ** -4.0] for n in big])
    coef, *_ = np.linalg.lstsq(X, vals, rcond=None)
    limit = 56 * ZETA3 / PI ** 2
    extrap = float(coef[0])
    unc = max(abs(extrap - float(vals[-1])) * 1e-3, 1e-10)
    rel = identify("Fourier relaxation limit (extrapolated)", extrap, unc)
    rel["bases_note"] = "basis zeta(3)/pi^2 tested separately"
    rz, method = integer_relation([extrap, ZETA3 / PI ** 2], unc)
    return {"R_n": table, "R_n_large": {str(n): float(v) for n, v in zip(big, vals)},
            "extrapolated_limit": extrap, "closed_form_limit": "56 zeta(3)/pi^2",
            "closed_form_value": limit, "extrapolation_error": abs(extrap - limit),
            "relation_zeta3_over_pi2": {"relation": rz, "method": method},
            "identify": rel, "unsigned_limit_2pi2_3": TWO_PI_SQ_3}


# ---------------------------------------------------------------------------------------------
# Driver
# ---------------------------------------------------------------------------------------------


def _job_key(fn, args) -> str:
    """Stable id of a job: its function plus its first argument (the spec), config excluded."""
    return fn.__name__ + (json.dumps(args[0], sort_keys=True, default=str) if len(args) > 1
                          else "")


def run_parallel(jobs, workers: int, partial: Path | None = None, cfg: dict | None = None):
    """Run ``jobs``; with ``partial``, append each result to that JSONL checkpoint and skip
    jobs already there on restart (only if the stored config matches ``cfg``), so a crash
    loses at most the jobs in flight. The checkpoint is removed by ``drop_partial``."""
    out, done = [], {}
    if partial is not None and partial.exists():
        lines = partial.read_text().splitlines()
        try:
            same = json.loads(lines[0]).get("config") == json.loads(json.dumps(cfg, default=str))
        except (IndexError, json.JSONDecodeError):
            same = False
        for line in lines[1:] if same else []:
            try:
                rec = json.loads(line)
            except json.JSONDecodeError:
                continue  # torn last line from a crash
            done[rec["key"]] = rec["result"]
    if partial is not None and not done:
        partial.write_text(json.dumps({"config": cfg}, default=str) + "\n")
    out.extend(done.values())
    todo = [(fn, args) for fn, args in jobs if _job_key(fn, args) not in done]

    def keep(fn, args, res):
        out.append(res)
        if partial is not None:
            with partial.open("a") as f:
                f.write(json.dumps({"key": _job_key(fn, args), "result": res}, default=str)
                        + "\n")

    if workers <= 1:
        for fn, args in todo:
            keep(fn, args, fn(*args))
        return out
    with ProcessPoolExecutor(max_workers=workers) as ex:
        futs = {ex.submit(fn, *args): (fn, args) for fn, args in todo}
        for f in as_completed(futs):
            keep(*futs[f], f.result())
    return out


def drop_partial(partial: Path) -> None:
    if partial.exists():
        partial.unlink()


def ceilings() -> dict:
    p = ROOT / "benchmarks" / "marathon_24h_summary.json"
    if not p.exists():
        return {}
    d = json.loads(p.read_text())
    return {k: v["ceiling"] for k, v in d["part_a_linf"]["by_n"].items()}


def markdown(rep: dict) -> str:
    L = ["# Hypercompute Phase 3: probing the `2π²/3` pair-projection plateau", "",
         f"Generated {rep['generated_utc']} by `scripts/hypercompute_systolic_breakthrough.py` "
         f"(workers = {rep['config']['workers']}). Units: Mathlib `μH[2]` (hemisphere = 8).", "",
         "## Prong A: oriented constant calibrations", "",
         "| n | family | signed | orbits | LP value | max ratio | verified bound | "
         "unsigned closed form | `L^∞_n` ceiling | converged |",
         "|---|---|---|---|---|---|---|---|---|---|"]
    ce = rep["ceilings"]
    for r in sorted(rep["calibration"], key=lambda r: (r["n"], r["windows"], r["signed"])):
        b = r["best"]
        L.append(f"| {r['n']} | windows {tuple(r['windows'])} | {r['signed']} | {r['orbits']} | "
                 f"{b.get('lp_value', float('nan')):.6f} | {b.get('max_ratio', float('nan')):.7f}"
                 f" | {r.get('verified_bound', float('nan')):.6f} | "
                 f"{r['unsigned_closed_form']:.6f} | {ce.get(str(r['n']), float('nan')):.4f} | "
                 f"{r['converged']} |")
    if rep.get("calibration_strong"):
        L += ["", "### Strong-oracle re-solve (structured + pooled planes, fresh verification)", "",
              "| n | signed | planes in pool | rounds | LP value | oracle max ratio | "
              "verify max ratio | verified bound | unsigned closed form | converged |",
              "|---|---|---|---|---|---|---|---|---|---|"]
        for r in sorted(rep["calibration_strong"], key=lambda r: (r["n"], r["signed"])):
            b = r["best"]
            L.append(f"| {r['n']} | {r['signed']} | {r['pool_planes']} | {r['rounds']} | "
                     f"{b['lp_value']:.6f} | {b['max_ratio']:.8f} | {r['verify_max_ratio']:.8f} | "
                     f"{r['verified_bound']:.6f} | {r['unsigned_closed_form']:.6f} | "
                     f"{r['converged']} |")
    fr = rep.get("fourier_relaxation")
    if fr:
        L += ["", "### Fourier-plane relaxation: an upper bound for signed constant calibrations",
              "", "| n | R_n (upper bound, signed LP) | unsigned closed form |", "|---|---|---|"]
        for n, v in fr["R_n"].items():
            L.append(f"| {n} | {v:.6f} | {unsigned_closed_form(int(n)):.6f} |")
        L += ["", f"Extrapolated `R_∞ = {fr['extrapolated_limit']:.10f}`; closed form "
              f"`56 ζ(3)/π² = {fr['closed_form_value']:.10f}` (difference "
              f"{fr['extrapolation_error']:.1e}); integer relation with `ζ(3)/π²`: "
              f"{fr['relation_zeta3_over_pi2']['relation']}."]
    L += ["", "## Prong B: antipodal quotient on certified meshes", "",
          "| genus | area/2π | μH² | seam systole/π | local-isometry defect | glued pairs | "
          "inradius | χ(M/~) | double-cover genus | Pu ratio |",
          "|---|---|---|---|---|---|---|---|---|---|"]
    for r in sorted(rep["meshes"], key=lambda r: r["genus"]):
        L.append(f"| {r['genus']} | {r['area_over_2pi']:.4f} | {r['muH2']:.4f} | "
                 f"{r['seam_systole_over_pi']:.5f} | {r['local_isometry_max_defect']:.2e} | "
                 f"{100 * r['glued_pairs_fraction']:.1f}% | {r['inradius']:.4f} | "
                 f"{r['chi_quotient']} | {r['double_cover_genus']} | "
                 f"{r['pu_ratio_quotient']:.4f} |")
    L += ["", "Anchor-map image areas (coarse, vertex-interpolated Busemann area):", ""]
    for r in sorted(rep["meshes"], key=lambda r: r["genus"]):
        s = ", ".join(f"n={n}: {v['image_muH2_coarse']:.3f}"
                      for n, v in r["anchor_image_muH2"].items())
        L.append(f"- genus {r['genus']}: {s}")
    pm = rep["plane_maps"]
    L += ["", "Single 1-Lipschitz maps into the sup-norm plane (covered area, cap `π²/2 = "
          f"{PI_SQ_2:.6f}`):", "", "| map | signed area | covered area |", "|---|---|---|"]
    for r in pm["maps"]:
        L.append(f"| {r['map']} | {r['signed_area']:.4f} | {r['covered_area']:.4f} |")
    L += ["", "## Prong C: integer relations", ""]
    for r in rep["relations"]:
        good = [f for f in r["relations"] if f["plausible"]]
        txt = "; ".join(f"`{f['closed_form']}` (max coeff {f['max_coeff']}, {f['method']})"
                        for f in good) or "no plausible relation at this precision"
        L.append(f"- {r['name']} = {r['value']:.9f} ± {r['abs_uncertainty']:.1e}: {txt}")
    L += ["", "## Verdict", ""] + [f"- {v}" for v in rep["verdict"]]
    return "\n".join(L) + "\n"


def verdict(rep: dict) -> list[str]:
    out = []
    for r in sorted(rep.get("calibration_strong", []), key=lambda r: (r["n"], r["signed"])):
        out.append(f"Strong oracle, n = {r['n']}, signed = {r['signed']}: verified bound "
                   f"{r['verified_bound']:.6f} (LP {r['best']['lp_value']:.6f}, verify max ratio "
                   f"{r['verify_max_ratio']:.8f}, converged {r['converged']}); unsigned closed "
                   f"form {r['unsigned_closed_form']:.6f}; exceeds 2π²/3: "
                   f"{r['verified_bound'] > TWO_PI_SQ_3 + 1e-9}.")
    by = {(r["n"], tuple(r["windows"]), r["signed"]): r for r in rep["calibration"]}
    ce = rep["ceilings"]
    for n in sorted({r["n"] for r in rep["calibration"]}):
        s, u = by.get((n, (1,), True)), by.get((n, (1,), False))
        if s and u:
            out.append(f"n = {n}: signed {s.get('verified_bound', 0):.6f} vs unsigned "
                       f"{u.get('verified_bound', 0):.6f} (closed form "
                       f"{unsigned_closed_form(n):.6f}); ceiling {ce.get(str(n), float('nan')):.4f}.")
    best = max(rep["calibration"], key=lambda r: r.get("verified_bound", 0))
    out.append(f"Best verified calibration bound: {best.get('verified_bound', 0):.6f} "
               f"(n = {best['n']}, windows {tuple(best['windows'])}, signed = {best['signed']}); "
               f"2π²/3 = {TWO_PI_SQ_3:.6f}; exceeds 2π²/3: "
               f"{best.get('verified_bound', 0) > TWO_PI_SQ_3 + 1e-9}.")
    small = [v for k, v in ce.items() if int(k) <= 11]
    if small:
        out.append(f"7.5 is unreachable for n <= 11 by any method factoring through the anchor "
                   f"map: the l^inf_n filling-area ceilings are <= {max(small):.4f}.")
    out.append(f"Single maps into the sup-norm plane cover at most {rep['plane_maps']['best_covered']:.4f}"
               f" (isoperimetric cap π²/2 = {PI_SQ_2:.4f}).")
    return out


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--ns", type=int, nargs="+", default=[3, 5, 7, 9])
    ap.add_argument("--workers", type=int, default=2)
    ap.add_argument("--cap", type=float, default=900.0, help="seconds per LP configuration")
    ap.add_argument("--verify-cap", type=float, default=240.0)
    ap.add_argument("--rounds", type=int, default=400)
    ap.add_argument("--pool", type=int, default=3072)
    ap.add_argument("--starts", type=int, default=6)
    ap.add_argument("--nm-iter", type=int, default=150)
    ap.add_argument("--tol", type=float, default=1e-7)
    ap.add_argument("--seed", type=int, default=2026)
    ap.add_argument("--steiner-k", type=int, default=8)
    ap.add_argument("--raster", type=int, default=500)
    ap.add_argument("--families", nargs="+", default=["1u", "1s", "2s", "12s"],
                    help="window spec + u(nsigned)/s(igned), e.g. 1u 1s 2s 12s")
    ap.add_argument("--quick", action="store_true", help="tiny smoke test")
    ap.add_argument("--out", default="benchmarks/hypercompute_breakthrough")
    ap.add_argument("--stage", choices=["all", "strong", "report"], default="all",
                    help="strong: re-solve the anchor LPs with the strong oracle, merge results")
    ap.add_argument("--strong-cap", type=float, default=2400.0)
    ap.add_argument("--comb-cap", type=int, default=200000)
    ap.add_argument("--pool-fixed", type=int, default=300000)
    ap.add_argument("--pool-verify", type=int, default=300000)
    ap.add_argument("--refine", type=int, default=16)
    ap.add_argument("--verify-refine", type=int, default=120)
    ap.add_argument("--control-ns", type=int, nargs="*", default=[7])
    args = ap.parse_args()
    if args.stage == "report":
        rep = json.loads((ROOT / args.out).with_suffix(".json").read_text())
        finish(rep, args)
        write(rep, args)
        return
    if args.stage == "strong":
        if args.ns == [3, 5, 7, 9]:
            args.ns = [5, 7, 9]
        strong_stage(args)
        return
    if args.quick:
        args.ns, args.cap, args.verify_cap, args.pool, args.starts = [3, 5], 60, 20, 512, 3
        args.raster = 200
    os.environ.setdefault("OMP_NUM_THREADS", "1")
    cfg = {"cap": args.cap, "verify_cap": args.verify_cap, "rounds": args.rounds,
           "pool": args.pool, "starts": args.starts, "nm_iter": args.nm_iter, "tol": args.tol,
           "seed": args.seed, "steiner_k": args.steiner_k, "raster": args.raster,
           "mesh_ns": [3, 5, 7, 9], "workers": args.workers}
    t0 = time.time()
    specs = []
    for fam in args.families:
        windows, signed = tuple(int(c) for c in fam[:-1]), fam[-1] == "s"
        for n in args.ns:
            if max(windows) >= n or (len(windows) > 1 and n > 7):
                continue
            specs.append({"n": n, "windows": windows, "signed": signed})
    jobs = [(calibration_job, (s, cfg)) for s in specs]
    jobs += [(mesh_job, (g, cfg)) for g in (0, 1, 2)]
    jobs += [(plane_map_job, (cfg,))]
    partial = (ROOT / args.out).with_suffix(".partial.jsonl")
    results = run_parallel(jobs, args.workers, partial, cfg)
    rep = {
        "generated_utc": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
        "config": cfg,
        "reference": {"two_pi_sq_over_3": TWO_PI_SQ_3, "sixteen_pi_sq_over_27":
                      16 * PI ** 2 / 27, "pi_sq_over_2": PI_SQ_2, "hemisphere_muH": 8.0},
        "ceilings": ceilings(),
        "calibration": [r for r in results if r["kind"] == "calibration"],
        "meshes": [r for r in results if r["kind"] == "mesh"],
        "plane_maps": next(r for r in results if r["kind"] == "plane_maps"),
    }
    finish(rep, args)
    rep["total_seconds"] = round(time.time() - t0, 1)
    write(rep, args)
    drop_partial(partial)


def relations(rep: dict, tol: float) -> list[dict]:
    rels = []
    for key, label in (("calibration", "first pass"), ("calibration_strong", "strong")):
        for r in rep.get(key, []):
            if "verified_bound" not in r:
                continue
            tag = f"{label}, n={r['n']} windows={tuple(r['windows'])} signed={r['signed']}"
            unc = max(abs(r["verify_max_ratio"] - 1.0), tol) * r["best"]["lp_value"]
            rels.append(identify(f"LP value ({tag})", r["best"]["lp_value"], unc))
            rels.append(identify(f"verified bound ({tag})", r["verified_bound"], unc))
    return rels


def finish(rep: dict, args) -> None:
    rep["fourier_relaxation"] = fourier_report()
    rep["relations"] = relations(rep, args.tol)
    rep["verdict"] = verdict(rep)


def write(rep: dict, args) -> None:
    out = ROOT / args.out
    out.with_suffix(".json").write_text(json.dumps(rep, indent=1))
    out.with_suffix(".md").write_text(markdown(rep))
    print(markdown(rep))


def strong_stage(args) -> None:
    out = ROOT / args.out
    rep = json.loads(out.with_suffix(".json").read_text())
    cfg = dict(rep["config"])
    cfg.update({"strong_cap": args.strong_cap, "verify_cap": args.verify_cap,
                "rounds": args.rounds, "tol": args.tol, "nm_iter": args.nm_iter,
                "comb_cap": args.comb_cap, "pool_fixed": args.pool_fixed,
                "pool_verify": args.pool_verify, "screen_top": 400, "exact_cuts": 12,
                "refine": args.refine, "verify_refine": args.verify_refine})
    specs = [{"n": n, "windows": (1,), "signed": True} for n in args.ns]
    specs += [{"n": n, "windows": (1,), "signed": False} for n in args.control_ns]
    t0 = time.time()
    partial = out.with_suffix(".strong.partial.jsonl")
    res = run_parallel([(strong_job, (sp, cfg)) for sp in specs], args.workers, partial, cfg)
    rep["calibration_strong"] = res
    rep["config_strong"] = cfg
    rep["strong_seconds"] = round(time.time() - t0, 1)
    finish(rep, args)
    write(rep, args)
    drop_partial(partial)


if __name__ == "__main__":
    main()
