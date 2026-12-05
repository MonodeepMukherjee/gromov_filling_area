"""State-dependent 2-form calibrations on the 212 certified discrete fillings.

Search space (n = 16 boundary points b_0 .. b_{n-1}, Kuratowski coordinates
``x_i = d(., b_i)``):

    omega(x) = sum_{i<j} W_ij phi(x_i + x_j) dx_i ^ dx_j,

    phi_gauss(s) = exp(-alpha (s - pi)^2),   phi_tent(s) = max(0, 1 - alpha |s - pi|),

with alpha >= 0 (alpha = 0 is the constant-coefficient case) and circulant
weights ``W_ij = a_{(j - i) mod n}``, ``a_{n-s} = -a_s`` (the rotation-equivariant
convention of ``conjecture_discovery.py``; ``a_{n/2} = 0`` by antisymmetry).

Facts used:

* Closedness: ``d(phi(x_i + x_j)) ^ dx_i ^ dx_j = phi' (dx_i + dx_j) ^ dx_i ^ dx_j = 0``,
  so every term is closed, with primitive ``Psi(x_i + x_j) dx_j`` (``Psi' = phi``).
  By Stokes, ``int_M F^* omega`` depends only on the boundary data, which is the
  same for every filling. It is still integrated face by face on each mesh and
  compared with the exact boundary integral (a pipeline check).
* Face integrals: ``x_i + x_j`` is linear on a face, and the push-forward of the
  uniform measure on a triangle under a linear map is the triangular
  distribution with min/mode/max at the sorted vertex values. So
  ``int_f phi(s) dA = A_f E[phi(S)]``, computed by Gauss-Legendre on pieces split at
  every kink of the density and of phi. This is exact for the tent and accurate
  to machine precision for the Gaussian.
* Comass: each ``x_i`` is 1-Lipschitz, so the relevant norm is the comass for maps
  whose coordinate gradients satisfy ``|g_i| <= 1``:
  ``c(W) = max_{|z_i| = 1} z^* (-i W) z / 2``.
  ``(n / 2) ||W||_2`` is a sound upper bound for it (exact for circulant W, the
  alpha = 0 case). ``W(x) = A o Phi(x)`` is not circulant for alpha > 0, so the
  bound comes as a bracket: the spectral upper bound (used for the reported
  sound value) and a multi-start lower estimate at the worst states.
* Optimization: for fixed alpha, maximizing ``min_M <a, G_M(alpha)>`` subject to
  ``(n / 2) ||W(x; a)||_2 <= 1`` at every sampled state is convex. It is solved
  exactly by an LP with eigenvector cutting planes, then searched over alpha
  (grid plus bounded Brent).

Normalization is by the global maximum over the states the 212 meshes actually
visit (vertices plus barycentric face grids), as requested. That makes the
bound empirical. It is a theorem for a filling only if the comass also stays
<= 1 on that filling's Kuratowski image. The states of the round hemisphere,
the conjectured extremal filling, are therefore checked out of sample.

Usage:  .venv/bin/python3 scripts/nonlinear_calibration_search.py
"""

from __future__ import annotations

import argparse
import json
import os
import sys
import time
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path

import numpy as np
from scipy.optimize import linprog, minimize_scalar
from scipy.special import erf

sys.path.insert(0, str(Path(__file__).resolve().parent))
from conjecture_discovery import (  # noqa: E402
    FOURTEEN_ZETA3_OVER_PI, calibration_lp, comass_estimate, continuum_pair_invariants,
    kuratowski_matrix, load_bases, perturb_job, pl_gradients)
from explore_genus2 import FillingProblem, build_mesh  # noqa: E402

TWO_PI = 2 * np.pi
GL_T, GL_W = np.polynomial.legendre.leggauss(8)


# ---------------------------------------------------------------------------
# Profiles phi, their primitives Psi (Psi(pi) = 0) and kinks
# ---------------------------------------------------------------------------


def phi(kind: str, alpha: float, s):
    if alpha == 0.0:
        return np.ones_like(s)
    if kind == "gauss":
        return np.exp(-alpha * (s - np.pi) ** 2)
    return np.maximum(0.0, 1.0 - alpha * np.abs(s - np.pi))


def psi(kind: str, alpha: float, u):
    r = u - np.pi
    if alpha == 0.0:
        return r
    if kind == "gauss":
        return 0.5 * np.sqrt(np.pi / alpha) * erf(np.sqrt(alpha) * r)
    a = np.minimum(np.abs(r), 1.0 / alpha)
    return np.sign(r) * (a - 0.5 * alpha * a * a)


def kinks(kind: str, alpha: float) -> list[float]:
    if kind == "tent" and alpha > 0:
        return [np.pi - 1 / alpha, np.pi, np.pi + 1 / alpha]
    return [np.pi]


def piecewise_gl(lo, hi, extra):
    """Gauss-Legendre nodes/weights on [lo, hi] split at the breakpoints ``extra``.

    lo, hi: (...); extra: (..., K). Returns nodes, weights of shape (..., P, 8).
    """
    br = np.concatenate([lo[..., None], np.clip(extra, lo[..., None], hi[..., None]),
                         hi[..., None]], axis=-1)
    br.sort(axis=-1)
    left, right = br[..., :-1, None], br[..., 1:, None]
    half = 0.5 * (right - left)
    return left + half * (GL_T + 1), half * GL_W


def triangle_mean(kind: str, alpha: float, s: np.ndarray) -> np.ndarray:
    """E[phi(S)] for S ~ Triangular(sorted vertex values); s: (..., 3)."""
    s = np.sort(s, axis=-1)
    s1, s2, s3 = s[..., 0], s[..., 1], s[..., 2]
    width = s3 - s1
    extra = np.concatenate([s2[..., None], np.broadcast_to(
        np.array(kinks(kind, alpha)), s.shape[:-1] + (len(kinks(kind, alpha)),))], -1)
    u, w = piecewise_gl(s1, s3, extra)
    tiny = 1e-150
    e1 = s1[..., None, None]
    e2 = s2[..., None, None]
    e3 = s3[..., None, None]
    wd = np.maximum(width, tiny)[..., None, None]
    rho = np.where(u <= e2, 2 * (u - e1) / (wd * np.maximum(e2 - e1, tiny)),
                   2 * (e3 - u) / (wd * np.maximum(e3 - e2, tiny)))
    val = (phi(kind, alpha, u) * rho * w).sum(axis=(-1, -2))
    degenerate = width < 1e-12
    return np.where(degenerate, phi(kind, alpha, s.mean(-1)), val)


# ---------------------------------------------------------------------------
# Meshes and alpha-independent per-mesh data
# ---------------------------------------------------------------------------


def regenerate_meshes(input_path: str, n_perturb: int, strict_tol: float, seed: int,
                      workers: int) -> tuple[list[dict], int]:
    """Exactly the 12 + n_perturb meshes of ``conjecture_discovery.py`` (same seeds)."""
    bases = load_bases(input_path)
    n_b = int(json.loads(Path(input_path).read_text())["config"]["n_boundary"])
    rng = np.random.default_rng(seed)
    jobs = [(bases[i % len(bases)], i, n_b, strict_tol, int(rng.integers(2**31)))
            for i in range(int(1.25 * n_perturb) + 8)]
    with ProcessPoolExecutor(workers) as ex:
        perturbed = [p for p in ex.map(perturb_job, jobs, chunksize=2) if p is not None]
    perturbed = perturbed[:n_perturb]
    items = [{"genus": b["genus"], "lengths": np.asarray(b["lengths"]).tolist(),
              "label": f"extremal g{b['genus']} r{b['restart']}"} for b in bases]
    items += [{"genus": p["genus"], "lengths": np.asarray(p["lengths"]).tolist(),
               "label": f"perturb {p['perturbation']} of g{p['genus']} "
                        f"r{p['source_restart']} (sigma {p['sigma']:.3f})"}
              for p in perturbed]
    return items, n_b


def bary_grid(level: int) -> np.ndarray:
    pts = [(i, j, level - i - j) for i in range(level + 1) for j in range(level + 1 - i)]
    return np.array(pts, float) / level


def mesh_data(args) -> dict:
    item, n_b, level, dense_level = args
    mesh = build_mesh(item["genus"], n_b=n_b)
    prob = FillingProblem(mesh)
    ell = np.asarray(item["lengths"])
    D = kuratowski_matrix(prob, ell)  # (V, n)
    gx, gy, area_f = pl_gradients(mesh, ell, D)
    iu, ju = np.triu_indices(n_b, 1)
    det = gx[:, iu] * gy[:, ju] - gy[:, iu] * gx[:, ju]  # (F, P)
    Dv = D[mesh.faces]  # (F, 3, n)
    S = Dv[:, :, iu] + Dv[:, :, ju]  # (F, 3, P)

    def states(lv):
        X = np.einsum("qk,fkn->fqn", bary_grid(lv), Dv).reshape(-1, n_b)
        return np.unique(np.round(X, 12), axis=0)

    return {"genus": item["genus"], "label": item["label"], "area": float(area_f.sum()),
            "wdet": det * area_f[:, None], "S": np.moveaxis(S, 1, -1),
            "states": states(level), "dense_states": states(dense_level),
            "bnd_err": float(np.abs(D[mesh.boundary] - tent_matrix(n_b)).max())}


def tent_matrix(n: int) -> np.ndarray:
    th = TWO_PI * np.arange(n) / n
    X = np.abs(th[:, None] - th[None, :]) % TWO_PI
    return np.minimum(X, TWO_PI - X)


def separation_basis(n: int) -> np.ndarray:
    """B[s-1, p] = coefficient of a_s in W_{i_p j_p} (i < j), s = 1 .. n/2 - 1."""
    iu, ju = np.triu_indices(n, 1)
    d = ju - iu
    h = n // 2
    B = np.zeros((h - 1, len(iu)))
    for s in range(1, h):
        B[s - 1, d == s] = 1.0
        B[s - 1, d == n - s] = -1.0
    return B


def circulant_mats(n: int) -> np.ndarray:
    """C[s-1] = antisymmetric circulant with +1 at j - i = s, -1 at j - i = -s (mod n)."""
    h = n // 2
    idx = (np.arange(n)[None, :] - np.arange(n)[:, None]) % n
    C = np.zeros((h - 1, n, n))
    for s in range(1, h):
        C[s - 1][idx == s] = 1.0
        C[s - 1][idx == n - s] = -1.0
    return C


# ---------------------------------------------------------------------------
# Pairings and comass
# ---------------------------------------------------------------------------


def mesh_pairs(md: dict, kind: str, alpha: float) -> np.ndarray:
    """J_p = int_M phi(x_i + x_j) dx_i ^ dx_j, face by face, for every pair p."""
    return (md["wdet"] * triangle_mean(kind, alpha, md["S"])).sum(0)


def boundary_pairs(n: int, kind: str, alpha: float) -> np.ndarray:
    """Exact Stokes value: closed boundary integral of Psi(x_i + x_j) dx_j.

    On the boundary circle the coordinates are the tents d_{S^1}(theta, theta_i),
    which are linear between consecutive boundary points (kinks lie on the grid).
    """
    T = tent_matrix(n)  # T[k, i] = x_i at b_k
    Tn = np.roll(T, -1, axis=0)
    iu, ju = np.triu_indices(n, 1)
    u0 = T[:, iu] + T[:, ju]
    u1 = Tn[:, iu] + Tn[:, ju]
    dv = Tn[:, ju] - T[:, ju]
    lo, hi = np.minimum(u0, u1), np.maximum(u0, u1)
    ks = np.broadcast_to(np.array(kinks(kind, alpha)), lo.shape + (len(kinks(kind, alpha)),))
    nodes, w = piecewise_gl(lo, hi, ks)
    width = hi - lo
    mean_psi = np.where(width > 1e-14,
                        (psi(kind, alpha, nodes) * w).sum((-1, -2)) / np.maximum(width, 1e-300),
                        psi(kind, alpha, u0))
    return (mean_psi * dv).sum(0)


def phi_tensor(kind: str, alpha: float, X: np.ndarray) -> np.ndarray:
    return phi(kind, alpha, X[:, :, None] + X[:, None, :])


def spectral_comass(Phi: np.ndarray, Wc: np.ndarray, chunk: int = 20000) -> np.ndarray:
    """(n/2) ||A o Phi(x)||_2 for every state; Phi: (N, n, n), Wc: (n, n)."""
    n = Wc.shape[0]
    out = np.empty(len(Phi))
    for k in range(0, len(Phi), chunk):
        W = Phi[k:k + chunk] * Wc
        lam = np.linalg.eigvalsh(-W @ W)[:, -1]  # W antisymmetric: -W^2 = W^T W
        out[k:k + chunk] = 0.5 * n * np.sqrt(np.maximum(lam, 0.0))
    return out


def cut_row(Phi_k: np.ndarray, Wc: np.ndarray, C: np.ndarray) -> np.ndarray:
    """Linear cut (n/2) v^* H(x; a) v <= 1 from the top eigenvector v at state x."""
    n = Wc.shape[0]
    _, vec = np.linalg.eigh(-1j * (Phi_k * Wc))
    v = vec[:, -1]
    return 0.5 * n * np.real(np.einsum("i,sij,j->s", v.conj(), -1j * (Phi_k[None] * C), v))


def solve_alpha(kind: str, alpha: float, meshes: list[dict], X: np.ndarray, n: int,
                B: np.ndarray, C: np.ndarray, sign: np.ndarray, max_iter: int = 60,
                cuts_per_iter: int = 64, tol: float = 1e-6, ws_size: int = 4000,
                max_rounds: int = 8) -> dict:
    """max_a min_M <a, G_M> s.t. (n/2)||W(x; a)||_2 <= 1 on every state x.

    Eigenvector cutting planes on a working set of states; after each round all
    states are checked and the worst ones join the working set. The returned a is
    rescaled by the max over *all* states, so the value is sound for the sample
    whether or not the cutting planes converged.
    """
    G = np.array([sg * (B @ mesh_pairs(md, kind, alpha)) for md, sg in zip(meshes, sign)])
    h1 = B.shape[0]
    Phi = phi_tensor(kind, alpha, X)
    rows: list[np.ndarray] = []
    box = 50.0
    c_obj = np.r_[np.zeros(h1), -1.0]
    A_obj = np.hstack([-G, np.ones((len(G), 1))])

    def lp():
        A = A_obj if not rows else np.vstack([A_obj, np.hstack([np.array(rows),
                                                                np.zeros((len(rows), 1))])])
        b = np.r_[np.zeros(len(G)), np.ones(len(rows))]
        res = linprog(c_obj, A_ub=A, b_ub=b, bounds=[(-box, box)] * h1 + [(None, None)],
                      method="highs")
        return res.x[:h1]

    a = lp()
    cm_all = spectral_comass(Phi, np.tensordot(a, C, 1))
    ws = np.argsort(cm_all)[::-1][:ws_size]
    iters = 0
    for _ in range(max_rounds):
        for _ in range(max_iter):
            iters += 1
            Wc = np.tensordot(a, C, 1)
            cm = spectral_comass(Phi[ws], Wc)
            if cm.max() <= 1 + tol:
                break
            top = np.argsort(cm)[::-1][:cuts_per_iter]
            rows += [cut_row(Phi[ws[k]], Wc, C) for k in top if cm[k] > 1 + tol]
            a = lp()
        cm_all = spectral_comass(Phi, np.tensordot(a, C, 1))
        if cm_all.max() <= 1 + tol:
            break
        bad = np.argsort(cm_all)[::-1][:ws_size // 2]
        ws = np.union1d(ws, bad[cm_all[bad] > 1 + tol])
    ratio = float(cm_all.max())
    a_n = a / ratio
    vals = G @ a_n
    return {"kind": kind, "alpha": float(alpha), "a": a_n.tolist(),
            "bound": float(vals.min()), "values": vals, "iterations": iters,
            "cuts": len(rows), "lp_ratio_before_rescale": ratio,
            "hit_box": bool(np.abs(a).max() >= box - 1e-6)}


# ---------------------------------------------------------------------------
# Hemisphere states (out-of-sample check) and exact-comass bracket
# ---------------------------------------------------------------------------


def hemisphere_states(n: int, n_lat: int = 60, n_lon: int = 240) -> np.ndarray:
    th = TWO_PI * np.arange(n) / n
    beta = np.linspace(0, np.pi / 2, n_lat + 1)  # colatitude
    lon = TWO_PI * np.arange(n_lon) / n_lon
    bb, ll = np.meshgrid(beta, lon, indexing="ij")
    c = np.sin(bb.ravel())[:, None] * np.cos(ll.ravel()[:, None] - th[None, :])
    return np.arccos(np.clip(c, -1, 1))


def exact_comass_bracket(kind: str, alpha: float, a: np.ndarray, X: np.ndarray, C: np.ndarray,
                         top_k: int = 64, starts: int = 24, seed: int = 0) -> dict:
    """Lower estimate of max_x c(W(x)) by multi-start phase search at the top-k states.

    The upper end of the bracket is max_x (n/2)||W(x)||_2. If the best lower
    estimate is >= the spectral bound of every state outside the top k, the
    lower estimate is the global maximum up to the local search.
    """
    Wc = np.tensordot(a, C, 1)
    Phi = phi_tensor(kind, alpha, X)
    spec = spectral_comass(Phi, Wc)
    order = np.argsort(spec)[::-1]
    rng = np.random.default_rng(seed)
    best = 0.0
    for k in order[:top_k]:
        cm, _, _ = comass_estimate(Phi[k] * Wc, rng, starts=starts)
        best = max(best, cm)
    rest = float(spec[order[top_k]]) if len(order) > top_k else 0.0
    return {"spectral_upper": float(spec[order[0]]), "phase_search_lower": float(best),
            "next_state_spectral": rest, "max_is_certified_up_to_local_search": best >= rest}


# ---------------------------------------------------------------------------
# Driver
# ---------------------------------------------------------------------------


GRIDS = {"gauss": [0.0, 0.02, 0.05, 0.1, 0.2, 0.35, 0.5, 0.75, 1.0, 1.5, 2.0, 3.0, 5.0,
                   8.0, 12.0, 20.0],
         "tent": [0.0, 0.01, 0.02, 0.05, 0.1, 0.15, 0.2, 0.3, 0.4, 0.5, 0.75, 1.0, 1.5, 2.0, 3.0, 5.0]}


def main():
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--input", default="benchmarks/extremal_discovery.json")
    ap.add_argument("--reference", default="benchmarks/conjecture_discovery.json",
                    help="per-mesh areas used to check the regenerated meshes")
    ap.add_argument("--n-perturb", type=int, default=200)
    ap.add_argument("--strict-tol", type=float, default=1e-10)
    ap.add_argument("--seed", type=int, default=2026)
    ap.add_argument("--level", type=int, default=3, help="barycentric comass grid (search)")
    ap.add_argument("--dense-level", type=int, default=8, help="barycentric grid (final)")
    ap.add_argument("--brent-iter", type=int, default=20)
    ap.add_argument("--workers", type=int, default=min(4, os.cpu_count() or 1))
    ap.add_argument("--out", default="benchmarks/nonlinear_calibrations.json")
    args = ap.parse_args()
    t0 = time.time()

    items, n = regenerate_meshes(args.input, args.n_perturb, args.strict_tol, args.seed,
                                 args.workers)
    print(f"{len(items)} certified meshes regenerated ({time.time() - t0:.0f} s)", flush=True)
    with ProcessPoolExecutor(args.workers) as ex:
        meshes = list(ex.map(mesh_data, [(it, n, args.level, args.dense_level)
                                         for it in items], chunksize=4))
    areas = np.array([m["area"] for m in meshes])
    ref_check = None
    if Path(args.reference).exists():
        ref = json.loads(Path(args.reference).read_text())["per_mesh"]
        if len(ref) == len(meshes):
            ref_check = float(max(abs(r["area"] - m["area"]) for r, m in zip(ref, meshes)))
    print(f"mesh data ready ({time.time() - t0:.0f} s); area mismatch vs reference "
          f"{ref_check}", flush=True)

    X = np.unique(np.concatenate([m["states"] for m in meshes]), axis=0)
    Xd = np.unique(np.concatenate([m["dense_states"] for m in meshes]), axis=0)
    Xh = hemisphere_states(n)
    print(f"comass states: {len(X)} (search), {len(Xd)} (dense), {len(Xh)} (hemisphere)",
          flush=True)
    B, C = separation_basis(n), circulant_mats(n)

    # orientation per mesh (alpha = 0 pairing vs the boundary reference) + Stokes checks
    J0_ref = boundary_pairs(n, "gauss", 0.0)
    sign = np.array([np.sign(mesh_pairs(m, "gauss", 0.0) @ J0_ref) for m in meshes])
    iu, ju = np.triu_indices(n, 1)
    I_cont = continuum_pair_invariants(n)[iu, ju]
    checks = {"regenerated_area_max_abs_diff_vs_conjecture_discovery": ref_check,
              "boundary_row_max_error": max(m["bnd_err"] for m in meshes),
              "alpha0_boundary_vs_continuum_pair_invariants":
                  float(np.abs(np.abs(J0_ref) - np.abs(I_cont)).max()),
              "stokes_face_vs_boundary_max_abs_error": {}}
    for kind, alpha in (("gauss", 0.0), ("gauss", 0.5), ("gauss", 5.0), ("tent", 0.3),
                        ("tent", 2.0)):
        Jb = boundary_pairs(n, kind, alpha)
        err = max(float(np.abs(sg * mesh_pairs(m, kind, alpha) - Jb).max())
                  for m, sg in zip(meshes, sign))
        checks["stokes_face_vs_boundary_max_abs_error"][f"{kind}_{alpha:g}"] = err
    print("Stokes checks:", checks["stokes_face_vs_boundary_max_abs_error"], flush=True)

    base_lp = calibration_lp(continuum_pair_invariants(n)[0], n)["value"]
    scans, best_by_kind = {}, {}
    for kind, grid in GRIDS.items():
        cache: dict[float, dict] = {}

        def run(alpha, kind=kind, cache=cache):
            alpha = float(max(alpha, 0.0))
            if alpha not in cache:
                cache[alpha] = solve_alpha(kind, alpha, meshes, X, n, B, C, sign)
                r = cache[alpha]
                print(f"  {kind:5s} alpha={alpha:8.4f}  bound={r['bound']:.6f}  "
                      f"(iters {r['iterations']}, cuts {r['cuts']})", flush=True)
            return cache[alpha]

        for alpha in grid:
            run(alpha)
        alphas = sorted(cache)
        k = int(np.argmax([cache[x]["bound"] for x in alphas]))
        lo = alphas[max(k - 1, 0)]
        hi = alphas[min(k + 1, len(alphas) - 1)]
        if hi > lo:
            minimize_scalar(lambda x: -run(x)["bound"], bounds=(lo, hi), method="bounded",
                            options={"xatol": 1e-4 * max(1.0, hi), "maxiter": args.brent_iter})
        alphas = sorted(cache)
        best = max(cache.values(), key=lambda r: r["bound"])
        best_by_kind[kind] = best
        scans[kind] = [{"alpha": x, "bound": cache[x]["bound"],
                        "iterations": cache[x]["iterations"], "hit_box": cache[x]["hit_box"]}
                       for x in alphas]
        print(f"best {kind}: alpha={best['alpha']:.5f} bound={best['bound']:.6f}", flush=True)

    # final verification of each family's optimum on the dense grid + hemisphere
    finals = {}
    for kind, r in best_by_kind.items():
        a = np.array(r["a"])
        Wc = np.tensordot(a, C, 1)
        dense_max = float(spectral_comass(phi_tensor(kind, r["alpha"], Xd), Wc).max())
        hemi = spectral_comass(phi_tensor(kind, r["alpha"], Xh), Wc)
        bracket = exact_comass_bracket(kind, r["alpha"], a, Xd, C, seed=args.seed)
        vals = r["values"] / dense_max  # renormalized on the dense grid
        ratios = vals / areas
        worst = int(np.argmin(ratios))
        by_genus = {}
        for g in sorted({m["genus"] for m in meshes}):
            sel = np.array([m["genus"] == g for m in meshes])
            by_genus[str(g)] = {"meshes": int(sel.sum()),
                                "min_integral": float(vals[sel].min()),
                                "min_ratio_integral_over_area": float(ratios[sel].min()),
                                "max_ratio_integral_over_area": float(ratios[sel].max())}
        bound = float(vals.min())
        hemi_max = float(hemi.max())
        finals[kind] = {
            "alpha": r["alpha"], "a_s": (a / dense_max).tolist(),
            "bound_sound_spectral_dense": bound,
            "bound_search_grid": r["bound"],
            "bound_if_exact_comass_at_phase_search_lower":
                bound * dense_max / bracket["phase_search_lower"]
                if bracket["phase_search_lower"] > 0 else None,
            "min_ratio_integral_over_area": float(ratios.min()),
            "worst_mesh": meshes[worst]["label"],
            "ratio_to_14zeta3_over_pi": bound / FOURTEEN_ZETA3_OVER_PI,
            "ratio_to_2pi": bound / TWO_PI,
            "gain_over_constant_lp_n16": bound - base_lp,
            "dense_over_search_comass": dense_max,
            "exact_comass_bracket_after_normalization":
                {k: (v / dense_max if isinstance(v, float) else v)
                 for k, v in bracket.items()},
            "hemisphere_max_spectral_comass": hemi_max,
            "hemisphere_states_within_unit_comass": hemi_max <= 1 + 1e-9,
            "bound_renormalized_to_include_hemisphere": bound / max(1.0, hemi_max),
            "by_genus": by_genus,
        }
        print(f"{kind}: sound bound {bound:.6f} (x{bound / FOURTEEN_ZETA3_OVER_PI:.5f} of "
              f"14z3/pi, x{bound / TWO_PI:.5f} of 2pi); hemisphere comass {hemi_max:.4f}",
              flush=True)

    best_kind = max(finals, key=lambda k: finals[k]["bound_sound_spectral_dense"])
    best = finals[best_kind]
    out = {
        "description": "State-dependent 2-form calibrations omega = sum_{i<j} W_ij "
                       "phi(x_i + x_j) dx_i ^ dx_j, x_i = d(., b_i), with circulant W and "
                       "phi Gaussian / tent peaked at s = pi, optimized over (alpha, a_s) "
                       "on the 212 certified meshes (genus 0-2).",
        "config": vars(args) | {"n_boundary": n, "grids": GRIDS},
        "conventions": {
            "weights": "W_ij = a_{(j-i) mod n}, a_{n-s} = -a_s, s = 1..n/2-1",
            "comass": "c(W) = max_{|z_i|=1} z^*(-iW)z/2 (coordinates 1-Lipschitz); "
                      "normalization uses the sound upper bound (n/2)||W||_2",
            "normalization": "global max over every sampled state of all 212 meshes",
            "closedness": "each term is closed (coefficient depends on x_i + x_j only); "
                          "int_M omega is the same for every filling (Stokes)",
        },
        "reference": {"fourteen_zeta3_over_pi": FOURTEEN_ZETA3_OVER_PI, "two_pi": TWO_PI,
                      "constant_coefficient_lp_n16": base_lp},
        "meshes": {"count": len(meshes),
                   "by_genus": {str(g): int(sum(m["genus"] == g for m in meshes))
                                for g in (0, 1, 2)},
                   "min_area": float(areas.min()), "max_area": float(areas.max()),
                   "comass_states_search": int(len(X)), "comass_states_dense": int(len(Xd)),
                   "hemisphere_states": int(len(Xh))},
        "checks": checks,
        "scans": scans,
        "families": finals,
        "best": {"family": best_kind, **{k: best[k] for k in (
            "alpha", "bound_sound_spectral_dense", "ratio_to_14zeta3_over_pi", "ratio_to_2pi",
            "gain_over_constant_lp_n16", "min_ratio_integral_over_area", "worst_mesh",
            "hemisphere_states_within_unit_comass", "bound_renormalized_to_include_hemisphere")}},
        "total_seconds": round(time.time() - t0, 2),
    }
    Path(args.out).write_text(json.dumps(out, indent=2) + "\n")
    print(f"\nbest: {best_kind} alpha={best['alpha']:.5f} bound "
          f"{best['bound_sound_spectral_dense']:.6f} vs 14 zeta(3)/pi "
          f"{FOURTEEN_ZETA3_OVER_PI:.6f}, 2 pi {TWO_PI:.6f}; constant LP n={n}: {base_lp:.6f}")
    print(f"Saved {args.out} ({out['total_seconds']} s)")


if __name__ == "__main__":
    main()
