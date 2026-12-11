#!/usr/bin/env python3
"""Rational signed circulant calibrations for the oriented n-anchor bound (numerical comass).

Setting (see ``plans/hypercompute_next_bound.md`` and ``hypercompute_systolic_breakthrough.py``).
The anchor map ``q : M -> l^inf_n``, ``q_k(x) = d(x, iota(2 pi k / n))``, is 1-Lipschitz. For an
*oriented* filling, Stokes plus the signed area formula give, for any weights ``W_ij`` (i < j)
whose comass ratio is at most ``rho``,

    |sum_{i<j} W_ij S_ij| <= rho * mu_H^2(M),

where ``S_ij = oint q_i dq_j`` is the boundary circulation. For anchors at circle gap
``phi in [0, pi]``, ``S = 2 phi (pi - phi)`` (``BoundaryCirculation.lean``). The comass ratio of a
2-plane ``P`` with unit Pluecker vector ``p`` is ``|sum W_ij p_ij| * lambda(B_P) / 4``, where
``B_P`` is the unit ball of ``l^inf_n`` restricted to ``P``. Equivalently, in the per-plane
form used in Lean (``SignedComassCertificate.SignedComass``): for every ``A : R^{n x 2}`` and every
``B`` whose image has sup-diameter ``<= d``, ``|sum W_ij det(A_i, A_j)| lambda(B) <= rho d^2``.

For circulant weights ``W_{i,i+k} = c_k`` the objective is ``pi^2 * sum_k c_k q_k`` with
``q_k = 4 k (n - 2k) / n`` rational, so a rational ``c`` and a rational ``rho`` give an exact
rational comparison ``bound / (2 pi^2 / 3) = 3 (q . c) / (2 rho)``.

What this script certifies and what it does not:
* exact: the objective coefficients ``q_k`` and the comparison with ``2 pi^2 / 3`` for given ``rho``;
* NUMERICAL ONLY: ``rho``. It is the largest comass ratio found by a Grassmannian search
  (structured + random plane pools, Nelder-Mead and L-BFGS-B refinement). It is not a proof.
  An exact certificate needs a cover of ``Gr(2, n)`` (dimension ``2(n - 2)``) by cells on which
  the piecewise-algebraic ``lambda(B_P)`` is controlled; none is produced here.

Stages per odd ``n``:
1. ``fourier``: the separated LP on Fourier planes only (value ``R_n``, the ceiling of every signed
   circulant calibration; ``R_n -> 56 zeta(3) / pi^2``), and a Grassmannian search for the
   comass ratio of its weights. ``R_n / max ratio`` is what those weights really give.
2. ``lp`` (``n <= --lp-max-n``): the full cutting-plane LP with a pooled oracle, then rational
   rounding of the weights and a fresh heavy verification of the rounded weights.

RAM: one plane pool per worker, at most ``--pool`` planes (float32 Pluecker rows); no dense
(planes x planes) matrices. Run under ``scripts/memguard.py`` with ``--workers 2`` at most.

Outputs: ``benchmarks/oriented_certificates.json`` (summary) and ``.jsonl`` (one line per job).
"""

from __future__ import annotations

import argparse
import json
import math
import os
import sys
import time
from concurrent.futures import ProcessPoolExecutor, as_completed
from fractions import Fraction
from pathlib import Path

os.environ.setdefault("OMP_NUM_THREADS", "1")
os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
os.environ.setdefault("MKL_NUM_THREADS", "1")

import numpy as np  # noqa: E402
from scipy.optimize import linprog, minimize  # noqa: E402

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(HERE))

from discover_extremal_bound import ball_area  # noqa: E402
from hypercompute_systolic_breakthrough import (  # noqa: E402
    Comass, PlanePool, boundary_curve, family_coords, fourier_relaxation, frame,
    orthonormal_pairs, pair_orbits, random_frames, signed_areas)

PI = math.pi
TWO_PI = 2 * PI
ZETA3 = 1.2020569031595942853997381615114
LIMIT = 56 * ZETA3 / PI ** 2
TWO_PI_SQ_3 = 2 * PI ** 2 / 3


# ---------------------------------------------------------------------------------------------
# Exact data
# ---------------------------------------------------------------------------------------------


def exact_q(n: int) -> list[Fraction]:
    """``q_k = 4 k (n - 2k) / n``: the circulant objective is ``pi^2 * sum_k c_k q_k``."""
    return [Fraction(4 * k * (n - 2 * k), n) for k in range(1, (n - 1) // 2 + 1)]


def setup(n: int):
    coords = family_coords(n, (1,))
    m = len(coords)
    S = signed_areas(boundary_curve(n, coords))
    pairs, G = pair_orbits(n, coords)
    Svec = S[pairs[:, 0], pairs[:, 1]]
    obj = G @ Svec
    q = exact_q(n)
    # orbit k (k = 1..K) is the orbit of the pair (0, k); check that ordering and the closed form
    for k in range(1, (n - 1) // 2 + 1):
        row = G[k - 1]
        assert row[list(map(tuple, pairs)).index((0, k))] == 1.0, (n, k)
    err = float(np.max(np.abs(obj - PI ** 2 * np.array([float(x) for x in q]))))
    assert err < 1e-9, err
    return m, pairs, G, obj, q, err


def fourier_frames(m: int):
    i = np.arange(m)
    U, V = [], []
    for s in range(1, (m - 1) // 2 + 1):
        U.append(np.cos(TWO_PI * s * i / m))
        V.append(np.sin(TWO_PI * s * i / m))
    return orthonormal_pairs(np.array(U), np.array(V))


def sampled_structured_frames(m: int, rng, count: int):
    """Two-frequency planes plus planes spanned by random vectors in ``{-1, 0, 1}^m``."""
    i = np.arange(m)
    U, V = [], []
    for s in range(1, m // 2 + 1):
        for t in range(s, m // 2 + 1):
            for beta in np.linspace(0, PI, 24, endpoint=False):
                for g in (np.cos, np.sin):
                    U.append(np.cos(TWO_PI * s * i / m))
                    V.append(g(TWO_PI * t * i / m + beta))
    X = rng.integers(-1, 2, size=(count, m)).astype(float)
    Y = rng.integers(-1, 2, size=(count, m)).astype(float)
    return orthonormal_pairs(np.vstack([np.array(U), X]), np.vstack([np.array(V), Y]))


# ---------------------------------------------------------------------------------------------
# Oracle
# ---------------------------------------------------------------------------------------------


def refine(cm: Comass, wfull, cands, deadline, nm_iter: int, lbfgs: bool):
    out = []
    f = lambda v: -cm.ratio_exact(v, wfull)  # noqa: E731
    for _, v0 in cands:
        if time.time() > deadline:
            break
        res = minimize(f, v0, method="Nelder-Mead",
                       options={"maxiter": nm_iter * 2 * cm.m, "xatol": 1e-12, "fatol": 1e-15,
                                "adaptive": True})
        v, val = res.x, -res.fun
        if lbfgs:
            r2 = minimize(f, v, method="L-BFGS-B", options={"maxiter": 200, "ftol": 1e-15,
                                                            "gtol": 1e-12})
            if -r2.fun > val:
                v, val = r2.x, -r2.fun
        out.append((val, v))
    out.sort(key=lambda x: -x[0])
    return out


def max_ratio(cm: Comass, wfull, pools, cfg, deadline, warm=()):
    """Largest comass ratio found: screen every pool, evaluate exactly, refine the best."""
    cands = []
    for pool in pools:
        cands += pool.top(wfull, cfg["screen_top"])
    cands += [(0.0, v) for v in warm]
    exact = sorted(((cm.ratio_exact(v, wfull), v) for _, v in cands), key=lambda x: -x[0])
    found = exact[:cfg["exact_cuts"]] + refine(cm, wfull, exact[:cfg["refine"]], deadline,
                                               cfg["nm_iter"], cfg["lbfgs"])
    found.sort(key=lambda x: -x[0])
    return found


def lp_solve(A, obj):
    res = linprog(-obj, A_ub=np.vstack([A, -A]), b_ub=np.ones(2 * len(A)),
                  bounds=[(None, None)] * len(obj), method="highs",
                  options={"primal_feasibility_tolerance": 1e-10,
                           "dual_feasibility_tolerance": 1e-10})
    return res


def to_fraction(x: float, den: int) -> Fraction:
    return Fraction(x).limit_denominator(den)


def round_up(x: float, den: int) -> Fraction:
    return Fraction(math.ceil(x * den), den)


def certificate(n, q, c_frac: list[Fraction], rho_num: float, margin: float, den: int):
    """Exact rational summary for weights ``c`` with numerically found comass ratio."""
    rho = round_up(rho_num * (1 + margin), den)
    qc = sum(qk * ck for qk, ck in zip(q, c_frac))
    # bound = pi^2 * qc / rho ; compare with 2 pi^2 / 3 exactly
    ratio_to_2pi2_3 = Fraction(3, 2) * qc / rho
    return {
        "weights": [str(x) for x in c_frac], "q": [str(x) for x in q],
        "q_dot_c": str(qc), "rho_numerical": rho_num, "rho_rational": str(rho),
        "margin": margin,
        "bound_over_pi_sq": str(qc / rho), "bound": float(qc / rho) * PI ** 2,
        "bound_over_two_pi_sq_div_three": str(ratio_to_2pi2_3),
        "beats_two_pi_sq_div_three": bool(ratio_to_2pi2_3 > 1),
        "comass_certified": False,
    }


# ---------------------------------------------------------------------------------------------
# Jobs
# ---------------------------------------------------------------------------------------------


def make_pools(cm, m, rng, cfg):
    fa, fb = fourier_frames(m)
    sa, sb = sampled_structured_frames(m, rng, cfg["comb"])
    ra, rb = random_frames(cfg["pool"], m, rng)
    return [PlanePool(cm, (np.vstack([fa, sa]), np.vstack([fb, sb]))), PlanePool(cm, (ra, rb))]


def job(n: int, cfg: dict) -> dict:
    t0 = time.time()
    rng = np.random.default_rng(cfg["seed"] + 104729 * n)
    m, pairs, G, obj, q, setup_err = setup(n)
    cm = Comass(pairs, m, True)
    out = {"n": n, "orbits": len(q), "q": [str(x) for x in q], "setup_err": setup_err,
           "R_n": fourier_relaxation(n), "unsigned_closed_form": TWO_PI_SQ_3 * (1 - 1 / n ** 2)}
    pools = make_pools(cm, m, rng, cfg)
    vpools = [PlanePool(cm, random_frames(cfg["pool"], m, rng))]

    # Stage 1: Fourier-plane LP (the separated relaxation) and its true comass ratio.
    fa, fb = fourier_frames(m)
    fcuts = np.array([cm.rows(fa[i], fb[i], ball_area(fa[i], fb[i]), G) for i in range(len(fa))])
    res = lp_solve(fcuts, obj)
    cF = res.x
    wF = G.T @ cF
    found = max_ratio(cm, wF, pools + vpools, cfg, time.time() + cfg["verify_cap"])
    rF = max(1.0, found[0][0])
    out["fourier"] = {"lp_value": float(-res.fun), "weights": cF.tolist(),
                      "max_ratio": found[0][0], "true_bound": float(-res.fun) / rF,
                      "witness_plane": found[0][1].tolist()}
    if n > cfg["lp_max_n"]:
        out["seconds"] = round(time.time() - t0, 1)
        return out

    # Stage 2: full cutting-plane LP with the pooled oracle.
    deadline = t0 + cfg["lp_cap"]
    cuts = list(fcuts)
    for u, v in pairs:
        a, b = np.zeros(m), np.zeros(m)
        a[u], b[v] = 1.0, 1.0
        cuts.append(cm.rows(a, b, 4.0, G))
    history, warm, best = [], [], None
    converged = False
    for rnd in range(cfg["rounds"]):
        res = lp_solve(np.array(cuts), obj)
        if res.status != 0:
            history.append({"round": rnd, "status": int(res.status)})
            break
        c = res.x
        found = max_ratio(cm, G.T @ c, pools, cfg, deadline, warm[-8:])
        mr = found[0][0]
        lp_value = float(-res.fun)
        history.append({"round": rnd, "lp_value": lp_value, "max_ratio": mr, "cuts": len(cuts)})
        if best is None or lp_value / max(1.0, mr) > best["bound"]:
            best = {"bound": lp_value / max(1.0, mr), "lp_value": lp_value, "max_ratio": mr,
                    "weights": c.tolist(), "round": rnd}
        if mr <= 1 + cfg["tol"]:
            converged = True
            break
        if time.time() > deadline:
            break
        for r, v in found[:cfg["add"]]:
            if r > 1 + cfg["tol"]:
                aa, bb = frame(v, m)
                cuts.append(cm.rows(aa, bb, ball_area(aa, bb), G))
                warm.append(v)
    out["lp"] = {"converged": converged, "rounds": len(history), "cuts": len(cuts),
                 "history": history[-25:], "best": best}

    # Stage 3: rationalize, then verify the rounded weights against fresh planes.
    c_frac = [to_fraction(x, cfg["den"]) for x in best["weights"]]
    wq = G.T @ np.array([float(x) for x in c_frac])
    vpools.append(PlanePool(cm, random_frames(cfg["pool"], m, rng)))
    found = max_ratio(cm, wq, pools + vpools, cfg, time.time() + cfg["verify_cap"], warm[-16:])
    rho_num = max(1.0, found[0][0])
    out["certificate"] = certificate(n, q, c_frac, rho_num, cfg["margin"], cfg["den"])
    out["certificate"]["top_ratios"] = [r for r, _ in found[:10]]
    out["certificate"]["witness_plane"] = found[0][1].tolist()
    out["seconds"] = round(time.time() - t0, 1)
    return out


def fourier_limit_table() -> dict:
    ns = [7, 9, 11, 13, 15, 17, 19, 21, 51, 101, 201, 401, 801, 1601]
    tab = {str(n): fourier_relaxation(n) for n in ns}
    big = np.array([201, 401, 801, 1601], dtype=float)
    vals = np.array([tab[str(int(n))] for n in big])
    X = np.c_[np.ones_like(big), big ** -2.0, big ** -4.0]
    coef, *_ = np.linalg.lstsq(X, vals, rcond=None)
    return {"R_n": tab, "extrapolated_limit": float(coef[0]), "56zeta3_over_pi2": LIMIT,
            "extrapolation_error": abs(float(coef[0]) - LIMIT)}


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--ns", type=int, nargs="+", default=[7, 9, 11, 13, 15, 17, 19, 21])
    ap.add_argument("--lp-max-n", type=int, default=13)
    ap.add_argument("--workers", type=int, default=2)
    ap.add_argument("--lp-cap", type=float, default=1500.0)
    ap.add_argument("--verify-cap", type=float, default=600.0)
    ap.add_argument("--rounds", type=int, default=400)
    ap.add_argument("--pool", type=int, default=150_000)
    ap.add_argument("--comb", type=int, default=60_000)
    ap.add_argument("--screen-top", type=int, default=400)
    ap.add_argument("--exact-cuts", type=int, default=12)
    ap.add_argument("--refine", type=int, default=8)
    ap.add_argument("--add", type=int, default=8)
    ap.add_argument("--nm-iter", type=int, default=300)
    ap.add_argument("--no-lbfgs", action="store_true")
    ap.add_argument("--tol", type=float, default=1e-9)
    ap.add_argument("--den", type=int, default=10 ** 6)
    ap.add_argument("--margin", type=float, default=1e-6)
    ap.add_argument("--seed", type=int, default=20261211)
    ap.add_argument("--out", default=str(ROOT / "benchmarks" / "oriented_certificates.json"))
    args = ap.parse_args()
    if args.workers > 2:
        sys.exit("CLAUDE.md RAM budget: --workers 2 at most")
    cfg = {"lp_max_n": args.lp_max_n, "lp_cap": args.lp_cap, "verify_cap": args.verify_cap,
           "rounds": args.rounds, "pool": args.pool, "comb": args.comb,
           "screen_top": args.screen_top, "exact_cuts": args.exact_cuts, "refine": args.refine,
           "add": args.add, "nm_iter": args.nm_iter, "lbfgs": not args.no_lbfgs,
           "tol": args.tol, "den": args.den, "margin": args.margin, "seed": args.seed}
    out = Path(args.out)
    jl = out.with_suffix(".jsonl")
    t0 = time.time()
    results = {}
    with ProcessPoolExecutor(max_workers=args.workers) as ex:
        futs = {ex.submit(job, n, cfg): n for n in args.ns}
        for fut in as_completed(futs):
            n = futs[fut]
            try:
                r = fut.result()
            except Exception as e:  # keep the other jobs
                r = {"n": n, "error": repr(e)}
            results[n] = r
            with jl.open("a") as fh:
                fh.write(json.dumps({"time": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
                                     "config": cfg, **r}) + "\n")
            cert = r.get("certificate", {})
            print(f"[n={n}] R_n={r.get('R_n', float('nan')):.6f} "
                  f"fourier_true={r.get('fourier', {}).get('true_bound', float('nan')):.6f} "
                  f"cert_bound={cert.get('bound', float('nan')):.6f} "
                  f"beats={cert.get('beats_two_pi_sq_div_three')} ({r.get('seconds')} s)",
                  flush=True)
    summary = {"generated": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()), "config": cfg,
               "two_pi_sq_div_three": TWO_PI_SQ_3, "fourier_limit": fourier_limit_table(),
               "comass_certified": False,
               "note": "rho is the largest comass ratio found numerically, not a proof",
               "results": [results[n] for n in sorted(results)],
               "seconds": round(time.time() - t0, 1)}
    out.write_text(json.dumps(summary, indent=1))
    print(f"wrote {out} and {jl}")


if __name__ == "__main__":
    main()
