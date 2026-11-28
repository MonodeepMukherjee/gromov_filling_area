"""Overnight run: L^inf_n minimal-surface ceilings (odd n <= 15) and k = 64 genus 0-3 areas.

Part A -- L^inf_n ceilings. For equidistant anchors with odd n in {3, 5, ..., 15}, minimize the
mu_H^2 area (Mathlib units: round hemisphere = 8) of triangulated disks spanning the exact
n-anchor Kuratowski curve gamma_n, using the analytic-gradient engine of
``linf_multi_point_search.py``. The mesh has about 96 boundary vertices (M = 2 n s, so that
every break of gamma_n is a vertex) and R rings, giving 1 + (R - 1) M interior vertices
(R = 4: 289 interior for M = 96, the nearest constant-ring mesh to 256). Restarts alternate
hemisphere-image and cone starts; restarts >= 2 add Gaussian noise to interior vertices. Every
result is an UPPER bound ("ceiling") on the minimal filling area of gamma_n, not a lower bound.
Odd n has no antipodal redundancy, so the effective anchor count is m = n.

Part B -- genus 0-3 certified search. Same exact-subgradient engine as
``hunt_counterexample_g2_g3.py`` (L-BFGS-B alternated with backtracking subgradient
descent; penalty continuation 1e2 -> 1e3 -> 1e4) on orientable fillings of genus 0..3 with
24 boundary vertices, warm-started from the hemisphere profile (restart 0 exact, others
jittered), certified on the k = 64 Steiner graph at tolerance 1e-10 plus the exact
corner-cut bound. Then fits A_min(g) / 2 pi ~ 1 + c g.

Every worker is bounded in wall-clock time: optimization stages share a per-run budget, and the
feasibility restore stops after ``--restore-timeout`` seconds (180 s), returning the best
strictly feasible point found so far (or the feasible start), so no worker can hang.

Usage:  .venv/bin/python3 scripts/overnight_systolic_discovery.py --workers 7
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
from scipy.optimize import minimize

sys.path.insert(0, str(Path(__file__).resolve().parent))
from discover_extremal_metrics import STAGES, GradFillingProblem, structure  # noqa: E402
from explore_genus2 import EPS_TRI, TWO_PI, build_mesh, heron_area_grad  # noqa: E402
from hunt_counterexample_g2_g3 import AdversarialProblem  # noqa: E402
from linf_multi_point_search import (  # noqa: E402
    boundary_samples, circ_dist, cone_positions, disk_faces, hemisphere_positions,
    surface_muh)

ZETA3 = 1.2020569031595942
FOURTEEN_ZETA3_OVER_PI = 14 * ZETA3 / np.pi * (4 / np.pi)  # mu_H units: 14 zeta(3)/pi * 4/pi


# ---------------------------------------------------------------------------
# Part A: L^inf_n ceilings
# ---------------------------------------------------------------------------


class _TimeUp(Exception):
    pass


def linf_job(n: int, restart: int, cfg: dict) -> dict:
    t0 = time.time()
    anchors = np.arange(n) * TWO_PI / n
    s = max(1, round(cfg["boundary_target"] / (2 * n)))
    ang = boundary_samples(anchors, s)
    M = len(ang)
    R = cfg["rings"]
    faces = disk_faces(M, R)
    start = "hemisphere" if restart % 2 == 0 else "cone"
    if start == "hemisphere":
        pos0 = hemisphere_positions(anchors, ang, R)
    else:
        pos0 = cone_positions(anchors, ang, R, np.full(n, np.pi / 2))
    n_int = 1 + (R - 1) * M
    rng = np.random.default_rng(5000 + 100 * n + restart)
    noise = 0.0 if restart < 2 else float(rng.uniform(0.02, 0.12))
    if noise > 0:
        pos0 = pos0.copy()
        pos0[:n_int] += noise * rng.standard_normal(pos0[:n_int].shape)
    a0 = float(surface_muh(pos0, faces, grad=False)[0])
    fixed = pos0[n_int:]
    deadline = t0 + cfg["linf_timeout"]
    best = {"f": a0, "x": pos0[:n_int].ravel().copy()}

    def f(x):
        pos = np.vstack([x.reshape(-1, n), fixed])
        val, g = surface_muh(pos, faces)
        if val < best["f"]:
            best["f"], best["x"] = float(val), x.copy()
        return val, g[:n_int].ravel()

    def cb(_x):
        if time.time() > deadline:
            raise _TimeUp

    timed_out, nit = False, None
    try:
        res = minimize(f, pos0[:n_int].ravel(), jac=True, method="L-BFGS-B", callback=cb,
                       options={"maxiter": cfg["linf_maxiter"], "ftol": 1e-12, "gtol": 1e-8})
        nit = int(res.nit)
    except _TimeUp:
        timed_out = True
    pos = np.vstack([best["x"].reshape(-1, n), fixed])
    area = float(surface_muh(pos, faces, grad=False)[0])
    print(f"  [A n={n} r={restart} {start}] {a0:.4f} -> {area:.4f} "
          f"({round(time.time() - t0)} s{' TIMEOUT' if timed_out else ''})", flush=True)
    return {"part": "A", "n": n, "m_effective": n, "restart": restart, "start": start,
            "noise": noise, "s": s, "M": M, "R": R, "interior_vertices": n_int,
            "faces": len(faces), "start_area": a0, "min_area": area, "nit": nit,
            "timed_out": timed_out, "seconds": round(time.time() - t0, 1)}


# ---------------------------------------------------------------------------
# Part B: genus 0-3, k = 64
# ---------------------------------------------------------------------------


class WarmProblem(AdversarialProblem):
    """Plain (jittered) hemisphere warm start + subgradient-kicked stages + bounded restore."""

    def hemisphere_profile(self, rng=None, jitter: float = 0.0) -> np.ndarray:
        return GradFillingProblem.hemisphere_profile(self, rng, jitter)

    def feasible_start(self, tol, rng=None, jitter: float = 0.0, **kw):
        return GradFillingProblem.feasible_start(self, tol, rng, jitter, **kw)

    def area(self, x) -> float:
        return float(heron_area_grad(self.lengths(x), self.mesh.face_edges)[0])

    def bounded_restore(self, x, x_safe, tol: float, timeout: float, iters: int = 40):
        """``restore`` with a wall-clock budget; returns the best strictly feasible point found.

        Each bisection keeps its upper end strictly feasible, so stopping early is safe."""
        deadline = time.time() + timeout
        cands = [(x_safe, {"mode": "feasible_start"})]
        timed_out = False

        def bisect(path, lo, hi):
            nonlocal timed_out
            for _ in range(iters):
                if time.time() > deadline:
                    timed_out = True
                    break
                mid = 0.5 * (lo + hi)
                lo, hi = (lo, mid) if self.ok(path(mid), tol) else (mid, hi)
            return hi

        def scale(sc):
            return sc * x

        def blend(t):
            return (1.0 - t) * x + t * x_safe

        if self.ok(x, tol):
            cands.append((x, {"mode": "as_is"}))
            lo = 0.5
            while lo < 1.0 and time.time() < deadline and self.ok(scale(lo), tol):
                lo = 0.5 * (1.0 + lo) if lo > 0.9 else lo * 0.5 + 0.25
            if lo < 1.0:
                sc = bisect(scale, lo, 1.0)
                cands.append((scale(sc), {"mode": "scale", "scale": sc}))
        else:
            sc, step = 1.0, 0.01
            while sc < 8.0 and time.time() < deadline:
                nxt = sc + step
                if self.tri_slack(scale(nxt)) < EPS_TRI - 1e-9:
                    break
                if self.ok(scale(nxt), tol):
                    sc = bisect(scale, sc, nxt)
                    cands.append((scale(sc), {"mode": "scale", "scale": sc}))
                    break
                sc, step = nxt, 2 * step
            if time.time() < deadline:
                t = bisect(blend, 0.0, 1.0)
                cands.append((blend(t), {"mode": "blend_to_start", "t": t}))
        best_x, how = min(cands, key=lambda c: self.area(c[0]))
        return best_x, {**how, "restore_timed_out": timed_out}


def genus_job(genus: int, restart: int, cfg: dict) -> dict:
    t_all = time.time()
    mesh = build_mesh(genus, n_b=cfg["n_boundary"])
    prob = WarmProblem(mesh, cfg["steiner_k"], cfg["certify_k"], cfg["angle_margin"])
    tol = cfg["strict_tol"]
    seed = None if restart == 0 else 33000 + 1000 * genus + restart
    rng = None if seed is None else np.random.default_rng(seed)
    tag = f"B g={genus} r={restart}"

    x0, c0 = prob.feasible_start(tol, rng, jitter=cfg["jitter"])
    start = {"scale_c": c0, "area_over_2pi": prob.area(x0) / TWO_PI}
    print(f"  [{tag} start ] A/2pi={start['area_over_2pi']:.4f}", flush=True)

    deadline = t_all + cfg["genus_stage_budget"]
    x, stages = x0, []
    for w in STAGES:
        remaining = deadline - time.time()
        if remaining <= 0:
            stages.append({"penalty_weight": w, "skipped": "stage budget exhausted"})
            continue
        prob.rounds = max(1, min(25, int(remaining // 60)))
        x, info = prob.run_stage(x, w, cfg["maxiter"], max_cycles=cfg["max_cycles"])
        stages.append(info)
        print(f"  [{tag} w={w:.0e}] A/2pi={info['area'] / TWO_PI:.4f} nit={info['nit']} "
              f"({info['seconds']} s)", flush=True)

    t0 = time.time()
    x_fin, how = prob.bounded_restore(x, x0, tol, cfg["restore_timeout"])
    final = {**how, "seconds": round(time.time() - t0, 1)}
    final.update(prob.certify(x_fin, tol))
    final["structure"] = structure(mesh, prob.lengths(x_fin))
    print(f"  [{tag} final ] A/2pi={final['area_over_2pi']:.4f} strict="
          f"{final['strictly_feasible']} restore={how['mode']}"
          f"{' TIMEOUT' if how['restore_timed_out'] else ''} "
          f"({round(time.time() - t_all)} s)", flush=True)
    return {"part": "B", "genus": genus, "restart": restart, "seed": seed, "mesh": mesh.info,
            "feasible_start": start, "stages": stages, "final": final,
            "final_edge_lengths": prob.lengths(x_fin).tolist(),
            "seconds": round(time.time() - t_all, 1)}


# ---------------------------------------------------------------------------
# Summaries
# ---------------------------------------------------------------------------


def fit_inverse_m(ms, ys):
    A = np.vstack([np.ones(len(ms)), 1.0 / np.asarray(ms, float)]).T
    coef, *_ = np.linalg.lstsq(A, np.asarray(ys, float), rcond=None)
    resid = np.asarray(ys) - A @ coef
    return {"a_limit": float(coef[0]), "b": float(coef[1]),
            "max_abs_residual": float(np.abs(resid).max())}


def fit_inverse_m2(ms, ys):
    A = np.vstack([np.ones(len(ms)), 1.0 / np.asarray(ms, float) ** 2]).T
    coef, *_ = np.linalg.lstsq(A, np.asarray(ys, float), rcond=None)
    resid = np.asarray(ys) - A @ coef
    return {"a_limit": float(coef[0]), "b": float(coef[1]),
            "max_abs_residual": float(np.abs(resid).max())}


def summarize_a(runs):
    out = {}
    for n in sorted({r["n"] for r in runs}):
        mine = [r for r in runs if r["n"] == n]
        areas = sorted(r["min_area"] for r in mine)
        out[str(n)] = {"restarts": len(mine), "ceiling": areas[0],
                       "median": float(np.median(areas)), "spread": areas[-1] - areas[0],
                       "timeouts": sum(r["timed_out"] for r in mine),
                       "M": mine[0]["M"], "R": mine[0]["R"]}
    ms = [int(n) for n in out]
    ys = [out[n]["ceiling"] for n in out]
    fits = {}
    if len(ms) >= 3:
        fits["a_plus_b_over_m_all"] = fit_inverse_m(ms, ys)
        fits["a_plus_b_over_m2_all"] = fit_inverse_m2(ms, ys)
        tail = [(m, y) for m, y in zip(ms, ys) if m >= 7]
        if len(tail) >= 3:
            fits["a_plus_b_over_m_m_ge_7"] = fit_inverse_m(*zip(*tail))
    return {"by_n": out, "fits": fits,
            "targets": {"hemisphere_8": 8.0, "fourteen_zeta3_over_pi_muH": FOURTEEN_ZETA3_OVER_PI}}


def summarize_b(runs):
    out = {}
    for g in sorted({r["genus"] for r in runs}):
        mine = [r for r in runs if r["genus"] == g]
        ok = [r for r in mine if r["final"]["strictly_feasible"]]
        ratios = sorted(r["final"]["area_over_2pi"] for r in ok)
        out[str(g)] = {"restarts": len(mine), "strictly_feasible": len(ok),
                       "best_area_over_2pi": ratios[0] if ok else None,
                       "median_area_over_2pi": float(np.median(ratios)) if ok else None,
                       "ratios": ratios,
                       "restore_timeouts": sum(r["final"]["restore_timed_out"] for r in mine)}
    gs = [int(g) for g in out if out[g]["best_area_over_2pi"] is not None]
    fit = None
    if len(gs) >= 2:
        y = np.array([out[str(g)]["best_area_over_2pi"] for g in gs]) - 1.0
        x = np.array(gs, float)
        c_free, c0 = np.polyfit(x, y + 1.0, 1)  # A/2pi ~ c0 + c g
        c_through = float((x @ y) / (x @ x)) if (x @ x) > 0 else None  # A/2pi ~ 1 + c g
        fit = {"intercept_fixed_1": {"c": c_through,
                                     "max_abs_residual": float(np.abs(y - c_through * x).max())},
               "free_intercept": {"intercept": float(c0), "c": float(c_free)}}
    return {"by_genus": out, "handle_excess_fit": fit}


def main():
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--ns", type=int, nargs="+", default=[3, 5, 7, 9, 11, 13, 15])
    ap.add_argument("--linf-restarts", type=int, default=12)
    ap.add_argument("--boundary-target", type=int, default=96)
    ap.add_argument("--rings", type=int, default=4)
    ap.add_argument("--linf-maxiter", type=int, default=6000)
    ap.add_argument("--linf-timeout", type=float, default=480.0)
    ap.add_argument("--genera", type=int, nargs="+", default=[0, 1, 2, 3])
    ap.add_argument("--genus-restarts", type=int, default=8)
    ap.add_argument("--n-boundary", type=int, default=24)
    ap.add_argument("--maxiter", type=int, default=2500, help="iterations per penalty stage")
    ap.add_argument("--max-cycles", type=int, default=20)
    ap.add_argument("--genus-stage-budget", type=float, default=1500.0)
    ap.add_argument("--restore-timeout", type=float, default=180.0)
    ap.add_argument("--jitter", type=float, default=0.25)
    ap.add_argument("--angle-margin", type=float, default=1e-3)
    ap.add_argument("--strict-tol", type=float, default=1e-10)
    ap.add_argument("--steiner-k", type=int, default=5)
    ap.add_argument("--certify-k", type=int, default=64)
    ap.add_argument("--workers", type=int, default=max(1, (os.cpu_count() or 2) - 1))
    ap.add_argument("--out", default="benchmarks/overnight_systolic_discovery.json")
    args = ap.parse_args()
    cfg = vars(args)

    t0 = time.time()
    jobs = [("B", g, r) for g in sorted(args.genera, reverse=True)
            for r in range(args.genus_restarts)]
    jobs += [("A", n, r) for n in sorted(args.ns, reverse=True)
             for r in range(args.linf_restarts)]
    print(f"{len(jobs)} jobs on {args.workers} workers", flush=True)
    runs_a, runs_b, failures = [], [], []

    def dump(final: bool):
        out = {"description": __doc__.split("\n\n")[0], "partial": not final,
               "config": cfg | {"stages": list(STAGES)},
               "reference": {"two_pi": TWO_PI, "hemisphere_muH": 8.0,
                             "fourteen_zeta3_over_pi_muH": FOURTEEN_ZETA3_OVER_PI},
               "part_a": summarize_a(runs_a) if runs_a else None,
               "part_b": summarize_b(runs_b) if runs_b else None,
               "failures": failures,
               "runs_a": sorted(runs_a, key=lambda r: (r["n"], r["restart"])),
               "runs_b": sorted(runs_b, key=lambda r: (r["genus"], r["restart"])),
               "total_seconds": round(time.time() - t0, 1)}
        Path(args.out).write_text(json.dumps(out, indent=1 if final else None) + "\n")
        return out

    with ProcessPoolExecutor(max_workers=args.workers) as ex:
        futs = {}
        for kind, a, r in jobs:
            fn = genus_job if kind == "B" else linf_job
            futs[ex.submit(fn, a, r, cfg)] = (kind, a, r)
        for fut in as_completed(futs):
            kind, a, r = futs[fut]
            try:
                res = fut.result()
            except Exception as e:  # keep going: one failed job must not lose the night
                failures.append({"part": kind, "arg": a, "restart": r, "error": repr(e)})
                print(f"  [{kind} {a} r={r}] FAILED: {e!r}", flush=True)
                continue
            (runs_b if kind == "B" else runs_a).append(res)
            dump(final=False)
    out = dump(final=True)
    if out["part_a"]:
        for n, v in out["part_a"]["by_n"].items():
            print(f"A n={n}: ceiling {v['ceiling']:.4f} (median {v['median']:.4f})")
        print("A fits:", json.dumps(out["part_a"]["fits"]))
    if out["part_b"]:
        for g, v in out["part_b"]["by_genus"].items():
            print(f"B genus {g}: {v['strictly_feasible']}/{v['restarts']} best "
                  f"{v['best_area_over_2pi']}")
        print("B fit:", json.dumps(out["part_b"]["handle_excess_fit"]))
    print(f"\nSaved {args.out} ({out['total_seconds']} s)")


if __name__ == "__main__":
    main()
