"""Checkpointed marathon: R = 12 L^inf_n ceilings and k = 32 -> k = 64 genus 0-3 areas.

Part A -- 12-ring x ~192-boundary L^inf_n minimal surfaces. For equidistant anchors with
odd n in {3, 5, ..., 21}, minimize the mu_H^2 area (Mathlib units: round hemisphere = 8) of
triangulated disks spanning the exact n-anchor Kuratowski curve gamma_n. The boundary has
M = 2 n round(192 / 2n) vertices (every break of gamma_n is a vertex) and R = 12 rings, so
1 + 11 M interior vertices (2,305 vertices in all for n = 3). Restarts alternate hemisphere
and cone starts; restarts >= 2 add Gaussian noise to interior vertices. The area is the
vectorized ``fast_linf_area.surface_muh_fast`` (equal to ``surface_muh`` to ~1e-13); the
final area is re-evaluated with the reference ``surface_muh``. Each value is an UPPER bound
("ceiling") on the minimal filling area of gamma_n.

Part B -- k = 32 training, k = 64 certification. Genus 0, 1, 2 start from the best strictly
feasible N_b = 24 metric of ``extremal_bound_discovery.json`` after the exact 1-to-4 midpoint
subdivision (N_b = 48, same metric space, same area). Genus 3 starts from the best certified
N_b = 24 metric of ``overnight_systolic_discovery.json`` (no subdivision). Trajectory 0 is
the exact start; trajectories 1-3 add a small discrete conformal jitter. Each trajectory runs
the exact-subgradient engine on the k = 32 Steiner graph (triangle barrier 1e-2 / 16) at
penalty weights 1e3 then 1e4 until its optimization deadline, a bounded feasibility restore,
and a k = 64 certification session at tolerance 1e-10 (candidates in increasing area order).

Stability (8 GB machine): single-threaded BLAS, at most MAX_WORKERS = 3 processes, at most
one Part B process at a time (so one k = 64 graph at a time), and the k = 32 training graphs
are replaced by the memory-lean builder before certification. Every job runs in its own
process under a hard wall-clock cap (2,400 s Part A, 3,600 s Part B); a job still alive at
its cap is killed and recorded. Every finished job is appended to
``benchmarks/marathon_24h_discovery.jsonl`` immediately (flush + fsync), and a restart of
the script skips the jobs already recorded there.

Steiner certification is numerical evidence of feasibility, not a proof.

Usage:  .venv/bin/python3 scripts/marathon_24h_systolic_engine.py
        .venv/bin/python3 scripts/marathon_24h_systolic_engine.py --summarize-only
"""

from __future__ import annotations

import os

for _var in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS",
             "VECLIB_MAXIMUM_THREADS", "NUMEXPR_NUM_THREADS"):
    os.environ[_var] = "1"

import argparse  # noqa: E402
import gc  # noqa: E402
import json  # noqa: E402
import multiprocessing as mp  # noqa: E402
import resource  # noqa: E402
import subprocess  # noqa: E402
import sys  # noqa: E402
import time  # noqa: E402
import traceback  # noqa: E402
from datetime import datetime, timezone  # noqa: E402
from pathlib import Path  # noqa: E402

import numpy as np  # noqa: E402

sys.path.insert(0, str(Path(__file__).resolve().parent))

MAX_WORKERS = 3
MAX_B_CONCURRENT = 1
CAP_A = 2400.0
CAP_B = 3600.0
NS = (3, 5, 7, 9, 11, 13, 15, 17, 19, 21)
A_RESTARTS = 4
GENERA = (0, 1, 2, 3)
B_TRAJECTORIES = 4
TWO_PI = 2 * np.pi
JSONL = Path("benchmarks/marathon_24h_discovery.jsonl")
SUMMARY = Path("benchmarks/marathon_24h_summary.json")
GENUS3_SOURCE = Path("benchmarks/overnight_systolic_discovery.json")

CFG = {
    "boundary_target": 192, "rings": 12, "linf_maxiter": 1_000_000,
    "a_margin_s": 90.0,
    "steiner_k": 32, "certify_k": 64, "barrier_weight": 1e-2 / 16, "angle_margin": 1e-3,
    "strict_tol": 1e-10, "stages": [1e3, 1e4], "kick_steps": 30, "max_cycles": 40,
    "restore_timeout": 240.0, "cert_timeout": 480.0, "b_reserve_s": 900.0,
    "jitters": [0.0, 0.002, 0.006, 0.012],
}


def now() -> str:
    return datetime.now(timezone.utc).isoformat(timespec="seconds")


def rss_mb() -> float:
    return resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 2**20


# ---------------------------------------------------------------------------
# Part A
# ---------------------------------------------------------------------------


class _TimeUp(Exception):
    pass


def linf_job(n: int, restart: int, cfg: dict) -> dict:
    from scipy.optimize import minimize

    from fast_linf_area import surface_muh_fast
    from linf_multi_point_search import (boundary_samples, cone_positions, disk_faces,
                                         hemisphere_positions, surface_muh)
    t0 = time.time()
    anchors = np.arange(n) * TWO_PI / n
    s = max(1, round(cfg["boundary_target"] / (2 * n)))
    ang = boundary_samples(anchors, s)
    M, R = len(ang), cfg["rings"]
    faces = disk_faces(M, R)
    start = "hemisphere" if restart % 2 == 0 else "cone"
    if start == "hemisphere":
        pos0 = hemisphere_positions(anchors, ang, R)
    else:
        pos0 = cone_positions(anchors, ang, R, np.full(n, np.pi / 2))
    n_int = 1 + (R - 1) * M
    rng = np.random.default_rng(24000 + 100 * n + restart)
    noise = 0.0 if restart < 2 else float(rng.uniform(0.02, 0.12))
    if noise > 0:
        pos0 = pos0.copy()
        pos0[:n_int] += noise * rng.standard_normal(pos0[:n_int].shape)
    a0 = float(surface_muh_fast(pos0, faces, grad=False)[0])
    fixed = pos0[n_int:]
    deadline = t0 + cfg["cap_a"] - cfg["a_margin_s"]
    best = {"f": a0, "x": pos0[:n_int].ravel().copy()}
    nfev = 0

    def f(x):
        nonlocal nfev
        if time.time() > deadline:
            raise _TimeUp
        nfev += 1
        pos = np.vstack([x.reshape(-1, n), fixed])
        val, g = surface_muh_fast(pos, faces)
        if val < best["f"]:
            best["f"], best["x"] = float(val), x.copy()
        return val, g[:n_int].ravel()

    timed_out, nit, cycles, msg = False, 0, 0, ""
    x, f_prev = pos0[:n_int].ravel(), a0
    try:
        while time.time() < deadline:  # fresh L-BFGS-B memory per cycle
            res = minimize(f, x, jac=True, method="L-BFGS-B",
                           options={"maxiter": cfg["linf_maxiter"], "maxfun": 10**7,
                                    "ftol": 1e-14, "gtol": 1e-9, "maxcor": 30})
            cycles += 1
            nit += int(res.nit)
            msg = str(res.message)
            x = best["x"].copy()
            if (f_prev - best["f"]) / max(1.0, abs(f_prev)) < 1e-10:
                break
            f_prev = best["f"]
    except _TimeUp:
        timed_out = True
    pos = np.vstack([best["x"].reshape(-1, n), fixed])
    area_fast = float(surface_muh_fast(pos, faces, grad=False)[0])
    area_ref = float(surface_muh(pos, faces, grad=False)[0])
    return {"part": "A", "n": n, "restart": restart, "start": start, "noise": noise,
            "s": s, "M": M, "R": R, "interior_vertices": n_int,
            "vertices": n_int + M, "faces": len(faces), "start_area": a0,
            "min_area": area_ref, "min_area_fast": area_fast,
            "fast_vs_reference_abs_diff": abs(area_ref - area_fast),
            "nit": nit, "nfev": nfev, "lbfgsb_cycles": cycles, "message": msg,
            "timed_out": timed_out, "max_rss_mb": round(rss_mb(), 1),
            "seconds": round(time.time() - t0, 1)}


# ---------------------------------------------------------------------------
# Part B
# ---------------------------------------------------------------------------


def make_b_problem(genus: int, cfg: dict):
    import discover_extremal_metrics as dem
    import midpoint_subdivision_sprint as mss
    from explore_genus2 import build_mesh
    dem.BARRIER = cfg["barrier_weight"]
    k = cfg["steiner_k"]
    pcfg = {"steiner_k": k, "angle_margin": cfg["angle_margin"],
            "barrier_weight": cfg["barrier_weight"]}
    if genus <= 2:
        prob, raw = mss.make_problem(genus, pcfg)
        raw["source"] = str(mss.SOURCE) + " (N_b = 24, k = 48), 1-to-4 midpoint subdivision"
    else:
        runs = json.loads(GENUS3_SOURCE.read_text())["runs_b"]
        ok = [r for r in runs if r["genus"] == genus and r["final"]["strictly_feasible"]
              and r.get("final_edge_lengths")]
        src = min(ok, key=lambda r: r["final"]["area_over_2pi"])
        mesh = build_mesh(genus, n_b=24)
        ell = np.array(src["final_edge_lengths"])
        assert len(ell) == len(mesh.edges)
        prob = mss.SubdivisionProblem(mesh, k, k, cfg["angle_margin"])
        prob.x_sub = ell[prob.free]
        area = mss.heron(ell, mesh.face_edges)
        raw = {"source": f"{GENUS3_SOURCE} runs_b restart {src['restart']} "
                         f"(N_b = 24, k = 64), no subdivision",
               "coarse_restart": src["restart"], "coarse_area_over_2pi": area / TWO_PI,
               "refined_area_over_2pi": prob.area(prob.x_sub) / TWO_PI,
               "refined_mesh": mesh.info}
    # memory: the stock k-graph used by the cheap checks -> memory-lean builder (same
    # distances); the gradient graph ``gpd`` is kept until the optimization ends
    prob.pd = mss.LeanPathDistance(prob.mesh, k)
    gc.collect()
    return prob, raw


def install_deadline(prob):
    """Wrap ``objective_grad`` so that it raises ``_TimeUp`` after ``prob._deadline`` and
    records the best objective value seen at the current weight."""
    inner = prob.objective_grad

    def wrapped(x, weight):
        if time.time() > prob._deadline:
            raise _TimeUp
        val, g = inner(x, weight)
        if val < prob._best[0]:
            prob._best = (float(val), np.array(x, copy=True))
        return val, g

    prob.objective_grad = wrapped
    prob._deadline = float("inf")
    prob._best = (float("inf"), None)


def genus_job(genus: int, traj: int, cfg: dict) -> dict:
    import midpoint_subdivision_sprint as mss
    from overnight_systolic_discovery import WarmProblem as WarmRestore
    t_all = time.time()
    hard_end = t_all + cfg["cap_b"]
    prob, raw = make_b_problem(genus, cfg)
    build_s = round(time.time() - t_all, 1)
    tol = cfg["strict_tol"]
    seed = 32000 + 1000 * genus + traj
    amp = cfg["jitters"][traj % len(cfg["jitters"])]
    rng = None if amp == 0.0 else np.random.default_rng(seed)
    start_note = None
    try:
        x0, c0 = prob.feasible_start(tol, rng, jitter=amp)
    except RuntimeError as e:  # jitter too large for a feasible scale: exact start
        start_note = f"jitter {amp} failed ({e}); exact start used"
        x0, c0 = prob.feasible_start(tol, None, jitter=0.0)
    start = {"jitter": amp, "fast_scale_c": c0, "area_over_2pi": prob.area(x0) / TWO_PI,
             "note": start_note, "seconds": round(time.time() - t_all, 1)}

    install_deadline(prob)
    opt_end = hard_end - cfg["b_reserve_s"]
    prob.kick_steps = cfg["kick_steps"]
    prob.rounds = 10**6  # stop on progress / deadline only
    x, stages = x0, []
    stage_list = cfg["stages"]
    for i, w in enumerate(stage_list):
        remaining = opt_end - time.time()
        if remaining <= 0:
            stages.append({"penalty_weight": w, "skipped": "optimization budget exhausted"})
            continue
        prob._deadline = time.time() + remaining / (len(stage_list) - i)
        prob._best = (float("inf"), None)
        t0 = time.time()
        timed_out = False
        try:
            x_new, info = prob.run_stage(x, w, 10**6, max_cycles=cfg["max_cycles"])
        except _TimeUp:
            timed_out = True
            x_new = prob._best[1] if prob._best[1] is not None else x
            info = {"penalty_weight": w, "best_objective": prob._best[0]}
        prob._deadline = float("inf")
        x = x_new
        info.update({"timed_out": timed_out, "seconds": round(time.time() - t0, 1),
                     "area_over_2pi": prob.area(x) / TWO_PI})
        stages.append({k: v for k, v in info.items()
                       if isinstance(v, (int, float, str, bool, type(None)))})

    t0 = time.time()
    prob._fast = True  # bounded restore on the edge + k = 32 graphs only
    try:
        restore_budget = min(cfg["restore_timeout"], max(30.0, hard_end - time.time() - 660))
        x_fin, how = WarmRestore.bounded_restore(prob, x, x0, tol, restore_budget)
    finally:
        prob._fast = False
    restore = {**{k: v for k, v in how.items() if not isinstance(v, np.ndarray)},
               "seconds": round(time.time() - t0, 1),
               "area_over_2pi": prob.area(x_fin) / TWO_PI}
    # free the k = 32 gradient graph before the k = 64 graph is built
    prob.gpd = None
    gc.collect()
    cert_timeout = max(60.0, min(cfg["cert_timeout"], hard_end - time.time() - 150))
    xc, name, c, final, sess = prob.certification_session(
        [("optimized", x_fin), ("start", x0)], tol, cfg["certify_k"], cert_timeout)
    if xc is None:
        final = {"strictly_feasible": False, "certified": False, "area_over_2pi": None}
    final = {k: (float(v) if isinstance(v, np.floating) else v) for k, v in final.items()
             if not isinstance(v, np.ndarray)}
    final.update({"certified_candidate": name, "cert_scale": c,
                  "certify_k": cfg["certify_k"], "session": sess})
    return {"part": "B", "genus": genus, "trajectory": traj, "seed": seed, "warm": raw,
            "mesh": prob.mesh.info, "build_seconds": build_s, "feasible_start": start,
            "stages": stages, "restore": restore, "final": final,
            "final_edge_lengths": None if xc is None else prob.lengths(xc).tolist(),
            "max_rss_mb": round(rss_mb(), 1), "seconds": round(time.time() - t_all, 1)}


# ---------------------------------------------------------------------------
# Process-per-job runner with hard caps
# ---------------------------------------------------------------------------


def _child(kind: str, a: int, r: int, cfg: dict, out_path: str) -> None:
    try:
        res = (linf_job if kind == "A" else genus_job)(a, r, cfg)
        res["status"] = "ok"
    except Exception as e:  # recorded, never fatal for the campaign
        res = {"part": kind, ("n" if kind == "A" else "genus"): a,
               ("restart" if kind == "A" else "trajectory"): r, "status": "error",
               "error": repr(e), "traceback": traceback.format_exc()[-2000:]}
    Path(out_path).write_text(json.dumps(res, default=float))


def job_key(rec: dict) -> tuple:
    if rec["part"] == "A":
        return ("A", rec["n"], rec["restart"])
    return ("B", rec["genus"], rec["trajectory"])


def append_record(rec: dict) -> None:
    with JSONL.open("a") as fh:
        fh.write(json.dumps(rec, default=float) + "\n")
        fh.flush()
        os.fsync(fh.fileno())
    gc.collect()


def load_records() -> list[dict]:
    if not JSONL.exists():
        return []
    out = []
    for line in JSONL.read_text().splitlines():
        if line.strip():
            try:
                out.append(json.loads(line))
            except json.JSONDecodeError:
                pass
    return out


def tree_rss_mb(pids: list[int]) -> float:
    if not pids:
        return 0.0
    try:
        txt = subprocess.run(["ps", "-o", "rss=", "-p", ",".join(map(str, pids))],
                             capture_output=True, text=True, timeout=10).stdout
        return sum(int(t) for t in txt.split()) / 1024
    except Exception:
        return float("nan")


def log(msg: str) -> None:
    print(f"[{now()}] {msg}", flush=True)


def run_campaign(cfg: dict, tmpdir: Path, rerun_killed: bool = False,
                 dry_run: bool = False) -> None:
    cfg = cfg | {"cap_a": CAP_A, "cap_b": CAP_B}
    recs = [r for r in load_records() if r.get("part") in ("A", "B")]
    done = {job_key(r) for r in recs}
    if rerun_killed:  # retry every job whose only outcomes so far are kills / crashes
        ok = {job_key(r) for r in recs if r.get("status") == "ok"}
        done = ok
    jobs_a = [("A", n, r) for r in range(A_RESTARTS) for n in sorted(NS, reverse=True)]
    jobs_b = [("B", g, t) for t in range(B_TRAJECTORIES) for g in GENERA]
    jobs_a = [j for j in jobs_a if j not in done]
    jobs_b = [j for j in jobs_b if j not in done]
    attempt = {}
    for r in recs:
        attempt[job_key(r)] = attempt.get(job_key(r), 0) + 1
    log(f"{len(jobs_a)} Part A + {len(jobs_b)} Part B jobs pending "
        f"({len(done)} already recorded); MAX_WORKERS={MAX_WORKERS} "
        f"caps A={CAP_A:.0f}s B={CAP_B:.0f}s B reserve={cfg['b_reserve_s']:.0f}s")
    if dry_run:
        log(f"pending: {jobs_a + jobs_b}")
        return
    ctx = mp.get_context("spawn")
    running: dict[tuple, tuple] = {}  # key -> (process, start, cap, out_path)
    peak_rss = 0.0
    tmpdir.mkdir(parents=True, exist_ok=True)
    while jobs_a or jobs_b or running:
        # launch
        n_b_running = sum(1 for k in running if k[0] == "B")
        while len(running) < MAX_WORKERS:
            if jobs_b and n_b_running < MAX_B_CONCURRENT:
                job = jobs_b.pop(0)
                n_b_running += 1
            elif jobs_a:
                job = jobs_a.pop(0)
            else:
                break
            kind, a, r = job
            out_path = tmpdir / f"{kind}_{a}_{r}.json"
            out_path.unlink(missing_ok=True)
            p = ctx.Process(target=_child, args=(kind, a, r, cfg, str(out_path)), daemon=True)
            p.start()
            cap = CAP_A if kind == "A" else CAP_B
            running[job] = (p, time.monotonic(), cap, out_path)
            log(f"start {job} pid={p.pid} cap={cap:.0f}s")
        time.sleep(5)
        pids = [v[0].pid for v in running.values() if v[0].is_alive()]
        cur = tree_rss_mb(pids)
        if cur == cur:
            peak_rss = max(peak_rss, cur)
        # reap / enforce caps
        for job, (p, t0, cap, out_path) in list(running.items()):
            elapsed = time.monotonic() - t0  # excludes host sleep on macOS
            if p.is_alive() and elapsed <= cap:
                continue
            kind, a, r = job
            if p.is_alive():
                p.terminate()
                p.join(10)
                if p.is_alive():
                    p.kill()
                    p.join(5)
                rec = {"part": kind, ("n" if kind == "A" else "genus"): a,
                       ("restart" if kind == "A" else "trajectory"): r,
                       "status": "killed_at_cap", "seconds": round(elapsed, 1)}
            else:
                p.join()
                if out_path.exists():
                    rec = json.loads(out_path.read_text())
                    out_path.unlink(missing_ok=True)
                else:
                    rec = {"part": kind, ("n" if kind == "A" else "genus"): a,
                           ("restart" if kind == "A" else "trajectory"): r,
                           "status": "crashed", "exitcode": p.exitcode,
                           "seconds": round(elapsed, 1)}
            rec["finished_utc"] = now()
            rec["attempt"] = attempt.get(job, 0) + 1
            rec["cap_s"] = cap
            rec["system_peak_rss_mb_so_far"] = round(peak_rss, 1)
            append_record(rec)
            del running[job]
            log(f"done  {job} status={rec['status']} {describe(rec)} "
                f"({elapsed:.0f}s, peak tree RSS {peak_rss:.0f} MB)")
    log(f"campaign finished; peak tree RSS {peak_rss:.0f} MB")


def describe(rec: dict) -> str:
    if rec.get("status") != "ok":
        return rec.get("error", "")[:120]
    if rec["part"] == "A":
        return (f"n={rec['n']} M={rec['M']} area {rec['start_area']:.4f} -> "
                f"{rec['min_area']:.4f}{' TIMEOUT' if rec['timed_out'] else ''}")
    f = rec["final"]
    a = f.get("area_over_2pi")
    return (f"g={rec['genus']} start {rec['feasible_start']['area_over_2pi']:.5f} -> "
            f"k64 {f.get('certified_candidate')} A/2pi="
            f"{None if a is None else round(a, 5)} strict={f.get('strictly_feasible')}")


# ---------------------------------------------------------------------------
# Summary
# ---------------------------------------------------------------------------


def fit(ms, ys, power: int = 1) -> dict:
    A = np.vstack([np.ones(len(ms)), 1.0 / np.asarray(ms, float) ** power]).T
    coef, *_ = np.linalg.lstsq(A, np.asarray(ys, float), rcond=None)
    resid = np.asarray(ys) - A @ coef
    return {"a_limit": float(coef[0]), "b": float(coef[1]),
            "max_abs_residual": float(np.abs(resid).max()), "points": len(ms)}


def latest_per_job(records: list[dict]) -> list[dict]:
    """One record per job key: the last ok record if any, else the last record."""
    best: dict[tuple, dict] = {}
    for r in records:
        if r.get("part") not in ("A", "B"):
            continue
        k = job_key(r)
        if k not in best or r.get("status") == "ok" or best[k].get("status") != "ok":
            best[k] = r
    return list(best.values())


def summarize(all_records: list[dict]) -> dict:
    records = latest_per_job(all_records)
    a_ok = [r for r in records if r.get("part") == "A" and r.get("status") == "ok"]
    b_all = [r for r in records if r.get("part") == "B"]
    by_n = {}
    for n in sorted({r["n"] for r in a_ok}):
        mine = [r for r in a_ok if r["n"] == n]
        areas = sorted(r["min_area"] for r in mine)
        by_n[str(n)] = {"restarts": len(mine), "ceiling": areas[0],
                        "median": float(np.median(areas)), "spread": areas[-1] - areas[0],
                        "timeouts": sum(r["timed_out"] for r in mine),
                        "M": mine[0]["M"], "R": mine[0]["R"],
                        "vertices": mine[0]["vertices"],
                        "max_fast_vs_reference_abs_diff":
                            max(r["fast_vs_reference_abs_diff"] for r in mine)}
    ms = [int(n) for n in by_n]
    ys = [by_n[n]["ceiling"] for n in by_n]
    fits = {}
    if len(ms) >= 3:
        fits["a_plus_b_over_n_all"] = fit(ms, ys, 1)
        fits["a_plus_b_over_n2_all"] = fit(ms, ys, 2)
        tail = [(m, y) for m, y in zip(ms, ys) if m >= 7]
        if len(tail) >= 3:
            fits["a_plus_b_over_n_n_ge_7"] = fit(*zip(*tail), 1)
        tail = [(m, y) for m, y in zip(ms, ys) if m >= 11]
        if len(tail) >= 3:
            fits["a_plus_b_over_n_n_ge_11"] = fit(*zip(*tail), 1)
    by_g = {}
    for g in sorted({r["genus"] for r in b_all}):
        mine = [r for r in b_all if r["genus"] == g]
        okr = [r for r in mine if r.get("status") == "ok"
               and r["final"].get("strictly_feasible")]
        a = sorted(r["final"]["area_over_2pi"] for r in okr)
        warm = next((r["warm"] for r in mine if r.get("status") == "ok"), {})
        by_g[str(g)] = {
            "trajectories": len(mine),
            "status_counts": {s: sum(r.get("status") == s for r in mine)
                              for s in sorted({r.get("status") for r in mine})},
            "strictly_feasible_k64": len(okr),
            "best_area_over_2pi": a[0] if a else None,
            "median_area_over_2pi": float(np.median(a)) if a else None,
            "areas_over_2pi": a,
            "source_area_over_2pi": warm.get("coarse_area_over_2pi"),
            "source": warm.get("source"),
            "n_boundary": (warm.get("refined_mesh") or {}).get("n_boundary"),
            "certified_from_start_fallback": sum(
                r["final"].get("certified_candidate") == "start" for r in okr),
            "best_below_1_005": bool(a and a[0] < 1.005),
        }
    gs = [int(g) for g in by_g if by_g[g]["best_area_over_2pi"] is not None]
    handle = None
    if len(gs) >= 2:
        x = np.array(gs, float)
        y = np.array([by_g[str(g)]["best_area_over_2pi"] for g in gs])
        c_free, c0 = np.polyfit(x, y, 1)
        excess = {str(g): by_g[str(g)]["best_area_over_2pi"] - (
            by_g["0"]["best_area_over_2pi"] if "0" in by_g and
            by_g["0"]["best_area_over_2pi"] is not None else 1.0) for g in gs}
        handle = {"free_intercept": {"intercept": float(c0), "slope_per_handle": float(c_free)},
                  "excess_over_genus0": excess,
                  "note": "g = 3 uses N_b = 24 (no subdivision); g = 0-2 use N_b = 48"}
    rss = [r.get("max_rss_mb") for r in all_records if r.get("max_rss_mb")]
    sys_peak = [r.get("system_peak_rss_mb_so_far") for r in all_records
                if r.get("system_peak_rss_mb_so_far")]
    return {
        "description": __doc__.split("\n\n")[0],
        "generated_utc": now(),
        "config": CFG | {"max_workers": MAX_WORKERS, "max_b_concurrent": MAX_B_CONCURRENT,
                         "cap_a_s": CAP_A, "cap_b_s": CAP_B, "ns": list(NS),
                         "a_restarts": A_RESTARTS, "genera": list(GENERA),
                         "b_trajectories": B_TRAJECTORIES},
        "reference": {
            "hemisphere_muH": 8.0,
            "previous_linf_nb128_r8": {"3": 5.9970, "5": 6.8204, "7": 7.1822, "9": 7.3865,
                                       "11": 7.5178, "13": 7.6106, "15": 7.6788},
            "previous_linf_fit_a_plus_b_over_n": 8.0905,
            "previous_best_nb48_k64": {"0": 1.0139, "1": 1.0459, "2": 1.0959},
            "previous_best_nb24_k64_genus3": 1.2562,
        },
        "part_a_linf": {"by_n": by_n, "fits": fits,
                        "jobs": sum(r.get("part") == "A" for r in records),
                        "ok": len(a_ok)},
        "part_b_genus": {"by_genus": by_g, "handle_excess": handle},
        "jobs_total": len(records),
        "status_counts": {s: sum(r.get("status") == s for r in records)
                          for s in sorted({str(r.get("status")) for r in records})},
        "max_job_rss_mb": max(rss) if rss else None,
        "peak_process_tree_rss_mb": max(sys_peak) if sys_peak else None,
        "total_job_seconds": round(sum(r.get("seconds", 0) for r in all_records), 1),
        "attempts_total": len(all_records),
        "jobs_recovered_by_rerun": sum(r.get("status") == "ok" and r.get("attempt", 1) > 1
                                       for r in records),
    }


def main():
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--summarize-only", action="store_true")
    ap.add_argument("--tmpdir", default="benchmarks/.marathon_tmp")
    ap.add_argument("--smoke", action="store_true",
                    help="tiny test: n = 3, genus 0, short caps, scratch output paths")
    ap.add_argument("--smoke-dir", default="benchmarks/.marathon_smoke")
    ap.add_argument("--rerun-killed", action="store_true",
                    help="retry jobs with no ok record (killed_at_cap / crashed / error)")
    ap.add_argument("--cap-a", type=float, help="override the Part A wall-clock cap (s)")
    ap.add_argument("--cap-b", type=float, help="override the Part B wall-clock cap (s)")
    ap.add_argument("--b-reserve", type=float,
                    help="override the Part B restore + certification reserve (s)")
    ap.add_argument("--dry-run", action="store_true", help="list pending jobs and exit")
    args = ap.parse_args()
    global CAP_A, CAP_B
    if args.cap_a:
        CAP_A = args.cap_a
    if args.cap_b:
        CAP_B = args.cap_b
    if args.b_reserve:
        CFG["b_reserve_s"] = args.b_reserve
    if args.smoke:
        global NS, A_RESTARTS, GENERA, B_TRAJECTORIES, JSONL, SUMMARY
        NS, A_RESTARTS, GENERA, B_TRAJECTORIES = (3, 21), 1, (0, 3), 1
        CAP_A, CAP_B = 240.0, 900.0
        CFG.update({"b_reserve_s": 600.0, "a_margin_s": 30.0})
        Path(args.smoke_dir).mkdir(parents=True, exist_ok=True)
        JSONL = Path(args.smoke_dir) / "smoke.jsonl"
        SUMMARY = Path(args.smoke_dir) / "smoke_summary.json"
        args.tmpdir = str(Path(args.smoke_dir) / "tmp")
    if args.dry_run:
        run_campaign(CFG, Path(args.tmpdir), args.rerun_killed, dry_run=True)
        return
    if not args.summarize_only:
        run_campaign(CFG, Path(args.tmpdir), args.rerun_killed)
    out = summarize(load_records())
    SUMMARY.write_text(json.dumps(out, indent=1) + "\n")
    log(f"wrote {SUMMARY}")
    for n, v in out["part_a_linf"]["by_n"].items():
        log(f"A n={n}: ceiling {v['ceiling']:.4f} median {v['median']:.4f} M={v['M']}")
    log("A fits: " + json.dumps(out["part_a_linf"]["fits"]))
    for g, v in out["part_b_genus"]["by_genus"].items():
        log(f"B g={g}: best {v['best_area_over_2pi']} ({v['strictly_feasible_k64']}/"
            f"{v['trajectories']} strict)")


if __name__ == "__main__":
    main()
