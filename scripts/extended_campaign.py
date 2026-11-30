"""Extended campaign: rectifiable LP, finer genus 3, genus 4, L^inf_n sweep, genus-0 push, hunt.

Three stages, each run separately (never alongside a Lean build):

``--stage lp``     Task 1. Pair-calibration LP of ``discover_extremal_bound.projection_bound``
                   (the "rectifiable" bound: 2-rectifiable fillings) for n = 3, 5, 7, 9, 11
                   with many more cutting-plane rounds, under a deadline that keeps the best
                   certified-so-far value. n = 3 is a sanity check (expected 16 pi^2 / 27).
``--stage genus``  Task 2. Genus 3 at N_b = 48: exact 1-to-4 midpoint subdivision of the best
                   marathon genus-3 metric (N_b = 24). Task 3. Genus 4 at N_b = 24 from the
                   hemisphere profile (first genus-4 data).
``--stage long``   Task 4. L^inf_n ceilings, n in {13, 17, 21, 25, 29}, R = 16 rings,
                   ~256 boundary points, 4 restarts. Task 5. Genus 0 at N_b = 96 (subdivision of
                   the best marathon genus-0 metric) if a memory probe shows the k = 64 graph
                   fits, else long-budget N_b = 48 runs. Task 6. Adversarial neck / collar /
                   shortcut starts for genus 2 and 3 at N_b = 48.

The genus pipeline is the marathon's (``marathon_24h_systolic_engine.genus_job``: k = 32
training, bounded restore, k = 64 certification at tolerance 1e-10) with a different start.
The runner is the marathon's design: one process per job, hard caps measured on the
monotonic clock (host sleep does not count), at most 3 processes and one genus process at a
time, records appended to ``benchmarks/extended_<stage>.jsonl`` with fsync, resumable.

Ceilings are upper bounds; Steiner certification is numerical evidence, not a proof.
"""

from __future__ import annotations

import os

for _var in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS",
             "VECLIB_MAXIMUM_THREADS", "NUMEXPR_NUM_THREADS"):
    os.environ[_var] = "1"

import argparse  # noqa: E402
import gc  # noqa: E402
import itertools  # noqa: E402
import json  # noqa: E402
import multiprocessing as mp  # noqa: E402
import sys  # noqa: E402
import time  # noqa: E402
import traceback  # noqa: E402
import types  # noqa: E402
from pathlib import Path  # noqa: E402

import numpy as np  # noqa: E402

sys.path.insert(0, str(Path(__file__).resolve().parent))

import marathon_24h_systolic_engine as me  # noqa: E402

TWO_PI = 2 * np.pi
MAX_WORKERS = 3
MAX_HEAVY = 1  # genus jobs and the memory probe hold a k = 64 graph at some point
MARATHON = Path("benchmarks/marathon_24h_discovery.jsonl")
FAMILIES = ("neck", "collar", "shortcut")
PROBE_LIMIT_MB = 3000.0

BASE = me.CFG | {"steiner_k": 32, "certify_k": 64, "barrier_weight": 1e-2 / 16,
                 "b_reserve_s": 1500.0, "jitters": [0.0, 0.002, 0.006, 0.012]}

STAGES = {
    "lp": {"caps": {"LP": 5 * 3600.0},
           "cfg": {"lp_rounds": 300, "lp_starts": 24, "lp_margin_s": 300.0}},
    "genus": {"caps": {"G3F": 9000.0, "G4": 7200.0}, "cfg": {}},
    "long": {"caps": {"PROBE": 1500.0, "G0": 10800.0, "ADV": 7200.0, "LINF": 10800.0},
             "cfg": {"boundary_target": 256, "rings": 16, "a_margin_s": 150.0}},
}
HEAVY = {"G3F", "G4", "G0", "ADV", "PROBE"}


def stage_jobs(stage: str) -> list[tuple]:
    if stage == "lp":
        return [("LP", n, 0) for n in (5, 7, 9, 11, 3)]
    if stage == "genus":
        return [("G3F", 3, t) for t in range(4)] + [("G4", 4, t) for t in range(4)]
    jobs = [("PROBE", 0, 0)] + [("G0", 0, t) for t in range(4)]
    jobs += [("ADV", 10 * g + f, 0) for g in (2, 3) for f in range(3)]
    jobs += [("LINF", n, r) for r in range(4) for n in (29, 25, 21, 17, 13)]
    return jobs


# ---------------------------------------------------------------------------
# Task 1: deadline-aware pair-calibration LP (same algorithm as projection_bound)
# ---------------------------------------------------------------------------


def lp_job(n: int, cfg: dict) -> dict:
    from scipy.optimize import linprog, minimize

    from discover_extremal_bound import circ, plane_from, pluecker_abs, violation_ratio
    import discover_extremal_bound as deb
    t0 = time.time()
    deadline = t0 + cfg["cap"] - cfg["lp_margin_s"]
    rng = np.random.default_rng(700 + n)
    anchors = TWO_PI * np.arange(n) / n
    pairs, areas = [], []
    for i, j in itertools.combinations(range(n), 2):
        phi = circ(anchors[i], anchors[j])
        if 1e-9 < phi < np.pi - 1e-9:
            pairs.append((i, j))
            areas.append(2 * phi * (np.pi - phi))
    pairs, areas = np.array(pairs), np.array(areas)
    cuts = []

    def add_cut(v):
        a, b = plane_from(v, n)
        cuts.append(pluecker_abs(a, b, pairs) * deb.ball_area(a, b) / 4.0)

    for i, j in itertools.combinations(range(n), 2):
        v = np.zeros(2 * n)
        v[i], v[n + j] = 1.0, 1.0
        add_cut(v)
    add_cut(np.r_[np.ones(n), np.arange(n) - (n - 1) / 2])
    for _ in range(4 * n):
        add_cut(rng.standard_normal(2 * n))
    history, worst = [], []
    best_valid = {"bound": 0.0}
    starts = cfg["lp_starts"]
    timed_out = False
    for rnd in range(cfg["lp_rounds"]):
        res = linprog(-areas, A_ub=np.array(cuts), b_ub=np.ones(len(cuts)),
                      bounds=[(0, None)] * len(pairs), method="highs")
        w = res.x
        best_r, best_v = -np.inf, None
        pool = rng.standard_normal((40 * starts, 2 * n))
        scores = np.array([violation_ratio(v, w, pairs, n) for v in pool])
        cands = list(pool[np.argsort(-scores)[:starts]]) + worst[-4:]
        for v0 in cands:
            if time.time() > deadline:
                timed_out = True
                break
            r = minimize(lambda v: -violation_ratio(v, w, pairs, n), v0, method="Nelder-Mead",
                         options={"maxiter": 200 * n, "xatol": 1e-9, "fatol": 1e-12,
                                  "adaptive": True})
            if -r.fun > best_r:
                best_r, best_v = -r.fun, r.x
        lp_value = float(-res.fun)
        if not timed_out:  # a full search round: the scaled value is a valid estimate
            bound = lp_value / max(1.0, best_r)
            if bound > best_valid["bound"]:
                best_valid = {"bound": bound, "round": rnd, "lp_value": lp_value,
                              "max_ratio": best_r, "weights": w.tolist()}
        history.append({"round": rnd, "lp_value": lp_value, "max_ratio": best_r})
        if timed_out or best_r <= 1 + 1e-7:
            break
        add_cut(best_v)
        worst.append(best_v)
    return {"kind": "LP", "a": n, "r": 0, "n": n, "pairs": len(pairs),
            "unconditional_max_pair": float(areas.max()),
            "rectifiable_bound": best_valid["bound"], "best": best_valid,
            "converged": bool(history and history[-1]["max_ratio"] <= 1 + 1e-7),
            "timed_out": timed_out, "rounds": len(history), "cuts": len(cuts),
            "history": history, "pair_list": pairs.tolist(), "pair_areas": areas.tolist(),
            "seconds": round(time.time() - t0, 1)}


# ---------------------------------------------------------------------------
# Tasks 2, 3, 5, 6: problem factories for the marathon genus pipeline
# ---------------------------------------------------------------------------


def best_marathon(genus: int) -> dict:
    recs = [json.loads(s) for s in MARATHON.read_text().splitlines() if s.strip()]
    ok = [r for r in recs if r.get("part") == "B" and r.get("genus") == genus
          and r.get("status") == "ok" and r["final"].get("strictly_feasible")]
    return min(ok, key=lambda r: r["final"]["area_over_2pi"])


def subdivided_start(mesh, ell, k, margin):
    import midpoint_subdivision_sprint as mss
    fine, ell_f = mss.subdivide_metric(mesh, ell)
    prob = mss.SubdivisionProblem(fine, k, k, margin)
    assert np.allclose(ell_f[fine.bnd_edge_mask], TWO_PI / len(fine.boundary))
    prob.x_sub = ell_f[prob.free]
    return prob


def genus0_fine_mesh():
    """The N_b = 48 genus-0 mesh of the marathon (subdivision of ``build_mesh(0, 24)``)."""
    import midpoint_subdivision_sprint as mss
    from explore_genus2 import build_mesh
    coarse = build_mesh(0, n_b=24)
    ell = np.array(mss.best_coarse(0)["final_edge_lengths"])
    fine, _ = mss.subdivide_metric(coarse, ell)
    return fine


def build_problem(kind: str, a: int, r: int, cfg: dict):
    import discover_extremal_metrics as dem
    import midpoint_subdivision_sprint as mss
    from discover_extremal_metrics import GradFillingProblem
    from explore_genus2 import build_mesh
    from hunt_counterexample_g2_g3 import AdversarialProblem
    k, margin = cfg["steiner_k"], cfg["angle_margin"]
    dem.BARRIER = cfg["barrier_weight"]
    if kind == "G3F":
        src = best_marathon(3)
        prob = subdivided_start(build_mesh(3, n_b=24), np.array(src["final_edge_lengths"]),
                                k, margin)
        raw = {"source": "marathon genus-3 best (N_b = 24) after 1-to-4 subdivision",
               "source_area_over_2pi": src["final"]["area_over_2pi"]}
    elif kind == "G0":
        src = best_marathon(0)
        ell = np.array(src["final_edge_lengths"])
        if cfg["g0_n_b"] == 96:
            prob = subdivided_start(genus0_fine_mesh(), ell, k, margin)
        else:
            prob = mss.SubdivisionProblem(genus0_fine_mesh(), k, k, margin)
            prob.x_sub = ell[prob.free]
        raw = {"source": f"marathon genus-0 best (N_b = 48), run at N_b = {cfg['g0_n_b']}",
               "source_area_over_2pi": src["final"]["area_over_2pi"]}
    else:  # G4 / ADV: hemisphere profile starts
        genus = 4 if kind == "G4" else a // 10
        prob = mss.SubdivisionProblem(build_mesh(genus, n_b=24 if kind == "G4" else 48),
                                      k, k, margin)
        if kind == "ADV":
            prob.family = FAMILIES[a % 10]
            prob.hemisphere_profile = types.MethodType(AdversarialProblem.hemisphere_profile,
                                                       prob)
            prob.feasible_start = types.MethodType(AdversarialProblem.feasible_start, prob)
            raw = {"source": f"hemisphere profile + {prob.family} perturbation"}
        else:
            prob.feasible_start = types.MethodType(GradFillingProblem.feasible_start, prob)
            raw = {"source": "hemisphere profile"}
        prob.x_sub = prob.hemisphere_profile()[prob.free]
    raw.update({"refined_mesh": prob.mesh.info,
                "start_area_over_2pi": prob.area(prob.x_sub) / TWO_PI})
    prob.pd = mss.LeanPathDistance(prob.mesh, k)
    gc.collect()
    return prob, raw


def genus_cfg(kind: str, cfg: dict) -> dict:
    out = dict(cfg)
    if kind in ("G4", "ADV"):
        out["stages"] = [1e2, 1e3, 1e4]  # cold start
    if kind == "ADV":
        out["jitters"] = [0.002]  # nonzero: the family perturbation needs an rng
    if kind == "G0" and cfg.get("g0_n_b") == 96:
        out["barrier_weight"] = 1e-2 / 64
    return out


def genus_job(kind: str, a: int, r: int, cfg: dict) -> dict:
    cfg = genus_cfg(kind, cfg)
    me.make_b_problem = lambda genus, c: build_problem(kind, a, r, c)
    genus = {"G3F": 3, "G4": 4, "G0": 0}.get(kind, a // 10)
    res = me.genus_job(genus, r, cfg)
    res.update({"kind": kind, "a": a, "r": r})
    if kind == "ADV":
        res["family"] = FAMILIES[a % 10]
    if kind == "G0":
        res["n_b"] = cfg["g0_n_b"]
    return res


def probe_job(cfg: dict) -> dict:
    """Memory of the N_b = 96 genus-0 problem: k = 32 training graph, then the k = 64 graph."""
    import midpoint_subdivision_sprint as mss
    t0 = time.time()
    c = cfg | {"g0_n_b": 96, "barrier_weight": 1e-2 / 64}
    prob, raw = build_problem("G0", 0, 0, c)
    rss_train = me.rss_mb()
    prob.gpd = None
    gc.collect()
    cert = mss.LeanPathDistance(prob.mesh, cfg["certify_k"])
    rss_cert = me.rss_mb()
    return {"kind": "PROBE", "a": 0, "r": 0, "mesh": prob.mesh.info,
            "segments_k64": cert.n_segments, "rss_after_k32_mb": round(rss_train, 1),
            "peak_rss_mb": round(rss_cert, 1), "fits": rss_cert < PROBE_LIMIT_MB,
            "seconds": round(time.time() - t0, 1)}


def linf_job(n: int, r: int, cfg: dict) -> dict:
    res = me.linf_job(n, r, cfg | {"cap_a": cfg["cap"]})
    res.update({"kind": "LINF", "a": n, "r": r})
    return res


def _child(kind: str, a: int, r: int, cfg: dict, out_path: str) -> None:
    try:
        if kind == "LP":
            res = lp_job(a, cfg)
        elif kind == "PROBE":
            res = probe_job(cfg)
        elif kind == "LINF":
            res = linf_job(a, r, cfg)
        else:
            res = genus_job(kind, a, r, cfg)
        res["status"] = "ok"
    except Exception as e:  # recorded, never fatal for the campaign
        res = {"kind": kind, "a": a, "r": r, "status": "error", "error": repr(e),
               "traceback": traceback.format_exc()[-2000:]}
    Path(out_path).write_text(json.dumps(res, default=float))


# ---------------------------------------------------------------------------
# Runner
# ---------------------------------------------------------------------------


def key(rec: dict) -> tuple:
    return (rec["kind"], rec["a"], rec["r"])


def load(path: Path) -> list[dict]:
    if not path.exists():
        return []
    out = []
    for s in path.read_text().splitlines():
        try:
            out.append(json.loads(s))
        except json.JSONDecodeError:
            pass
    return out


def append(path: Path, rec: dict) -> None:
    with path.open("a") as fh:
        fh.write(json.dumps(rec, default=float) + "\n")
        fh.flush()
        os.fsync(fh.fileno())
    gc.collect()


def log(msg: str) -> None:
    print(f"[{me.now()}] {msg}", flush=True)


def run(stage: str, jsonl: Path, tmpdir: Path, caps: dict, cfg: dict,
        dry_run: bool = False, rerun_failed: bool = False) -> None:
    recs = load(jsonl)
    done = {key(r) for r in recs if (r.get("status") == "ok" or not rerun_failed)}
    jobs = [j for j in stage_jobs(stage) if j not in done]
    log(f"stage {stage}: {len(jobs)} jobs pending, {len(done)} recorded; caps {caps}")
    if dry_run:
        log(f"pending: {jobs}")
        return
    ctx = mp.get_context("spawn")
    running: dict[tuple, tuple] = {}
    peak = 0.0
    tmpdir.mkdir(parents=True, exist_ok=True)
    while jobs or running:
        heavy = sum(1 for j in running if j[0] in HEAVY)
        probe_pending = any(j[0] == "PROBE" for j in jobs) or any(
            j[0] == "PROBE" for j in running)
        for job in list(jobs):
            if len(running) >= MAX_WORKERS:
                break
            kind, a, r = job
            if kind in HEAVY and heavy >= MAX_HEAVY:
                continue
            if kind == "G0" and probe_pending:
                continue
            jcfg = cfg | {"cap": caps[kind], "cap_b": caps[kind]}
            if kind == "G0":
                pr = [x for x in load(jsonl) if x["kind"] == "PROBE" and x["status"] == "ok"]
                jcfg["g0_n_b"] = 96 if (pr and pr[-1]["fits"]) else 48
            out = tmpdir / f"{kind}_{a}_{r}.json"
            out.unlink(missing_ok=True)
            p = ctx.Process(target=_child, args=(kind, a, r, jcfg, str(out)), daemon=True)
            p.start()
            running[job] = (p, time.monotonic(), caps[kind], out)
            jobs.remove(job)
            heavy += kind in HEAVY
            log(f"start {job} pid={p.pid} cap={caps[kind]:.0f}s")
        time.sleep(5)
        cur = me.tree_rss_mb([v[0].pid for v in running.values() if v[0].is_alive()])
        if cur == cur:
            peak = max(peak, cur)
        for job, (p, t0, cap, out) in list(running.items()):
            el = time.monotonic() - t0
            if p.is_alive() and el <= cap:
                continue
            kind, a, r = job
            if p.is_alive():
                p.terminate()
                p.join(10)
                if p.is_alive():
                    p.kill()
                    p.join(5)
                rec = {"kind": kind, "a": a, "r": r, "status": "killed_at_cap"}
            else:
                p.join()
                if out.exists():
                    rec = json.loads(out.read_text())
                    out.unlink(missing_ok=True)
                else:
                    rec = {"kind": kind, "a": a, "r": r, "status": "crashed",
                           "exitcode": p.exitcode}
            rec.update({"wall_seconds": round(el, 1), "cap_s": cap, "finished_utc": me.now(),
                        "system_peak_rss_mb_so_far": round(peak, 1)})
            append(jsonl, rec)
            del running[job]
            log(f"done  {job} status={rec['status']} {describe(rec)} "
                f"({el:.0f}s, peak tree RSS {peak:.0f} MB)")
    log(f"stage {stage} finished; peak tree RSS {peak:.0f} MB")


def describe(rec: dict) -> str:
    if rec.get("status") != "ok":
        return rec.get("error", "")[:120]
    k = rec["kind"]
    if k == "LP":
        return (f"n={rec['n']} rectifiable bound {rec['rectifiable_bound']:.4f} "
                f"converged={rec['converged']} rounds={rec['rounds']}")
    if k == "PROBE":
        return f"N_b=96 k64 peak RSS {rec['peak_rss_mb']:.0f} MB fits={rec['fits']}"
    if k == "LINF":
        return f"n={rec['n']} M={rec['M']} area -> {rec['min_area']:.4f}"
    f = rec["final"]
    v = f.get("area_over_2pi")
    return (f"{k} g={rec['genus']} start {rec['feasible_start']['area_over_2pi']:.5f} -> "
            f"A/2pi={None if v is None else round(v, 5)} strict={f.get('strictly_feasible')}")


# ---------------------------------------------------------------------------
# Summaries
# ---------------------------------------------------------------------------


def summarize(stage: str, recs: list[dict]) -> dict:
    latest: dict[tuple, dict] = {}
    for r in recs:
        if key(r) not in latest or r.get("status") == "ok" or latest[key(r)].get(
                "status") != "ok":
            latest[key(r)] = r
    rs = list(latest.values())
    out = {"stage": stage, "generated_utc": me.now(), "jobs": len(rs),
           "attempts": len(recs),
           "status_counts": {s: sum(r.get("status") == s for r in rs)
                             for s in sorted({str(r.get("status")) for r in rs})},
           "peak_process_tree_rss_mb": max(
               [r.get("system_peak_rss_mb_so_far", 0) for r in recs] or [0])}
    ok = [r for r in rs if r.get("status") == "ok"]
    lp = {str(r["n"]): {"rectifiable_bound": r["rectifiable_bound"],
                        "converged": r["converged"], "rounds": r["rounds"],
                        "max_ratio": r["best"].get("max_ratio"),
                        "unconditional_max_pair": r["unconditional_max_pair"]}
          for r in ok if r["kind"] == "LP"}
    if lp:
        out["lp"] = lp
        out["lp_reference"] = {"sixteen_pi_sq_over_27": 16 * np.pi**2 / 27,
                               "pi_sq_over_2": np.pi**2 / 2, "hemisphere_muH": 8.0}
    gen = {}
    for r in ok:
        if r["kind"] in ("G3F", "G4", "G0", "ADV") and r["final"].get("strictly_feasible"):
            tag = r["kind"] + (f"_{r['family']}_g{r['genus']}" if r["kind"] == "ADV" else "")
            if r["kind"] == "G0":
                tag += f"_nb{r['n_b']}"
            gen.setdefault(tag, []).append(r["final"]["area_over_2pi"])
    if gen:
        out["genus"] = {t: {"best_area_over_2pi": min(v), "certified": len(v),
                            "areas_over_2pi": sorted(v)} for t, v in gen.items()}
    pr = [r for r in ok if r["kind"] == "PROBE"]
    if pr:
        out["probe"] = {k: pr[-1][k] for k in ("peak_rss_mb", "fits", "segments_k64")}
    ln = [r for r in ok if r["kind"] == "LINF"]
    if ln:
        by = {}
        for n in sorted({r["n"] for r in ln}):
            a = sorted(r["min_area"] for r in ln if r["n"] == n)
            by[str(n)] = {"ceiling": a[0], "median": float(np.median(a)), "restarts": len(a)}
        out["linf"] = {"by_n": by}
        ms = [int(n) for n in by]
        if len(ms) >= 3:
            out["linf"]["fit_a_plus_b_over_n"] = me.fit(ms, [by[str(m)]["ceiling"] for m in ms])
    return out


def main():
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--stage", choices=list(STAGES), required=True)
    ap.add_argument("--summarize-only", action="store_true")
    ap.add_argument("--dry-run", action="store_true")
    ap.add_argument("--rerun-failed", action="store_true")
    ap.add_argument("--smoke", action="store_true", help="tiny caps, scratch output")
    args = ap.parse_args()
    st = STAGES[args.stage]
    caps, cfg = dict(st["caps"]), BASE | st["cfg"]
    jsonl = Path(f"benchmarks/extended_{args.stage}.jsonl")
    summary = Path(f"benchmarks/extended_{args.stage}_summary.json")
    tmp = Path("benchmarks/.extended_tmp")
    if args.smoke:
        global stage_jobs
        full = stage_jobs
        pick = {"lp": [("LP", 3, 0)], "genus": [("G4", 4, 0)],
                "long": [("ADV", 21, 0), ("LINF", 13, 0)]}  # the probe needs RAM: skip

        def stage_jobs(s):  # noqa: F811
            return [j for j in full(s) if j in pick[s]]
        caps = {k: 600.0 for k in caps}
        cfg |= {"b_reserve_s": 420.0, "lp_rounds": 3, "lp_margin_s": 60.0,
                "a_margin_s": 30.0, "restore_timeout": 60.0, "cert_timeout": 240.0}
        d = Path("benchmarks/.extended_smoke")
        d.mkdir(parents=True, exist_ok=True)
        jsonl, summary, tmp = d / f"{args.stage}.jsonl", d / f"{args.stage}.json", d / "tmp"
    if not args.summarize_only:
        run(args.stage, jsonl, tmp, caps, cfg, args.dry_run, args.rerun_failed)
        if args.dry_run:
            return
    out = summarize(args.stage, load(jsonl))
    summary.write_text(json.dumps(out, indent=1) + "\n")
    log(f"wrote {summary}: {json.dumps({k: v for k, v in out.items() if k != 'generated_utc'})}")


if __name__ == "__main__":
    main()
