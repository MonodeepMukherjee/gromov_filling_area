"""Follow-up campaign: queued stages that start after ``extended_campaign.py`` has finished.

Kept in its own file on purpose: the running extended campaign spawns its jobs with the
``spawn`` start method, which re-imports ``extended_campaign.py`` for every new job, so editing
that file mid-run would change (or break) the jobs it still has to start.

Stages (``--stage NAME``, or ``--queue A B C`` to run several in order):

``lp2``     Rectifiable pair-calibration LP for n = 9, 11, 13, 15 with a 5000-round budget.
            Every separating plane found is checkpointed, so a job that hits its cap resumes
            from all its cuts on the next run (unconverged jobs are re-queued up to
            ``--lp-attempts`` times). n = 9, 11 stopped at the 300-round limit before.
``nlk``     ``scripts/nonlinear_kuratowski_calibration.py`` run as a subprocess (it manages
            its own 3 workers and RSS watchdog), alone, under a hard cap; its process group is
            killed at the cap.
``series``  Genus 1, 2, 3 at N_b = 96 (exact 1-to-4 subdivision of the best N_b = 48 metric),
            each after a k = 64 memory probe; a genus whose probe does not fit is skipped and
            recorded. The summary adds the N_b = 24 / 48 / 96 continuum extrapolation.
``g4more``  Genus 4 at N_b = 24: 8 restarts with small, distinct jitters (the earlier jittered
            restarts started at A/2pi = 3.8-5.6 and ended at 1.70-2.26); genus 4 at N_b = 48
            from the best genus-4 metric; first genus-5 data (4 restarts).
``g0hunt``  Falsification hunt: genus 0 at N_b = 48 from 24 adversarial starts (neck / collar
            / shortcut conformal perturbations of the hemisphere profile, 8 seeds each). Any
            strictly feasible certified A/2pi < 1 is flagged as a counterexample candidate.
``linf32``  L^inf_n ceilings at R = 32 rings for n = 13 and 29 (hemisphere and cone starts),
            against the R = 16 values of the extended campaign.

Before each stage the driver waits until no ``extended_campaign.py`` process and no
``lake`` / ``lean`` build is running (``--no-wait`` skips this). Runner: one process per job,
hard caps on the monotonic clock, a per-stage worker / heavy-job limit, a process-tree RSS
admission gate (``--rss-budget-mb``) and a hard RSS kill (``--rss-kill-mb``, youngest job
first), records appended with fsync to ``benchmarks/followup_<stage>.jsonl``, resumable.

Ceilings and certified areas are numerical evidence, not proofs.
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
import signal  # noqa: E402
import subprocess  # noqa: E402
import sys  # noqa: E402
import time  # noqa: E402
import traceback  # noqa: E402
import types  # noqa: E402
from pathlib import Path  # noqa: E402

import numpy as np  # noqa: E402

sys.path.insert(0, str(Path(__file__).resolve().parent))

import extended_campaign as ec  # noqa: E402
import marathon_24h_systolic_engine as me  # noqa: E402

TWO_PI = 2 * np.pi
BENCH = Path("benchmarks")
TMP = BENCH / ".followup_tmp"
EXT_GENUS = BENCH / "extended_genus.jsonl"
EXT_LONG = BENCH / "extended_long.jsonl"
EXT_LP = BENCH / "extended_lp.jsonl"
EXTREMAL = BENCH / "extremal_bound_discovery.json"
NLK_SCRIPT = Path("scripts/nonlinear_kuratowski_calibration.py")
NLK_JSON = BENCH / "nonlinear_kuratowski_calibration.json"
NLK_LOG = BENCH / "nonlinear_kuratowski_calibration.log"
QUEUE_DEFAULT = ["lp2", "nlk", "series", "g4more", "g0hunt", "linf32"]
GENUS_KINDS = {"G4M", "G5", "G4F", "H0", "SER"}

# Rough per-process peak RSS (MB) used by the admission gate; probes overwrite SER.
EST_MB = {"LP2": 400, "NLK": 2600, "SPROBE": 3800, "SER": 3800, "G4M": 1300, "G5": 1700,
          "G4F": 2800, "H0": 1300, "L32": 1500}

STAGES = {
    "lp2": {"jobs": [("LP2", n, 0) for n in (9, 11, 13, 15)],
            "caps": {"LP2": 12 * 3600.0}, "workers": 3, "heavy": 0,
            "cfg": {"lp_rounds": 5000, "lp_starts": 24, "lp_margin_s": 600.0}},
    "nlk": {"jobs": [("NLK", 0, 0)], "caps": {"NLK": 10 * 3600.0}, "workers": 1,
            "heavy": 1, "cfg": {"nlk_args": []}},
    "series": {"jobs": [j for g in (1, 2, 3)
                        for j in [("SPROBE", g, 0), ("SER", g, 0), ("SER", g, 1)]],
               "caps": {"SPROBE": 1800.0, "SER": 4 * 3600.0}, "workers": 1, "heavy": 1,
               "cfg": {"barrier_weight": 1e-2 / 64, "probe_limit_mb": 3200.0}},
    "g4more": {"jobs": [("G4M", 4, r) for r in range(8)] + [("G5", 5, r) for r in range(4)]
               + [("G4F", 4, r) for r in range(2)],
               "caps": {"G4M": 7200.0, "G5": 9000.0, "G4F": 9000.0}, "workers": 2,
               "heavy": 2, "cfg": {}},
    "g0hunt": {"jobs": [("H0", f, r) for r in range(8) for f in range(3)],
               "caps": {"H0": 5400.0}, "workers": 2, "heavy": 2, "cfg": {}},
    "linf32": {"jobs": [("L32", n, r) for n in (13, 29) for r in (0, 1)],
               "caps": {"L32": 6 * 3600.0}, "workers": 2, "heavy": 2,
               "cfg": {"rings": 32, "boundary_target": 256, "a_margin_s": 300.0}},
}

# Per-kind overrides of the genus pipeline config (see ``extended_campaign.genus_cfg``).
KIND_CFG = {
    "G4M": {"stages": [1e2, 1e3, 1e4],
            "jitters": [0.0005, 0.001, 0.0015, 0.002, 0.003, 0.004, 0.005, 0.0075]},
    "G5": {"stages": [1e2, 1e3, 1e4], "jitters": [0.0, 0.001, 0.002, 0.004]},
    "H0": {"stages": [1e2, 1e3, 1e4], "jitters": [0.002]},
    "G4F": {},
    "SER": {"barrier_weight": 1e-2 / 64},
}


def log(msg: str) -> None:
    print(f"[{me.now()}] {msg}", flush=True)


def load(path: Path) -> list[dict]:
    return ec.load(path)


def best_record(path: Path, kind: str) -> dict:
    ok = [r for r in load(path) if r.get("kind") == kind and r.get("status") == "ok"
          and r["final"].get("strictly_feasible") and r.get("final_edge_lengths")]
    if not ok:
        raise RuntimeError(f"no strictly feasible {kind} record with lengths in {path}")
    return min(ok, key=lambda r: r["final"]["area_over_2pi"])


# ---------------------------------------------------------------------------
# lp2: checkpointed pair-calibration LP (algorithm of extended_campaign.lp_job)
# ---------------------------------------------------------------------------


def save_planes(path: Path, planes: list) -> None:
    tmp = path.with_suffix(".tmp")
    with tmp.open("wb") as fh:
        np.save(fh, np.array(planes, dtype=float))
        fh.flush()
        os.fsync(fh.fileno())
    os.replace(tmp, path)


def lp2_job(n: int, cfg: dict) -> dict:
    from scipy.optimize import linprog, minimize

    import discover_extremal_bound as deb
    from discover_extremal_bound import circ, plane_from, pluecker_abs, violation_ratio
    t0 = time.time()
    deadline = t0 + cfg["cap"] - cfg["lp_margin_s"]
    ckpt = TMP / f"lp2_planes_n{n}.npy"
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
    seed_rng = np.random.default_rng(700 + n)
    for _ in range(4 * n):
        add_cut(seed_rng.standard_normal(2 * n))
    planes: list = []
    if ckpt.exists():
        planes = [np.asarray(v) for v in np.load(ckpt)]
        for v in planes:
            add_cut(v)
    resumed = len(planes)
    rng = np.random.default_rng(10_000 * n + resumed)
    history = []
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
        cands = list(pool[np.argsort(-scores)[:starts]]) + planes[-4:]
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
        if not timed_out:  # a full search round: lp / max_ratio is a valid estimate
            bound = lp_value / max(1.0, best_r)
            if bound > best_valid["bound"]:
                best_valid = {"bound": bound, "round": rnd, "lp_value": lp_value,
                              "max_ratio": best_r, "weights": w.tolist()}
        history.append({"round": rnd, "lp_value": lp_value, "max_ratio": best_r})
        if timed_out or best_r <= 1 + 1e-7:
            break
        add_cut(best_v)
        planes.append(np.asarray(best_v))
        save_planes(ckpt, planes)
    return {"kind": "LP2", "a": n, "r": 0, "n": n, "pairs": len(pairs),
            "unconditional_max_pair": float(areas.max()),
            "rectifiable_bound": best_valid["bound"], "best": best_valid,
            "converged": bool(history and history[-1]["max_ratio"] <= 1 + 1e-7),
            "timed_out": timed_out, "rounds": len(history), "resumed_planes": resumed,
            "planes": len(planes), "cuts": len(cuts), "history": history[-200:],
            "seconds": round(time.time() - t0, 1)}


# ---------------------------------------------------------------------------
# Genus problems
# ---------------------------------------------------------------------------


def fine48_mesh(genus: int):
    """Topology of the N_b = 48 mesh: 1-to-4 subdivision of ``build_mesh(genus, 24)``."""
    import midpoint_subdivision_sprint as mss
    from explore_genus2 import build_mesh
    coarse = build_mesh(genus, n_b=24)
    fine, _ = mss.subdivide_metric(coarse, np.ones(len(coarse.edges)))
    return fine


def series_source(genus: int) -> tuple[dict, str]:
    if genus < 3:
        return ec.best_marathon(genus), "marathon part B best (N_b = 48)"
    return best_record(EXT_GENUS, "G3F"), "extended G3F best (N_b = 48)"


def build_problem2(kind: str, a: int, r: int, cfg: dict):
    import discover_extremal_metrics as dem
    import midpoint_subdivision_sprint as mss
    from discover_extremal_metrics import GradFillingProblem
    from explore_genus2 import build_mesh
    if kind == "H0":  # a = family index; ADV with a // 10 = 0 is genus 0 at N_b = 48
        return ec.build_problem("ADV", a, r, cfg)
    if kind == "G4M":
        return ec.build_problem("G4", 4, r, cfg)
    k, margin = cfg["steiner_k"], cfg["angle_margin"]
    dem.BARRIER = cfg["barrier_weight"]
    if kind == "G5":
        prob = mss.SubdivisionProblem(build_mesh(5, n_b=24), k, k, margin)
        prob.feasible_start = types.MethodType(GradFillingProblem.feasible_start, prob)
        prob.x_sub = prob.hemisphere_profile()[prob.free]
        raw = {"source": "hemisphere profile (genus 5, N_b = 24)"}
    elif kind == "G4F":
        src = best_record(EXT_GENUS, "G4")
        prob = ec.subdivided_start(build_mesh(4, n_b=24),
                                   np.array(src["final_edge_lengths"]), k, margin)
        raw = {"source": "extended G4 best (N_b = 24) after 1-to-4 subdivision",
               "source_area_over_2pi": src["final"]["area_over_2pi"]}
    elif kind in ("SER", "SPROBE"):
        src, label = series_source(a)
        fine = fine48_mesh(a)
        ell = np.array(src["final_edge_lengths"])
        if len(ell) != len(fine.edges):
            raise RuntimeError(f"genus {a}: {len(ell)} lengths for {len(fine.edges)} edges")
        prob = ec.subdivided_start(fine, ell, k, margin)
        raw = {"source": f"{label} after 1-to-4 subdivision (N_b = 96)",
               "source_area_over_2pi": src["final"]["area_over_2pi"]}
    else:
        raise ValueError(kind)
    raw.update({"refined_mesh": prob.mesh.info,
                "start_area_over_2pi": prob.area(prob.x_sub) / TWO_PI})
    prob.pd = mss.LeanPathDistance(prob.mesh, k)
    gc.collect()
    return prob, raw


def genus_of(kind: str, a: int) -> int:
    return {"G4M": 4, "G4F": 4, "G5": 5, "H0": 0}.get(kind, a)


def genus_job2(kind: str, a: int, r: int, cfg: dict) -> dict:
    cfg = dict(cfg) | KIND_CFG.get(kind, {})
    me.make_b_problem = lambda genus, c: build_problem2(kind, a, r, c)
    res = me.genus_job(genus_of(kind, a), r, cfg)
    res.update({"kind": kind, "a": a, "r": r})
    if kind == "H0":
        res["family"] = ec.FAMILIES[a % 10]
    res["n_b"] = {"G4M": 24, "G5": 24, "G4F": 48, "H0": 48, "SER": 96}[kind]
    return res


def series_probe_job(genus: int, cfg: dict) -> dict:
    import midpoint_subdivision_sprint as mss
    t0 = time.time()
    prob, raw = build_problem2("SPROBE", genus, 0, cfg)
    rss_train = me.rss_mb()
    prob.gpd = None
    gc.collect()
    cert = mss.LeanPathDistance(prob.mesh, cfg["certify_k"])
    rss_cert = me.rss_mb()
    return {"kind": "SPROBE", "a": genus, "r": 0, "genus": genus, "mesh": prob.mesh.info,
            "segments_k64": cert.n_segments, "rss_after_k32_mb": round(rss_train, 1),
            "peak_rss_mb": round(rss_cert, 1), "fits": rss_cert < cfg["probe_limit_mb"],
            "start_area_over_2pi": raw["start_area_over_2pi"],
            "seconds": round(time.time() - t0, 1)}


def linf32_job(n: int, r: int, cfg: dict) -> dict:
    res = me.linf_job(n, r, cfg | {"cap_a": cfg["cap"]})
    res.update({"kind": "L32", "a": n, "r": r, "rings": cfg["rings"]})
    return res


# ---------------------------------------------------------------------------
# nlk: external script with its own workers; its process group dies at the cap
# ---------------------------------------------------------------------------


def nlk_job(cfg: dict) -> dict:
    t0 = time.monotonic()
    cmd = [sys.executable, str(NLK_SCRIPT)] + list(cfg["nlk_args"])
    with NLK_LOG.open("a") as fh:
        fh.write(f"\n[{me.now()}] followup_campaign: {' '.join(cmd)}\n")
        fh.flush()
        p = subprocess.Popen(cmd, stdout=fh, stderr=subprocess.STDOUT,
                             start_new_session=True)
        try:
            rc = p.wait(timeout=cfg["cap"])
            status = "ok" if rc == 0 else "error"
        except subprocess.TimeoutExpired:
            for sig, wait in ((signal.SIGTERM, 60), (signal.SIGKILL, 15)):
                try:
                    os.killpg(p.pid, sig)
                except ProcessLookupError:
                    break
                try:
                    p.wait(timeout=wait)
                    break
                except subprocess.TimeoutExpired:
                    continue
            rc, status = p.returncode, "killed_at_cap"
    out = {"kind": "NLK", "a": 0, "r": 0, "returncode": rc, "nlk_status": status,
           "command": cmd, "seconds": round(time.monotonic() - t0, 1)}
    if NLK_JSON.exists():
        try:
            d = json.loads(NLK_JSON.read_text())
            out["output_keys"] = sorted(d)[:40]
            out["output_mtime_utc"] = time.strftime(
                "%Y-%m-%dT%H:%M:%SZ", time.gmtime(NLK_JSON.stat().st_mtime))
        except (json.JSONDecodeError, OSError) as e:
            out["output_error"] = repr(e)
    if status != "ok":
        out["error"] = f"nonlinear_kuratowski_calibration exited: {status} rc={rc}"
    return out


def _child(kind: str, a: int, r: int, cfg: dict, out_path: str) -> None:
    try:
        if kind == "LP2":
            res = lp2_job(a, cfg)
        elif kind == "NLK":
            res = nlk_job(cfg)
        elif kind == "SPROBE":
            res = series_probe_job(a, cfg)
        elif kind == "L32":
            res = linf32_job(a, r, cfg)
        elif kind in GENUS_KINDS:
            res = genus_job2(kind, a, r, cfg)
        else:
            raise ValueError(f"unknown kind {kind}")
        res["status"] = "error" if (kind == "NLK" and "error" in res) else "ok"
    except Exception as e:  # recorded, never fatal for the campaign
        res = {"kind": kind, "a": a, "r": r, "status": "error", "error": repr(e),
               "traceback": traceback.format_exc()[-2000:]}
    Path(out_path).write_text(json.dumps(res, default=float))


# ---------------------------------------------------------------------------
# Runner
# ---------------------------------------------------------------------------


def descendants(roots: list[int]) -> dict[int, float]:
    """pid -> RSS (MB) for ``roots`` and all their descendants (one ``ps`` call)."""
    try:
        txt = subprocess.run(["ps", "-A", "-o", "pid=,ppid=,rss="], capture_output=True,
                             text=True, timeout=10).stdout
    except Exception:
        return {}
    kids: dict[int, list[int]] = {}
    rss: dict[int, float] = {}
    for line in txt.splitlines():
        parts = line.split()
        if len(parts) != 3:
            continue
        pid, ppid, kb = map(int, parts)
        kids.setdefault(ppid, []).append(pid)
        rss[pid] = kb / 1024
    out, stack = {}, [p for p in roots if p in rss]
    while stack:
        p = stack.pop()
        if p in out:
            continue
        out[p] = rss.get(p, 0.0)
        stack.extend(kids.get(p, []))
    return out


def job_tree_rss(pid: int) -> float:
    return sum(descendants([pid]).values())


def blockers() -> list[str]:
    """Running processes this campaign must not overlap with."""
    try:
        txt = subprocess.run(["ps", "-A", "-o", "pid=,command="], capture_output=True,
                             text=True, timeout=10).stdout
    except Exception:
        return []
    out = []
    for line in txt.splitlines():
        parts = line.strip().split(None, 1)
        if len(parts) != 2 or int(parts[0]) == os.getpid():
            continue
        cmd = parts[1]
        exe = os.path.basename(cmd.split()[0])
        if "extended_campaign.py" in cmd or exe in ("lake", "lean"):
            out.append(line.strip()[:160])
    return out


def wait_clear(poll_s: float) -> None:
    first = True
    while True:
        b = blockers()
        if not b:
            return
        if first:
            log(f"waiting for {len(b)} blocking process(es): {b[:3]}")
            first = False
        time.sleep(poll_s)


def is_done(rec: dict, attempts: dict, cfg: dict, rerun_failed: bool) -> bool:
    k = ec.key(rec)
    if rec["kind"] == "LP2" and rec.get("status") == "ok" and not rec.get("converged"):
        return attempts.get(k, 0) >= cfg["lp_attempts"]
    if rec.get("status") in ("ok", "skipped_memory"):
        return True
    return not rerun_failed


def run(stage: str, args) -> None:
    st = STAGES[stage]
    jsonl = BENCH / f"followup_{stage}.jsonl"
    caps = {k: v * args.cap_scale for k, v in st["caps"].items()}
    cfg = ec.BASE | st["cfg"] | {"lp_attempts": args.lp_attempts}
    if stage == "nlk" and args.nlk_args:
        cfg["nlk_args"] = args.nlk_args.split()
    recs = load(jsonl)
    attempts: dict[tuple, int] = {}
    for r in recs:
        attempts[ec.key(r)] = attempts.get(ec.key(r), 0) + 1
    done = {ec.key(r) for r in recs if is_done(r, attempts, cfg, args.rerun_failed)}
    jobs = [j for j in st["jobs"] if j not in done]
    log(f"stage {stage}: {len(jobs)} jobs pending, {len(done)} done; caps {caps}; "
        f"workers {st['workers']} heavy {st['heavy']}")
    if args.dry_run:
        log(f"pending: {jobs}")
        return
    TMP.mkdir(parents=True, exist_ok=True)
    ctx = mp.get_context("spawn")
    running: dict[tuple, tuple] = {}
    peak = 0.0
    while jobs or running:
        cur_rss = sum(descendants([v[0].pid for v in running.values()]).values())
        heavy = sum(1 for j in running if EST_MB.get(j[0], 0) >= 1000)
        for job in list(jobs):
            if len(running) >= st["workers"]:
                break
            kind, a, r = job
            if kind == "SER":
                if any(j[0] == "SPROBE" and j[1] == a for j in list(jobs) + list(running)):
                    continue
                pr = [x for x in load(jsonl) if x["kind"] == "SPROBE" and x["a"] == a
                      and x.get("status") == "ok"]
                if not pr or not pr[-1]["fits"]:
                    why = "probe failed" if not pr else (
                        f"k=64 probe peak {pr[-1]['peak_rss_mb']:.0f} MB "
                        f">= {cfg['probe_limit_mb']:.0f} MB")
                    rec = {"kind": kind, "a": a, "r": r, "status": "skipped_memory",
                           "reason": why, "finished_utc": me.now()}
                    ec.append(jsonl, rec)
                    jobs.remove(job)
                    log(f"skip  {job}: {why}")
                    continue
                est = pr[-1]["peak_rss_mb"] * 1.35  # G0 N_b=96: probe 2155, job 2820
            else:
                est = EST_MB.get(kind, 1000)
            if est >= 1000 and heavy >= st["heavy"]:
                continue
            if running and cur_rss + est > args.rss_budget_mb:
                continue
            jcfg = cfg | {"cap": caps[kind], "cap_b": caps[kind]}
            out = TMP / f"{stage}_{kind}_{a}_{r}.json"
            out.unlink(missing_ok=True)
            p = ctx.Process(target=_child, args=(kind, a, r, jcfg, str(out)), daemon=False)
            p.start()
            grace = 900.0 if kind == "NLK" else 0.0  # the child kills its own group first
            running[job] = (p, time.monotonic(), caps[kind] + grace, out)
            jobs.remove(job)
            heavy += est >= 1000
            cur_rss += est
            log(f"start {job} pid={p.pid} cap={caps[kind]:.0f}s est={est:.0f} MB")
        time.sleep(args.poll_s)
        tree = {j: job_tree_rss(v[0].pid) for j, v in running.items() if v[0].is_alive()}
        total = sum(tree.values())
        peak = max(peak, total)
        rss_victim = None
        if total > args.rss_kill_mb and tree:
            rss_victim = max(tree, key=lambda j: running[j][1])  # youngest job
        for job, (p, t0, cap, out) in list(running.items()):
            el = time.monotonic() - t0
            over_rss = job == rss_victim
            if p.is_alive() and el <= cap and not over_rss:
                continue
            kind, a, r = job
            if p.is_alive():
                for pid in sorted(descendants([p.pid]), reverse=True):
                    if pid != p.pid:
                        try:
                            os.kill(pid, signal.SIGKILL)
                        except ProcessLookupError:
                            pass
                p.terminate()
                p.join(10)
                if p.is_alive():
                    p.kill()
                    p.join(5)
                status = "killed_rss" if over_rss else "killed_at_cap"
                rec = {"kind": kind, "a": a, "r": r, "status": status}
                if over_rss:
                    rec["tree_rss_mb_at_kill"] = round(total, 1)
                    log(f"RSS {total:.0f} MB > {args.rss_kill_mb:.0f} MB: killed {job}")
            else:
                p.join()
                if out.exists():
                    rec = json.loads(out.read_text())
                    out.unlink(missing_ok=True)
                else:
                    rec = {"kind": kind, "a": a, "r": r, "status": "crashed",
                           "exitcode": p.exitcode}
            rec.update({"wall_seconds": round(el, 1), "cap_s": cap, "finished_utc": me.now(),
                        "stage": stage, "system_peak_rss_mb_so_far": round(peak, 1)})
            ec.append(jsonl, rec)
            del running[job]
            log(f"done  {job} status={rec['status']} {describe(rec)} "
                f"({el:.0f}s, peak tree RSS {peak:.0f} MB)")
            if (kind == "LP2" and rec.get("status") == "ok" and not rec.get("converged")):
                attempts[job] = attempts.get(job, 0) + 1
                if attempts[job] < cfg["lp_attempts"]:
                    jobs.append(job)
                    log(f"requeue {job} (unconverged, attempt {attempts[job]})")
    log(f"stage {stage} finished; peak tree RSS {peak:.0f} MB")


def describe(rec: dict) -> str:
    s, k = rec.get("status"), rec.get("kind")
    if s == "skipped_memory":
        return rec.get("reason", "")
    if s != "ok":
        return str(rec.get("error", ""))[:120]
    if k == "LP2":
        return (f"n={rec['n']} bound {rec['rectifiable_bound']:.5f} "
                f"converged={rec['converged']} rounds={rec['rounds']} planes={rec['planes']}")
    if k == "SPROBE":
        return f"genus {rec['genus']} N_b=96 k64 peak {rec['peak_rss_mb']:.0f} MB " \
               f"fits={rec['fits']}"
    if k == "L32":
        return f"n={rec['n']} R={rec['rings']} M={rec['M']} area -> {rec['min_area']:.4f}"
    if k == "NLK":
        return f"returncode={rec['returncode']}"
    f = rec["final"]
    v = f.get("area_over_2pi")
    flag = ""
    if f.get("strictly_feasible") and v is not None and v < 1.0:
        flag = "  *** A/2pi < 1: COUNTEREXAMPLE CANDIDATE ***"
    return (f"{k} g={rec['genus']} N_b={rec.get('n_b')} start "
            f"{rec['feasible_start']['area_over_2pi']:.5f} -> "
            f"A/2pi={None if v is None else round(v, 5)} strict={f.get('strictly_feasible')}"
            + flag)


# ---------------------------------------------------------------------------
# Summaries
# ---------------------------------------------------------------------------


def latest(recs: list[dict]) -> list[dict]:
    out: dict[tuple, dict] = {}
    for r in recs:
        k = ec.key(r)
        if k not in out or r.get("status") == "ok" or out[k].get("status") != "ok":
            out[k] = r
    return list(out.values())


def strict_areas(recs, kind=None, genus=None, n_b=None) -> list[float]:
    out = []
    for r in recs:
        if r.get("status") != "ok" or "final" not in r:
            continue
        if kind is not None and r.get("kind") != kind:
            continue
        if genus is not None and r.get("genus") != genus:
            continue
        if n_b is not None and r.get("mesh", {}).get("n_boundary") != n_b:
            continue
        if r["final"].get("strictly_feasible"):
            out.append(r["final"]["area_over_2pi"])
    return out


def resolution_table() -> dict:
    """Best strictly feasible A/2pi per genus and N_b from every campaign so far."""
    table: dict[int, dict[int, float]] = {}

    def put(g, nb, vals):
        if vals:
            table.setdefault(g, {})
            table[g][nb] = min(min(vals), table[g].get(nb, np.inf))

    if EXTREMAL.exists():
        runs = json.loads(EXTREMAL.read_text())["metric"]["runs"]
        for g in (0, 1, 2):
            put(g, 24, [x["final"]["area_over_2pi"] for x in runs
                        if x["genus"] == g and x["final"]["strictly_feasible"]])
    mar = [r for r in load(ec.MARATHON) if r.get("part") == "B"]
    ext = load(EXT_GENUS) + load(EXT_LONG) + load(BENCH / "followup_series.jsonl")
    ext += load(BENCH / "followup_g4more.jsonl") + load(BENCH / "followup_g0hunt.jsonl")
    for g in range(6):
        for nb in (24, 48, 96):
            put(g, nb, strict_areas(mar, genus=g, n_b=nb))
            put(g, nb, strict_areas(ext, genus=g, n_b=nb))
    return {g: dict(sorted(v.items())) for g, v in sorted(table.items())}


def extrapolate(points: dict[int, float]) -> dict:
    """A(N_b) = A_inf + c N_b^-p from N_b = 24, 48, 96 (Richardson, ratio 2)."""
    if not all(nb in points for nb in (24, 48, 96)):
        return {"available": sorted(points)}
    a1, a2, a3 = points[24], points[48], points[96]
    d1, d2 = a1 - a2, a2 - a3
    out = {"monotone_decreasing": bool(d1 >= 0 and d2 >= 0)}
    if d1 > 0 and d2 > 0 and d1 != d2:
        p = float(np.log2(d1 / d2))
        out |= {"order_p": p, "a_inf": a3 - d2 / (2**p - 1) if p > 0 else None}
    out["a_inf_p2"] = a3 - (a2 - a3) / 3.0
    out["note"] = ("per-resolution optimizer minima, not exact discrete minima: a "
                   "non-monotone series means the finer optimisation is not converged")
    return out


def summarize(stage: str) -> dict:
    recs = load(BENCH / f"followup_{stage}.jsonl")
    rs = latest(recs)
    out = {"stage": stage, "generated_utc": me.now(), "jobs": len(rs), "attempts": len(recs),
           "status_counts": {s: sum(str(r.get("status")) == s for r in rs)
                             for s in sorted({str(r.get("status")) for r in rs})},
           "peak_process_tree_rss_mb": max(
               [r.get("system_peak_rss_mb_so_far", 0) for r in recs] or [0])}
    ok = [r for r in rs if r.get("status") == "ok"]
    if stage == "lp2":
        prev = {r["n"]: r for r in load(EXT_LP) if r.get("status") == "ok"}
        out["lp"] = {str(r["n"]): {
            "rectifiable_bound": r["rectifiable_bound"], "converged": r["converged"],
            "rounds": r["rounds"], "planes": r["planes"],
            "max_ratio": r["best"].get("max_ratio"),
            "previous_bound": prev.get(r["n"], {}).get("rectifiable_bound"),
            "unconditional_max_pair": r["unconditional_max_pair"]}
            for r in sorted(ok, key=lambda r: r["n"])}
        out["reference"] = {"sixteen_pi_sq_over_27": 16 * np.pi**2 / 27,
                            "hemisphere_muH": 8.0}
    elif stage == "nlk":
        out["nlk"] = ok[-1] if ok else (rs[-1] if rs else None)
    elif stage == "linf32":
        r16: dict[int, list] = {}
        for r in load(EXT_LONG):
            if r.get("kind") == "LINF" and r.get("status") == "ok":
                r16.setdefault(r["n"], []).append(r["min_area"])
        by = {}
        for n in sorted({r["n"] for r in ok}):
            a = sorted(r["min_area"] for r in ok if r["n"] == n)
            by[str(n)] = {"ceiling_R32": a[0], "restarts": len(a),
                          "ceiling_R16": min(r16.get(n, [np.nan]))}
        out["linf"] = by
    else:
        gen: dict[str, list] = {}
        for r in ok:
            if r.get("kind") not in GENUS_KINDS or not r["final"].get("strictly_feasible"):
                continue
            tag = f"{r['kind']}_g{r['genus']}_nb{r.get('n_b')}"
            if r["kind"] == "H0":
                tag += f"_{r['family']}"
            gen.setdefault(tag, []).append(r["final"]["area_over_2pi"])
        out["genus"] = {t: {"best_area_over_2pi": min(v), "certified": len(v),
                            "areas_over_2pi": sorted(v)} for t, v in sorted(gen.items())}
        cands = [{"kind": r["kind"], "genus": r["genus"], "r": r["r"],
                  "area_over_2pi": r["final"]["area_over_2pi"]}
                 for r in ok if r.get("kind") in GENUS_KINDS
                 and r["final"].get("strictly_feasible")
                 and r["final"]["area_over_2pi"] < 1.0]
        out["counterexample_candidates"] = cands
        probes = [r for r in ok if r.get("kind") == "SPROBE"]
        if probes:
            out["probes"] = {str(r["genus"]): {k: r[k] for k in
                                               ("peak_rss_mb", "fits", "segments_k64")}
                             for r in probes}
        skipped = [ec.key(r) for r in rs if r.get("status") == "skipped_memory"]
        if skipped:
            out["skipped_memory"] = skipped
        if stage in ("series", "g4more"):
            table = resolution_table()
            out["resolution_table"] = {str(g): {str(nb): a for nb, a in v.items()}
                                       for g, v in table.items()}
            out["extrapolation"] = {str(g): extrapolate(v) for g, v in table.items()}
    return out


def main():
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    grp = ap.add_mutually_exclusive_group(required=True)
    grp.add_argument("--stage", choices=list(STAGES))
    grp.add_argument("--queue", nargs="*", choices=list(STAGES),
                     help=f"stages in order (no names: {' '.join(QUEUE_DEFAULT)})")
    ap.add_argument("--summarize-only", action="store_true")
    ap.add_argument("--dry-run", action="store_true")
    ap.add_argument("--rerun-failed", action="store_true")
    ap.add_argument("--no-wait", action="store_true",
                    help="do not wait for extended_campaign.py / lake / lean to finish")
    ap.add_argument("--poll-s", type=float, default=5.0)
    ap.add_argument("--wait-poll-s", type=float, default=120.0)
    ap.add_argument("--cap-scale", type=float, default=1.0, help="multiply every job cap")
    ap.add_argument("--rss-budget-mb", type=float, default=5000.0,
                    help="admission gate: estimated tree RSS after a start (8 GB host)")
    ap.add_argument("--rss-kill-mb", type=float, default=6000.0,
                    help="hard kill of the youngest job above this tree RSS")
    ap.add_argument("--lp-attempts", type=int, default=3,
                    help="runs per unconverged LP2 job (each resumes from its planes)")
    ap.add_argument("--nlk-args", default="",
                    help="extra arguments for nonlinear_kuratowski_calibration.py")
    args = ap.parse_args()
    stages = [args.stage] if args.stage else (args.queue or QUEUE_DEFAULT)
    if args.dry_run or args.summarize_only:
        b = blockers()
        if b:
            log(f"note: {len(b)} blocking process(es) running now; a real run would wait")
    for stage in stages:
        if not args.summarize_only:
            if not (args.no_wait or args.dry_run):
                wait_clear(args.wait_poll_s)
            run(stage, args)
            if args.dry_run:
                continue
        out = summarize(stage)
        path = BENCH / f"followup_{stage}_summary.json"
        path.write_text(json.dumps(out, indent=1, default=float) + "\n")
        log(f"wrote {path}")


if __name__ == "__main__":
    main()
