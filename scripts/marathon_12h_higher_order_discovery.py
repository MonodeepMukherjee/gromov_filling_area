"""Higher-order (non-pair) calibrations in L^inf_n and active geodesic webs.

Parts (each resumable). Records are appended with fsync to
``benchmarks/marathon_12h_higher_order.jsonl``; summary in ``benchmarks/marathon_12h_summary.json``:

``t3``   Non-constant calibrations of 3-anchor curves in ``(R^3, sup)``
         (``higher_order_calibration.dual_bound``): for every cyclic gap class that occurs for
         n in ``--ns``, the best degree-``D`` polynomial 1-form ``alpha`` with
         ``comass(d alpha) <= 1`` for the Hausdorff area of the sup norm. ``int_gamma alpha`` is a
         lower bound for the filling mass of the 3-anchor curve, so (for rectifiable fillings)
         for ``mu_H^2`` of every filling. ``D = 1`` is the constant (pair) calibration.
``lp``   Semi-infinite LP in L^inf_n mixing pair columns ``2 phi (pi - phi)`` with triple
         columns valued by the ``t3`` lower bounds; the triple column's density on a 2-plane
         ``P`` is the Hausdorff density of its projection to ``(R^3, sup)``. Also the pair-only
         LP at the same n, for comparison.
``web``  Active geodesic networks of the best certified discrete fillings (genus 0..3,
         N_b = 48 where available): boundary pairs with ``d_M - d_S1 <= tol`` on the k = 64
         Steiner graph, their arc-length histogram, degree statistics and chord crossings.

The bounds are numerical evidence: comass conditions are checked on finite grids.
"""

from __future__ import annotations

import os

for _v in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS",
           "VECLIB_MAXIMUM_THREADS", "NUMEXPR_NUM_THREADS"):
    os.environ[_v] = "1"

import argparse  # noqa: E402
import json  # noqa: E402
import sys  # noqa: E402
import time  # noqa: E402
import traceback  # noqa: E402
from concurrent.futures import ProcessPoolExecutor, as_completed  # noqa: E402
from datetime import datetime, timezone  # noqa: E402
from pathlib import Path  # noqa: E402

import numpy as np  # noqa: E402

sys.path.insert(0, str(Path(__file__).resolve().parent))

import higher_order_calibration as hoc  # noqa: E402

TWO_PI = 2 * np.pi
OUT = Path("benchmarks/marathon_12h_higher_order.jsonl")
SUMMARY = Path("benchmarks/marathon_12h_summary.json")
REF = {"sixteen_pi_sq_over_27": 16 * np.pi ** 2 / 27, "two_pi_sq_over_3": 2 * np.pi ** 2 / 3,
       "hemisphere_muH": 8.0}


def now() -> str:
    return datetime.now(timezone.utc).isoformat(timespec="seconds")


def log(msg: str) -> None:
    print(f"[{now()}] {msg}", flush=True)


def append(rec: dict) -> None:
    rec["finished_utc"] = now()
    with OUT.open("a") as f:
        f.write(json.dumps(rec) + "\n")
        f.flush()
        os.fsync(f.fileno())


def load() -> list[dict]:
    if not OUT.exists():
        return []
    return [json.loads(s) for s in OUT.read_text().splitlines() if s.strip()]


# --------------------------------------------------------------------------------------
# t3
# --------------------------------------------------------------------------------------

def gap_classes(ns) -> list[tuple[int, int, int, int]]:
    """``(n, g1, g2, g3)`` with canonical gaps; equal angle triples are merged."""
    seen, out = set(), []
    for n in ns:
        for g in sorted({g for _, g in hoc.triples_of(n)}):
            key = tuple(sorted(np.round(np.array(g) / n, 12)))
            if key in seen:
                continue
            seen.add(key)
            out.append((n, *g))
    return out


def t3_job(n, g, D, cfg) -> dict:
    anchors = TWO_PI * np.array([0, g[0], g[0] + g[1]]) / n
    t0 = time.monotonic()
    res = hoc.dual_bound(anchors, D, rounds=cfg["t3_rounds"], check_N=cfg["check_N"],
                         cut_N=cfg["cut_N"], deadline=time.monotonic() + cfg["t3_cap"],
                         log=lambda s: None)
    res.update({"part": "t3", "n": n, "gaps": list(g),
                "angles": [float(x) for x in np.array(g) * TWO_PI / n],
                "constant_bound": float(hoc.constant_bound(anchors)),
                "wall": time.monotonic() - t0})
    return res


def t3_values(recs) -> dict:
    """Best lower bound per angle class, keyed by ``(g1, g2, g3)`` in units of ``2 pi / n``."""
    best = {}
    for r in recs:
        if r.get("part") != "t3" or r.get("status") != "ok":
            continue
        ang = tuple(sorted(np.round(np.array(r["angles"]), 9)))
        # ``constant_bound`` is a direction-sampled LP relaxation (slightly optimistic), so
        # only the grid-checked polynomial bound is used
        b = r["bound"]
        best[ang] = max(best.get(ang, 0.0), b)
    return best


# --------------------------------------------------------------------------------------
# lp
# --------------------------------------------------------------------------------------

def lp_job(n, tvals, cfg) -> dict:
    tri = {}
    for _, g in hoc.triples_of(n):
        ang = tuple(sorted(np.round(np.array(g) * TWO_PI / n, 9)))
        if ang in tvals:
            tri[g] = tvals[ang]
    dl = time.monotonic() + cfg["lp_cap"]
    known = Path("benchmarks/extended_lp_summary.json")
    prior = json.loads(known.read_text())["lp"].get(str(n)) if known.exists() else None
    if cfg.get("skip_pair") and prior:
        pair = {"bound": prior["rectifiable_bound"], "converged": prior["converged"],
                "source": str(known)}
    else:
        pair = hoc.mixed_lp(n, None, np.random.default_rng(n), rounds=cfg["lp_rounds"],
                            log=lambda s: None, deadline=dl)
    mixed = hoc.mixed_lp(n, tri, np.random.default_rng(n), rounds=cfg["lp_rounds"],
                         log=lambda s: None, deadline=dl + cfg["lp_cap"])
    return {"part": "lp", "n": n, "pair_only": pair, "pairs_and_triples": mixed,
            "triple_classes": len(tri), "triple_values": {str(k): v for k, v in tri.items()}}


# --------------------------------------------------------------------------------------
# price: can ANY calibration of 3-coordinate projections help at this n?
# --------------------------------------------------------------------------------------

def triple_ceiling(n: int, g, cfg) -> dict:
    """Upper bound on the sup-norm filling area of the 3-anchor curve with gaps ``g``:
    the best L-BFGS-B disk surface (``linf_multi_point_search``), hemisphere and cone starts."""
    import linf_multi_point_search as lmp
    anchors = TWO_PI * np.array([0, g[0], g[0] + g[1]]) / n
    s = max(1, int(np.ceil(cfg["ceil_M"] / len(lmp.boundary_breaks(anchors)))))
    runs = [lmp.disk_job((anchors, s, cfg["ceil_R"], cfg["ceil_maxiter"], st))
            for st in ("hemisphere", "cone")]
    return {"gaps": list(g), "ceiling": min(r["min_area"] for r in runs),
            "runs": [{k: r[k] for k in ("start", "M", "R", "min_area", "nit", "seconds")}
                     for r in runs]}


def price_job(n, tvals, cfg) -> dict:
    tri = {}
    for _, g in hoc.triples_of(n):
        ang = tuple(sorted(np.round(np.array(g) * TWO_PI / n, 9)))
        if ang in tvals:
            tri[g] = tvals[ang]
    ceil = {str(g): triple_ceiling(n, g, cfg) for g in tri}
    mixed = hoc.mixed_lp(n, tri, np.random.default_rng(n), rounds=cfg["lp_rounds"],
                         log=lambda s: None, deadline=time.monotonic() + cfg["lp_cap"])
    verdict = {}
    for g, c in ceil.items():
        p = mixed["triple_price_by_gaps"].get(g)
        verdict[g] = {"lower_bound_D4": tri[eval(g)], "ceiling": c["ceiling"], "price": p,
                      "headroom_ceiling_vs_price": None if p is None else c["ceiling"] - p,
                      "cannot_help": None if p is None else bool(c["ceiling"] < p)}
    return {"part": "price", "n": n, "lp": mixed, "ceilings": ceil, "verdict": verdict}


# --------------------------------------------------------------------------------------
# web
# --------------------------------------------------------------------------------------

def best_records() -> list[tuple[str, dict]]:
    out = []
    srcs = {"marathon": Path("benchmarks/marathon_24h_discovery.jsonl"),
            "extended": Path("benchmarks/extended_genus.jsonl")}
    recs = []
    for name, p in srcs.items():
        for s in p.read_text().splitlines():
            if s.strip():
                r = json.loads(s)
                if (r.get("status") == "ok" and "final_edge_lengths" in r
                        and r.get("final", {}).get("strictly_feasible")):
                    recs.append((name, r))
    for genus in range(4):
        cands = [(nm, r) for nm, r in recs if r.get("genus") == genus]
        by_nb = {}
        for nm, r in cands:
            by_nb.setdefault(len(r["final_edge_lengths"]), []).append((nm, r))
        for _, lst in by_nb.items():
            out.append(min(lst, key=lambda t: t[1]["final"]["area_over_2pi"]))
    return out


def mesh_for(genus: int, n_edges: int):
    import midpoint_subdivision_sprint as mss
    from explore_genus2 import build_mesh
    coarse = build_mesh(genus, n_b=24)
    if len(coarse.edges) == n_edges:
        return coarse
    fine, _ = mss.subdivide_metric(coarse, np.ones(len(coarse.edges)))
    assert len(fine.edges) == n_edges, (genus, n_edges, len(fine.edges))
    return fine


def crossings(chords: list[tuple[int, int]]) -> int:
    c = 0
    for a in range(len(chords)):
        i, j = chords[a]
        for b in range(a + 1, len(chords)):
            k, m = chords[b]
            if len({i, j, k, m}) < 4:
                continue
            c += (i < k < j) != (i < m < j)
    return c


def web_job(src: str, rec: dict, cfg) -> dict:
    import midpoint_subdivision_sprint as mss
    genus = rec["genus"]
    ell = np.array(rec["final_edge_lengths"])
    mesh = mesh_for(genus, len(ell))
    nb = len(mesh.boundary)
    pd = mss.LeanPathDistance(mesh, cfg["web_k"])
    d = pd(ell)
    # d_M <= d_S1 always holds (the boundary arc is a path), so d_M = d_S1 for every pair of
    # an isometric filling. The informative web is the set of pairs joined by a tight path
    # through the interior: penalize Steiner segments with both ends on the boundary circle
    # and recompute distances.
    from scipy.sparse.csgraph import shortest_path
    V, k = mesh.n_vertices, cfg["web_k"]
    bnode = np.zeros(pd.n_nodes, bool)
    bnode[pd.bnd] = True
    for e in np.flatnonzero(mesh.bnd_edge_mask):
        bnode[V + e * k: V + (e + 1) * k] = True
    g = pd.graph
    rows = np.repeat(np.arange(g.shape[0]), np.diff(g.indptr))
    both = bnode[rows] & bnode[g.indices]
    g.data[both] *= cfg["web_penalty"]
    dist = shortest_path(g, method="D", directed=True, indices=pd.bnd)
    d_int = dist[pd.ii, pd.bnd[pd.jj]]
    slack = d_int - pd.target
    sep = np.minimum(pd.jj - pd.ii, nb - (pd.jj - pd.ii))
    out = {"part": "web", "source": src, "genus": genus, "n_b": nb,
           "area_over_2pi": rec["final"]["area_over_2pi"], "k": cfg["web_k"],
           "boundary_penalty": cfg["web_penalty"],
           "max_violation_dM": float(max(0.0, (pd.target - d).max())),
           "min_slack": float(slack.min()), "levels": {},
           # interior slack d_int - d_S1 per boundary separation s (steps of 2 pi / N_b)
           "slack_by_sep": {str(s_): [float(slack[sep == s_].min()),
                                      float(np.median(slack[sep == s_]))]
                            for s_ in range(1, nb // 2 + 1)}}
    for tol in cfg["web_tols"]:
        act = slack <= tol
        ch = [(int(i), int(j)) for i, j in zip(pd.ii[act], pd.jj[act])]
        deg = np.bincount(np.r_[pd.ii[act], pd.jj[act]], minlength=nb)
        hist = np.bincount(sep[act], minlength=nb // 2 + 1)
        out["levels"][str(tol)] = {
            "active_pairs": int(act.sum()), "of_pairs": int(len(act)),
            "sep_histogram": hist.tolist(),
            "antipodal_active": int(hist[nb // 2]), "antipodal_total": nb // 2,
            "min_degree": int(deg.min()), "max_degree": int(deg.max()),
            "mean_degree": float(deg.mean()),
            "nonadjacent_active": int((sep[act] > 1).sum()),
            "chord_crossings": crossings([c for c, s in zip(ch, sep[act]) if s > 1]),
            "min_nonadjacent_sep": int(sep[act][sep[act] > 1].min()) if (sep[act] > 1).any()
            else None,
        }
    return out


# --------------------------------------------------------------------------------------
# runner
# --------------------------------------------------------------------------------------

def _run(kind, args, cfg):
    t0 = time.monotonic()
    try:
        if kind == "t3":
            n, g, D = args
            rec = t3_job(n, g, D, cfg)
        elif kind == "web":
            rec = web_job(*args, cfg)
        elif kind == "price":
            rec = price_job(*args, cfg)
        else:
            rec = lp_job(*args, cfg)
        rec["status"] = "ok"
    except Exception:  # noqa: BLE001
        rec = {"part": kind, "args": repr(args), "status": "error",
               "traceback": traceback.format_exc()}
    rec["seconds"] = time.monotonic() - t0
    return rec


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--part", choices=["t3", "lp", "web", "price", "summary"], required=True)
    ap.add_argument("--ns", type=int, nargs="+", default=[3, 5, 7, 9, 11, 13])
    ap.add_argument("--degrees", type=int, nargs="+", default=[2, 4, 6])
    ap.add_argument("--workers", type=int, default=2)
    ap.add_argument("--t3-cap", type=float, default=3600.0)
    ap.add_argument("--lp-cap", type=float, default=3600.0)
    ap.add_argument("--skip-pair", action="store_true",
                    help="reuse pair-only LP values from extended_lp_summary.json")
    a = ap.parse_args()
    cfg = {"t3_rounds": 80, "check_N": 33, "cut_N": 17, "t3_cap": a.t3_cap,
           "lp_rounds": 400, "lp_cap": a.lp_cap, "skip_pair": a.skip_pair, "web_k": 64,
           "web_tols": [1e-8, 1e-6, 1e-4, 1e-3, 1e-2], "web_penalty": 10.0,
           "ceil_M": 48, "ceil_R": 8, "ceil_maxiter": 6000}
    done = load()
    if a.part == "summary":
        write_summary(done)
        return
    jobs = []
    if a.part == "t3":
        have = {(r["n"], tuple(r["gaps"]), r["D"]) for r in done
                if r.get("part") == "t3" and r.get("status") == "ok"}
        for D in a.degrees:
            for n, *g in gap_classes(a.ns):
                if (n, tuple(g), D) not in have:
                    jobs.append(("t3", (n, tuple(g), D)))
    elif a.part in ("lp", "price"):
        tv = t3_values(done)
        log(f"triple classes with values: {len(tv)}")
        for n in a.ns:
            jobs.append((a.part, (n, tv)))
    else:
        for src, rec in best_records():
            jobs.append(("web", (src, rec)))
    log(f"part {a.part}: {len(jobs)} jobs, {a.workers} workers")
    with ProcessPoolExecutor(a.workers) as ex:
        futs = {ex.submit(_run, k, ar, cfg): (k, ar) for k, ar in jobs}
        for f in as_completed(futs):
            rec = f.result()
            append(rec)
            if rec["status"] != "ok":
                log(f"ERROR {futs[f][0]}: {rec['traceback'][-300:]}")
            elif rec["part"] == "t3":
                log(f"t3 n={rec['n']} gaps={rec['gaps']} D={rec['D']} bound={rec['bound']:.5f}"
                    f" const={rec['constant_bound']:.5f} ratio={rec['check_ratio']:.5f}"
                    f" {rec['seconds']:.0f}s")
            elif rec["part"] == "price":
                for g, v in rec["verdict"].items():
                    log(f"price n={rec['n']} gaps={g} D4={v['lower_bound_D4']:.5f} "
                        f"ceiling={v['ceiling']:.5f} price={v['price']} "
                        f"cannot_help={v['cannot_help']}")
            elif rec["part"] == "lp":
                log(f"lp n={rec['n']} pairs {rec['pair_only']['bound']:.5f} "
                    f"pairs+triples {rec['pairs_and_triples']['bound']:.5f}")
            else:
                lv = rec["levels"]["1e-06"]
                log(f"web g={rec['genus']} N_b={rec['n_b']} area={rec['area_over_2pi']:.5f} "
                    f"active(1e-6)={lv['active_pairs']} antipodal={lv['antipodal_active']}"
                    f"/{lv['antipodal_total']} crossings={lv['chord_crossings']}")
    write_summary(load())


def write_summary(recs) -> None:
    t3 = {}
    for r in recs:
        if r.get("part") == "t3" and r.get("status") == "ok":
            key = f"n={r['n']} gaps={tuple(r['gaps'])}"
            e = t3.setdefault(key, {"angles": r["angles"],
                                    "constant_bound": r["constant_bound"], "by_degree": {}})
            e["by_degree"][str(r["D"])] = {"bound": r["bound"], "check_ratio": r["check_ratio"],
                                          "objective": r["objective"]}
    lp = {}
    for r in recs:
        if r.get("part") == "lp" and r.get("status") == "ok":
            lp[str(r["n"])] = {"pair_only": r["pair_only"]["bound"],
                               "pairs_and_triples": r["pairs_and_triples"]["bound"],
                               "converged": [r["pair_only"]["converged"],
                                             r["pairs_and_triples"]["converged"]],
                               "triple_weight_by_gaps":
                                   r["pairs_and_triples"]["triple_weight_by_gaps"]}
    web = [{k: r.get(k) for k in ("source", "genus", "n_b", "area_over_2pi", "min_slack",
                                  "slack_by_sep", "levels")}
           for r in recs if r.get("part") == "web" and r.get("status") == "ok"]
    price = {str(r["n"]): {"verdict": r["verdict"], "lp_bound": r["lp"]["bound"],
                           "converged": r["lp"]["converged"]}
             for r in recs if r.get("part") == "price" and r.get("status") == "ok"}
    SUMMARY.write_text(json.dumps({"generated_utc": now(), "reference": REF, "t3": t3,
                                   "lp": lp, "web": web, "price": price,
                                   "errors": sum(r.get("status") == "error" for r in recs)},
                                  indent=1))
    log(f"summary -> {SUMMARY}")


if __name__ == "__main__":
    main()
