#!/usr/bin/env python3
"""Parallel driver for scripts/wallenum.c: exact minimum area of isometric wallsystem
fillings of the 2n-cycle, by genus, over *all* orientable diagrams with <= max_c
crossings and <= loops closed walls.

    .venv/bin/python3 scripts/discrete_fac_exact.py --n 4 --max-c 7 --loops 2
"""

from __future__ import annotations

import argparse
import json
import os
import subprocess
import sys
import threading
import time
from concurrent.futures import ThreadPoolExecutor, as_completed

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from discrete_fac_exhaustive import canon_matching, perfect_matchings  # noqa: E402

BIN = os.path.join(HERE, "..", "build", "wallenum")


def build():
    os.makedirs(os.path.dirname(BIN), exist_ok=True)
    subprocess.run(["cc", "-O3", "-o", BIN, os.path.join(HERE, "wallenum.c")], check=True)


def run(job):
    n, C, m, nl, prune = job
    args = [BIN, str(n), str(C), str(nl), str(prune)]
    for a, b in m:
        args += [str(a), str(b)]
    t = time.time()
    out = subprocess.run(args, capture_output=True, text=True, check=True).stdout.split()
    cnt, iso, viol = int(out[0]), int(out[1]), int(out[2])
    genus = {int(x.split(":")[0]): int(x.split(":")[1]) for x in out[3:]}
    return {"C": C, "matching": m, "loops": nl, "count": cnt, "iso": iso,
            "lemma_violations": viol, "genus": genus, "sec": time.time() - t}


def job_key(C, m, nl):
    return (C, tuple(tuple(p) for p in m), nl)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--n", type=int, required=True)
    ap.add_argument("--max-c", type=int, required=True)
    ap.add_argument("--min-c", type=int, default=0)
    ap.add_argument("--loops", type=int, default=0)
    ap.add_argument("--no-prune", action="store_true")
    ap.add_argument("--no-turn", action="store_true", help="disable turning-path pruning")
    ap.add_argument("--workers", type=int, default=min(4, os.cpu_count() or 1))
    ap.add_argument("--out", default=None)
    ap.add_argument("--partial", default=None,
                    help="JSONL checkpoint of finished jobs (default: <out>.partial.jsonl); "
                         "jobs already in it are skipped on restart")
    a = ap.parse_args()
    build()
    n, n2 = a.n, 2 * a.n
    classes = {}
    for m in perfect_matchings(list(range(n2))):
        classes.setdefault(canon_matching(m, n2), m)
    reps = [list(k) for k in classes]
    level = 0 if a.no_prune else (1 if a.no_turn else 2)
    jobs = [(n, C, m, nl, level)
            for C in range(a.min_c, a.max_c + 1) for m in reps
            for nl in range(a.loops + 1) if nl <= C]
    # biggest first for load balance
    jobs.sort(key=lambda j: -(j[1] * 10 + j[3]))
    partial = a.partial or (a.out + ".partial.jsonl" if a.out else None)
    res, done = [], set()
    if partial and os.path.exists(partial):
        with open(partial) as f:
            for line in f:
                if line.strip():
                    r = json.loads(line)
                    r["genus"] = {int(g): c for g, c in r["genus"].items()}
                    res.append(r)
                    done.add(job_key(r["C"], r["matching"], r["loops"]))
    todo = [j for j in jobs if job_key(j[1], j[2], j[3]) not in done]
    print(f"{len(jobs)} jobs, {len(jobs) - len(todo)} restored from checkpoint",
          file=sys.stderr, flush=True)
    t0 = time.time()
    lock = threading.Lock()
    with ThreadPoolExecutor(a.workers) as ex:
        for fut in as_completed([ex.submit(run, j) for j in todo]):
            r = fut.result()
            with lock:
                res.append(r)
                if partial:
                    with open(partial, "a") as f:
                        f.write(json.dumps(r) + "\n")
    min_by_genus, iso_by = {}, {}
    total, viol = 0, 0
    for r in res:
        total += r["count"]
        viol += r["lemma_violations"]
        for g, c in r["genus"].items():
            if g not in min_by_genus or r["C"] < min_by_genus[g]:
                min_by_genus[g] = r["C"]
            key = f"C={r['C']},g={g}"
            iso_by[key] = iso_by.get(key, 0) + c
    out = {"n": n, "hemisphere": n * (n - 1) // 2, "crossings": [a.min_c, a.max_c],
           "max_loops": a.loops, "pruning_level": level,
           "matching_classes": len(reps), "diagrams_checked": total,
           "min_isometric_area_by_genus": dict(sorted(min_by_genus.items())),
           "isometric_counts": dict(sorted(iso_by.items())),
           "lemma_violations": viol, "seconds": round(time.time() - t0, 1)}
    print(json.dumps(out))
    if a.out:
        out["jobs"] = res
        with open(a.out, "w") as f:
            json.dump(out, f, indent=1)


if __name__ == "__main__":
    main()
