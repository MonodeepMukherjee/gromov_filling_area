#!/usr/bin/env python3
"""Exhaustive verification of the discrete filling area conjecture for small n.

Enumerates *every* orientable wallsystem with ``n`` boundary walls, up to ``loops``
closed walls, and exactly ``C`` crossings (all genera, self-crossings and repeated
crossings allowed), and reports the minimum number of crossings of an isometric
filling of the 2n-cycle, per genus.

Pruning uses the side-path lemma (valid for two-sided walls, i.e. orientable M):
walking along one side of a wall from endpoint a to endpoint b crosses each wall that
meets it once per crossing and joins boundary segments s_a and s_(b-1) (other side:
s_(a-1), s_b).  Hence  deg(w) >= L(k)  with  k = circ(a, b),

    L(n) = n - 1,   L(k) = k + 1  (k <= n - 1).

``--check-lemma`` disables the pruning and asserts the lemma on every isometric diagram.

    .venv/bin/python3 scripts/discrete_fac_exhaustive.py --n 4 --max-c 5 --loops 1
"""

from __future__ import annotations

import argparse
import itertools
import json
import os
import sys
import time
from multiprocessing import Pool

sys.path.insert(0, os.path.join(os.path.dirname(__file__), "..", "src"))
from wallsystem import Diagram, analyze, circ  # noqa: E402


def perfect_matchings(pts):
    if not pts:
        yield []
        return
    a = pts[0]
    for i in range(1, len(pts)):
        rest = pts[1:i] + pts[i + 1:]
        for m in perfect_matchings(rest):
            yield [(a, pts[i])] + m


def canon_matching(m, n2):
    best = None
    for r in range(n2):
        for refl in (False, True):
            f = (lambda x: (r - x) % n2) if refl else (lambda x: (x + r) % n2)
            key = tuple(sorted(tuple(sorted((f(a), f(b)))) for a, b in m))
            if best is None or key < best:
                best = key
    return best


def L(k, n):
    return n - 1 if k == n else k + 1


def slot_pairings(m):
    """Perfect matchings of range(m) (as list of pairs, first < second)."""
    yield from perfect_matchings(list(range(m)))


def compositions(total, mins):
    if len(mins) == 1:
        if total >= mins[0]:
            yield (total,)
        return
    for x in range(mins[0], total - sum(mins[1:]) + 1):
        for rest in compositions(total - x, mins[1:]):
            yield (x,) + rest


def job(args):
    n, C, matching, n_loops, prune = args
    n2 = 2 * n
    gaps = [circ(a, b, n2) for a, b in matching]
    mins = [L(k, n) if prune else 0 for k in gaps] + [1] * n_loops
    best = {}
    count = 0
    lemma_viol = 0
    witness = {}
    pairings = None
    for degs in compositions(2 * C, mins):
        if pairings is None or len(pairings[0]) * 2 != 2 * C:
            pairings = list(slot_pairings(2 * C)) if C > 0 else [[]]
        # slot s belongs to wall wall_of[s]
        bounds = list(itertools.accumulate((0,) + degs))
        for P in pairings:
            lab = [0] * (2 * C)
            for cid, (s, t) in enumerate(P):
                lab[s] = cid
                lab[t] = cid
            seqs = [lab[bounds[i]:bounds[i + 1]] for i in range(len(degs))]
            arcs = [[a, b, seqs[i]] for i, (a, b) in enumerate(matching)]
            loops = seqs[n:]
            for sg in itertools.product((1, -1), repeat=C):
                if C and sg[0] == -1 and not loops and False:
                    continue
                D = Diagram(n, arcs, loops, dict(enumerate(sg)))
                A = analyze(D)
                count += 1
                if A.isometric:
                    g = A.genus
                    if g not in best or C < best[g]:
                        best[g] = C
                        witness[g] = D.to_json()
                    if not prune:
                        for i, k in enumerate(gaps):
                            if degs[i] < L(k, n):
                                lemma_viol += 1
    return {"n": n, "C": C, "matching": matching, "loops": n_loops,
            "count": count, "best": best, "lemma_violations": lemma_viol,
            "witness": witness}


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--n", type=int, default=4)
    ap.add_argument("--max-c", type=int, default=None)
    ap.add_argument("--loops", type=int, default=0)
    ap.add_argument("--check-lemma", action="store_true")
    ap.add_argument("--workers", type=int, default=min(4, os.cpu_count() or 1))
    ap.add_argument("--out", default=None)
    a = ap.parse_args()
    n = a.n
    hemi = n * (n - 1) // 2
    max_c = hemi - 1 if a.max_c is None else a.max_c
    n2 = 2 * n
    classes = {}
    for m in perfect_matchings(list(range(n2))):
        classes.setdefault(canon_matching(m, n2), m)
    reps = [list(k) for k in classes]
    jobs = []
    for C in range(0, max_c + 1):
        for m in reps:
            for nl in range(a.loops + 1):
                if nl > C:  # each loop needs a crossing; 2 slots per crossing
                    continue
                jobs.append((n, C, m, nl, not a.check_lemma))
    t0 = time.time()
    # Checkpoint: each finished job is appended to <out>.partial.jsonl and skipped on
    # restart, so a crash loses at most the jobs in flight.
    partial = a.out + ".partial.jsonl" if a.out else None
    res, done = [], set()
    if partial and os.path.exists(partial):
        with open(partial) as f:
            for line in f:
                try:
                    r = json.loads(line)
                except json.JSONDecodeError:
                    continue  # torn last line from a crash
                r["best"] = {int(g): c for g, c in r["best"].items()}
                r["witness"] = {int(g): w for g, w in r["witness"].items()}
                key = (r["C"], tuple(map(tuple, r["matching"])), r["loops"])
                if key not in done:
                    done.add(key)
                    res.append(r)
    todo = [j for j in jobs if (j[1], tuple(map(tuple, j[2])), j[3]) not in done]
    with Pool(a.workers) as p:
        for r in p.imap_unordered(job, todo, chunksize=1):
            res.append(r)
            if partial:
                with open(partial, "a") as f:
                    f.write(json.dumps(r) + "\n")
    best = {}
    total = 0
    viol = 0
    wit = {}
    for r in res:
        total += r["count"]
        viol += r["lemma_violations"]
        for g, c in r["best"].items():
            if g not in best or c < best[g]:
                best[g] = c
                wit[g] = r["witness"][g]
    out = {"n": n, "hemisphere": hemi, "max_crossings": max_c, "loops": a.loops,
           "lemma_pruning": not a.check_lemma, "matching_classes": len(reps),
           "diagrams_checked": total, "min_isometric_area_by_genus": best,
           "lemma_violations": viol, "seconds": time.time() - t0, "witness": wit}
    print(json.dumps({k: v for k, v in out.items() if k != "witness"}))
    if a.out:
        with open(a.out, "w") as f:
            json.dump(out, f, indent=1)


if __name__ == "__main__":
    main()
