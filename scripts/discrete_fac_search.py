#!/usr/bin/env python3
"""Counterexample search for Cossarini's discrete filling area conjecture.

Searches wallsystems on orientable surfaces of every genus (see ``src/wallsystem.py``)
for an isometric filling of the 2n-cycle with fewer than n(n-1)/2 crossings.  By
Cossarini (arXiv:2009.02415, Thm 1.1) such a diagram would disprove the filling area
conjecture for self-reverse Finsler metrics in that topological class.

Simulated annealing on the diagram, energy = crossings + lam * (isometry deficit).
Every isometric diagram met is recorded with its genus and area; the best area per
(n, genus) is reported.

    .venv/bin/python3 scripts/discrete_fac_search.py --n 3 4 5 6 --minutes 30
"""

from __future__ import annotations

import argparse
import json
import math
import os
import random
import sys
import time
from multiprocessing import Pool

sys.path.insert(0, os.path.join(os.path.dirname(__file__), "..", "src"))
from wallsystem import Diagram, analyze, pseudoline_disk  # noqa: E402


def walls(D: Diagram):
    return [arc[2] for arc in D.arcs] + D.loops


def new_id(D: Diagram) -> int:
    return max(D.signs, default=-1) + 1


def random_diagram(n: int, rng: random.Random, antipodal: bool) -> Diagram:
    pts = list(range(2 * n))
    if antipodal:
        arcs = [[i, i + n, []] for i in range(n)]
    else:
        rng.shuffle(pts)
        arcs = [[pts[2 * i], pts[2 * i + 1], []] for i in range(n)]
    D = Diagram(n, arcs, [], {})
    for _ in range(rng.randint(0, n * (n - 1) // 2)):
        mv_add(D, rng)
    return D


def mv_add(D: Diagram, rng: random.Random):
    W = walls(D)
    c = new_id(D)
    i, j = rng.randrange(len(W)), rng.randrange(len(W))
    W[i].insert(rng.randint(0, len(W[i])), c)
    W[j].insert(rng.randint(0, len(W[j])), c)
    D.signs[c] = rng.choice((1, -1))


def mv_del(D: Diagram, rng: random.Random):
    if not D.signs:
        return
    c = rng.choice(list(D.signs))
    for w in walls(D):
        while c in w:
            w.remove(c)
    del D.signs[c]
    D.loops = [L for L in D.loops if L]


def mv_move(D: Diagram, rng: random.Random):
    W = [w for w in walls(D) if w]
    if not W:
        return
    w = rng.choice(W)
    c = w.pop(rng.randrange(len(w)))
    w.insert(rng.randint(0, len(w)), c)


def mv_swap_adj(D: Diagram, rng: random.Random):
    W = [w for w in walls(D) if len(w) >= 2]
    if not W:
        return
    w = rng.choice(W)
    i = rng.randrange(len(w) - 1)
    w[i], w[i + 1] = w[i + 1], w[i]


def mv_flip(D: Diagram, rng: random.Random):
    if D.signs:
        c = rng.choice(list(D.signs))
        D.signs[c] = -D.signs[c]


def mv_rematch(D: Diagram, rng: random.Random):
    if len(D.arcs) < 2:
        return
    x, y = rng.sample(range(len(D.arcs)), 2)
    ex, ey = rng.randrange(2), rng.randrange(2)
    D.arcs[x][ex], D.arcs[y][ey] = D.arcs[y][ey], D.arcs[x][ex]


def mv_reverse(D: Diagram, rng: random.Random):
    arc = rng.choice(D.arcs)
    arc[0], arc[1] = arc[1], arc[0]
    arc[2].reverse()


def mv_loop(D: Diagram, rng: random.Random):
    W = walls(D)
    seq = []
    for _ in range(rng.choice((2, 2, 3, 4))):
        c = new_id(D)
        D.signs[c] = rng.choice((1, -1))
        w = rng.choice(W)
        w.insert(rng.randint(0, len(w)), c)
        seq.append(c)
    D.loops.append(seq)


MOVES = [
    (mv_add, 3),
    (mv_del, 3),
    (mv_move, 3),
    (mv_swap_adj, 3),
    (mv_flip, 3),
    (mv_rematch, 1),
    (mv_reverse, 1),
    (mv_loop, 0.5),
]
_TOTAL = sum(w for _, w in MOVES)


def random_move(D: Diagram, rng: random.Random):
    r = rng.random() * _TOTAL
    for f, w in MOVES:
        r -= w
        if r <= 0:
            f(D, rng)
            return
    MOVES[0][0](D, rng)


def energy(D: Diagram, lam: float):
    A = analyze(D)
    return D.area + lam * A.deficit, A


def chain(args):
    n, seed, seconds, lam, T0, T1, start = args
    rng = random.Random(seed)
    if start == "disk":
        D = pseudoline_disk(n)
    else:
        D = random_diagram(n, rng, antipodal=(start == "antipodal"))
    E, A = energy(D, lam)
    best = {}  # genus -> (area, diagram json)
    hemi = n * (n - 1) // 2
    found = []
    t0 = time.monotonic()
    steps = 0
    while True:
        el = time.monotonic() - t0
        if el > seconds:
            break
        T = T0 * (T1 / T0) ** (el / seconds)
        C = D.copy()
        for _ in range(rng.choice((1, 1, 1, 2, 3))):
            random_move(C, rng)
        if C.area > 3 * hemi + 6:
            continue
        E2, A2 = energy(C, lam)
        steps += 1
        if E2 <= E or rng.random() < math.exp(-(E2 - E) / T):
            D, E, A = C, E2, A2
            if A.isometric:
                g = A.genus
                if g not in best or D.area < best[g][0]:
                    best[g] = (D.area, D.to_json())
                if D.area < hemi:
                    found.append(D.to_json())
        # occasional restart from best-known low-energy states keeps chains diverse
    return {
        "n": n,
        "seed": seed,
        "start": start,
        "steps": steps,
        "best": {g: v[0] for g, v in best.items()},
        "best_diagrams": {g: v[1] for g, v in best.items()},
        "counterexamples": found[:5],
    }


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--n", type=int, nargs="+", default=[3, 4, 5, 6])
    ap.add_argument("--minutes", type=float, default=10)
    ap.add_argument("--chains", type=int, default=8, help="chains per n")
    ap.add_argument("--workers", type=int, default=min(4, os.cpu_count() or 1))
    ap.add_argument("--lam", type=float, default=1.5)
    ap.add_argument("--out", default="benchmarks/discrete_fac_search.json")
    a = ap.parse_args()
    jobs = []
    starts = ["random", "antipodal", "disk"]
    for n in a.n:
        for k in range(a.chains):
            jobs.append((n, 1000 * n + k, a.minutes * 60, a.lam, 2.0, 0.05,
                         starts[k % 3]))
    t0 = time.time()
    res = []
    with Pool(a.workers) as p:
        for r in p.imap_unordered(chain, jobs):
            res.append(r)
            write(res, a, t0)  # checkpoint after every chain
    for n, s in sorted(write(res, a, t0).items()):
        bg = dict(sorted(s["best_by_genus"].items()))
        print(f"n={n} hemi={s['hemisphere']} steps={s['steps']} best_by_genus={bg} "
              f"counterexamples={s['counterexamples']}", flush=True)


def write(res, a, t0):
    summary = {}
    for r in res:
        s = summary.setdefault(r["n"], {"hemisphere": r["n"] * (r["n"] - 1) // 2,
                                        "best_by_genus": {}, "counterexamples": 0,
                                        "steps": 0, "chains": 0, "witness": {}})
        s["steps"] += r["steps"]
        s["chains"] += 1
        s["counterexamples"] += len(r["counterexamples"])
        for g, v in r["best"].items():
            cur = s["best_by_genus"].get(g)
            if cur is None or v < cur:
                s["best_by_genus"][g] = v
                s["witness"][g] = r["best_diagrams"][g]
    out = {"wall_seconds": time.time() - t0, "args": vars(a), "summary": summary,
           "runs": [{k: v for k, v in r.items() if k != "best_diagrams"} for r in res]}
    with open(a.out, "w") as f:
        json.dump(out, f, indent=1, default=str)
    return summary

if __name__ == "__main__":
    main()
