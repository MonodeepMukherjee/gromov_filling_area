"""Check of the recursive construction behind the ceiling: f_Q(j n) <= j^2 f_Q(n) + n f_Q(j).

Takes the 41-square disk S whose rim runs twice round C_14 (n = 7) and builds a filling of the cycle
C_{2 j n} with j = 7:

* two copies of S, every square cut into j x j small squares;
* for each of the 14 walls that end on the rim, a slit along one edge which the wall crosses. The
  slit is a cycle of length 2 j = 14 in each copy;
* each pair of slits (one per copy) is filled with one more copy of the 41-square disk, whose rim
  runs once round the first slit and then once round the second.

The result has 2 * 41 * 49 + 14 * 41 = 4592 squares and its rim runs 4 times round C_98, so it uses
1148 squares per turn, against 98 * 48 / 4 = 1176 for the hemisphere. The ratio is 41/42 again. The
script checks that the pieces form a surface with the right rim and that no two rim vertices are
closer than on C_98. Everything is an integer.

    python3 scripts/finsler/verify_composition.py
"""

from __future__ import annotations

import json
from collections import defaultdict, deque
from pathlib import Path

from verify_double_filling import heights

RES = Path(__file__).resolve().parents[2] / "results" / "finsler"


class Glue:
    """Union-find on arbitrary hashable names."""

    def __init__(self):
        self.p = {}

    def find(self, x):
        self.p.setdefault(x, x)
        while self.p[x] != x:
            self.p[x] = self.p[self.p[x]]
            x = self.p[x]
        return x

    def join(self, a, b):
        self.p[self.find(a)] = self.find(b)


def disk(rec):
    """The 41-square disk: squares as 4 vertex ids, rim as a list of vertex ids with their position
    on the cycle, partner of each inner side."""
    n = rec["n"]
    F = [[heights(n, c) for c in q] for q in rec["squares"]]
    ends = defaultdict(list)
    for i, q in enumerate(F):
        for s in range(4):
            ends[frozenset((q[s], q[(s + 1) % 4]))].append((i, s))
    g, partner = Glue(), {}
    for (i, s), (k, t) in ends.values():
        if F[i][s] == F[k][(t + 1) % 4]:
            partner[i, s], partner[k, t] = (k, t), (i, s)
            g.join((i, s), (k, (t + 1) % 4))
            g.join((i, (s + 1) % 4), (k, t))
    sq = [[g.find((i, s)) for s in range(4)] for i in range(len(F))]
    where = {g.find((i, s)): F[i][s] for i in range(len(F)) for s in range(4)}
    step = {sq[i][s]: (sq[i][(s + 1) % 4], (i, s)) for i in range(len(F)) for s in range(4)
            if (i, s) not in partner}
    cyc = {tuple(min((k - p) % (2 * n), (p - k) % (2 * n)) for p in range(2 * n)): k
           for k in range(2 * n)}
    v = next(u for u in step if cyc[where[u]] == 0)
    if cyc[where[step[v][0]]] != 1:  # turn the disk over so that the rim runs upwards
        rec = dict(rec, squares=[q[::-1] for q in rec["squares"]])
        return disk(rec)
    rim = []
    for _ in range(len(step)):
        rim.append((v, cyc[where[v]], step[v][1]))
        v = step[v][0]
    assert v == rim[0][0] and [k for _, k, _ in rim] == [i % (2 * n) for i in range(len(rim))]
    return n, sq, partner, rim


def walls(sq, partner, rim):
    """For each wall that ends on the rim, the inner sides it crosses, in order."""
    out, done = [], set()
    for _, _, side in rim:
        if side in done:
            continue
        path, (i, s) = [], side
        while True:
            t = (s + 2) % 4
            if (i, t) not in partner:
                done.add((i, t))
                break
            path.append((i, t))
            i, s = partner[i, t]
        out.append(path)
    return out


def build(rec, choose=lambda path: path[len(path) // 2]):
    n, sq, partner, rim = disk(rec)
    j, turns = n, len(rim) // (2 * n)
    g, cells = Glue(), []

    def side_points(copy, i, s):
        """The j + 1 points of side s of square i, from corner s to corner s + 1."""
        a = [("grid", copy, i, x, y) for x, y in
             {0: [(x, 0) for x in range(j + 1)], 1: [(j, y) for y in range(j + 1)],
              2: [(j - x, j) for x in range(j + 1)], 3: [(0, j - y) for y in range(j + 1)]}[s]]
        return a

    slits = [choose(p) for p in walls(sq, partner, rim)]
    assert len(slits) == turns * n
    cut = set(slits) | {partner[s] for s in slits}
    for copy in range(turns):
        for i in range(len(sq)):
            cells += [[("grid", copy, i, x, y), ("grid", copy, i, x + 1, y),
                       ("grid", copy, i, x + 1, y + 1), ("grid", copy, i, x, y + 1)]
                      for x in range(j) for y in range(j)]
        for (i, s), (k, t) in partner.items():
            if (i, s) not in cut:
                for a, b in zip(side_points(copy, i, s), reversed(side_points(copy, k, t))):
                    g.join(a, b)
    for e, (i, s) in enumerate(slits):
        k, t = partner[i, s]
        cells += [[("plug", e, v) for v in q] for q in sq]
        for copy in range(turns):
            # The free sides (i, s) and (k, t) of this copy take one turn of the plug's rim, which
            # runs the other way. Gluing side to side (never vertex to vertex) keeps every vertex
            # link connected, also where a slit ends on the outer rim.
            turn = [rim[r % len(rim)][0] for r in range(2 * n * copy, 2 * n * (copy + 1) + 1)][::-1]
            for a, v in zip(side_points(copy, i, s), turn[:j + 1]):
                g.join(a, ("plug", e, v))
            for a, v in zip(side_points(copy, k, t), turn[j:]):
                g.join(a, ("plug", e, v))
    outer = []
    for copy in range(turns):
        for r, (_, k, (i, s)) in enumerate(rim):
            pts = side_points(copy, i, s)
            outer += [(copy, r, x, g.find(p), g.find(q), k * j + x)
                      for x, (p, q) in enumerate(zip(pts, pts[1:]))]
    return n, j, turns, [[g.find(v) for v in q] for q in cells], outer


def check(rec, **kw):
    n, j, turns, cells, outer = build(rec, **kw)
    N = n * j
    use = defaultdict(list)
    for q in cells:
        assert len(set(q)) == 4
        for a, b in zip(q, q[1:] + q[:1]):
            use[frozenset((a, b))].append((a, b))
    free = [d[0] for d in use.values() if len(d) == 1]
    assert all(len(d) == 1 or (len(d) == 2 and d[0] == d[1][::-1]) for d in use.values())
    assert sorted(map(repr, free)) == sorted(repr((a, b)) for *_, a, b, _ in outer)
    assert len(free) == turns * turns * 2 * N
    adj = defaultdict(set)
    for e in use:
        a, b = e
        adj[a].add(b), adj[b].add(a)
    pos = defaultdict(set)
    for *_, a, b, k in outer:
        pos[a].add(k % (2 * N)), pos[b].add((k + 1) % (2 * N))
    assert all(len(p) == 1 for p in pos.values())
    pos = {v: next(iter(p)) for v, p in pos.items()}
    slack = None
    for x, kx in pos.items():
        dist, todo = {x: 0}, deque([x])
        while todo:
            v = todo.popleft()
            for w in adj[v]:
                if w not in dist:
                    dist[w] = dist[v] + 1
                    todo.append(w)
        for y, ky in pos.items():
            d = min((kx - ky) % (2 * N), (ky - kx) % (2 * N))
            s = dist.get(y, 10**9) - d
            slack = s if slack is None else min(slack, s)
    return {"n": N, "squares": len(cells), "turns": turns * turns, "rim_vertices": len(pos),
            "vertices": len(adj), "smallest_distance_minus_cycle_distance": slack}


def main():
    rec = json.loads((RES / "double_filling_n7.json").read_text())
    out = check(rec)
    print(out)
    per, hemi = out["squares"] / out["turns"], out["n"] * (out["n"] - 1) // 2
    assert out["smallest_distance_minus_cycle_distance"] == 0
    assert out["squares"] * 42 == 41 * hemi * out["turns"]
    print(f"{per:g} squares per turn of C_{2 * out['n']}, hemisphere {hemi}, ratio 41/42, "
          "no shortcuts: OK")


if __name__ == "__main__":
    main()
