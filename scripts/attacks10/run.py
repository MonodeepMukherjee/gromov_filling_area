"""Ten metric searches for a filling of the circle with area below 2*pi.

Piecewise-flat surfaces with one boundary circle. Distances are shortest paths in a
Steiner graph (k points per edge), which only over-estimates true distances, so a coarse
score is optimistic. Every final metric is re-scored on finer graphs.

Score = area / min(d(x,y) / circle_distance(x,y))^2 over boundary graph nodes, i.e. the
area after rescaling until no boundary pair is closer than on the circle of length 2*pi.
"""
import json
import pathlib
import sys

import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import dijkstra

N = 32  # boundary vertices
RINGS = 8


def disk_mesh():
    """Polar triangulation of the unit hemisphere."""
    xyz = [(0.0, 0.0, 1.0)]
    rings = [[0]]
    for r in range(1, RINGS + 1):
        m = N if r >= RINGS // 2 else N // 2
        t = r / RINGS * np.pi / 2
        ring = []
        for i in range(m):
            a = 2 * np.pi * i / m
            ring.append(len(xyz))
            xyz.append((np.sin(t) * np.cos(a), np.sin(t) * np.sin(a), np.cos(t)))
        rings.append(ring)
    tris = []
    for inner, outer in zip(rings, rings[1:]):
        p, q = len(inner), len(outer)
        if p == 1:
            tris += [(inner[0], outer[i], outer[(i + 1) % q]) for i in range(q)]
            continue
        i = j = 0
        while i < p or j < q:
            if j < q and (i >= p or (j + 1) / q <= (i + 1) / p):
                tris.append((inner[i % p], outer[j % q], outer[(j + 1) % q]))
                j += 1
            else:
                tris.append((inner[i % p], outer[j % q], inner[(i + 1) % p]))
                i += 1
    return np.array(xyz), tris, rings[-1]


def refine(xyz, tris):
    """Midpoint-subdivide interior triangles only, to make room for handles."""
    boundary = set(np.where(np.abs(xyz[:, 2]) < 1e-9)[0])
    split = {tuple(sorted(e)) for t in tris if not boundary & set(t)
             for e in ((t[0], t[1]), (t[1], t[2]), (t[2], t[0]))}
    xyz = list(xyz)
    mid = {}
    for e in sorted(split):
        p = xyz[e[0]] + xyz[e[1]]
        mid[e] = len(xyz)
        xyz.append(p / np.linalg.norm(p))
    out = []
    for a, b, c in tris:
        ms = [mid.get(tuple(sorted(e))) for e in ((a, b), (b, c), (c, a))]
        v = [a, b, c]
        n = sum(m is not None for m in ms)
        if n == 0:
            out.append((a, b, c))
        elif n == 3:
            x, y, z = ms
            out += [(a, x, z), (x, b, y), (z, y, c), (x, y, z)]
        else:
            while (ms[0] is None) or (n == 2 and ms[1] is None):
                v, ms = v[1:] + v[:1], ms[1:] + ms[:1]
            a, b, c = v
            if n == 1:
                out += [(a, ms[0], c), (ms[0], b, c)]
            else:
                out += [(a, ms[0], c), (ms[0], ms[1], c), (ms[0], b, ms[1])]
    return np.array(xyz), out


def add_handles(xyz, tris, genus, rng):
    """Remove 2*genus far-apart triangles and glue them in pairs, reversing orientation."""
    bnd = set(np.where(np.abs(xyz[:, 2]) < 1e-9)[0])
    nbr = {}
    for a, b, c in tris:
        for x, y in ((a, b), (b, c), (c, a)):
            nbr.setdefault(x, set()).add(y)
            nbr.setdefault(y, set()).add(x)

    def star(vs):
        s = set(vs)
        for v in vs:
            s |= nbr[v]
        return s

    order = list(range(len(tris)))
    for _ in range(200):
        rng.shuffle(order)
        chosen, used = [], set()
        for i in order:
            t = tris[i]
            if set(t) & (bnd | used):
                continue
            chosen.append(i)
            used |= star(star(t))
            if len(chosen) == 2 * genus:
                break
        if len(chosen) == 2 * genus:
            break
    assert len(chosen) == 2 * genus, "mesh too coarse for this genus"
    remap = {}
    for i, j in zip(chosen[::2], chosen[1::2]):
        a, b, c = tris[i]
        d, e, f = tris[j]
        remap.update({d: a, e: c, f: b})
    drop = set(chosen)
    return [tuple(remap.get(v, v) for v in t) for i, t in enumerate(tris) if i not in drop]


class Surface:
    def __init__(self, genus, seed):
        rng = np.random.default_rng(seed)
        xyz, tris, bring = disk_mesh()
        xyz, tris = refine(xyz, tris)
        # boundary vertices keep the circle parameter i/N
        tris = add_handles(xyz, tris, genus, rng) if genus else tris
        edges = {}
        te = []
        for a, b, c in tris:
            row = []
            for e in ((b, c), (c, a), (a, b)):  # opposite a, b, c
                row.append(edges.setdefault(tuple(sorted(e)), len(edges)))
            te.append(row)
        self.tris = np.array(tris)
        self.te = np.array(te)
        self.edges = np.array(list(edges))
        count = np.bincount(self.te.ravel())
        assert set(count) <= {1, 2} and (count == 1).sum() == N
        verts = np.unique(self.tris)
        assert len(verts) - len(edges) + len(tris) == 1 - 2 * genus
        # start: chord lengths on the hemisphere; glued edges get a short default
        sums, cnt = np.zeros(len(edges)), np.zeros(len(edges))
        for a, b in self.edges:
            k = edges[(a, b)]
            sums[k], cnt[k] = np.linalg.norm(xyz[a] - xyz[b]), 1
        for k, (a, b) in enumerate(self.edges):
            if sums[k] > 0.6:  # glued edge spanning two far-apart sheets
                sums[k] = 0.2
        self.len0 = sums / cnt
        self.angle = {v: i / N for i, v in enumerate(bring)}
        self.rng = rng
        self._graphs = {}

    def graph(self, k):
        if k in self._graphs:
            return self._graphs[k]
        nv = self.edges.max() + 1
        interior = {}

        def node(edge, frac_from_low):
            i = int(round(frac_from_low * (k + 1)))
            a, b = self.edges[edge]
            if i == 0:
                return a
            if i == k + 1:
                return b
            return interior.setdefault((edge, i), nv + len(interior))

        arcs = {}
        for t, (tri, te) in enumerate(zip(self.tris, self.te)):
            pts = {}
            for side in range(3):  # side opposite corner `side`
                e = te[side]
                c1, c2 = (side + 1) % 3, (side + 2) % 3
                if tri[c1] > tri[c2]:
                    c1, c2 = c2, c1
                for i in range(k + 2):
                    s = i / (k + 1)
                    bary = np.zeros(3)
                    bary[c1], bary[c2] = 1 - s, s
                    pts[node(e, s)] = bary
            items = list(pts.items())
            for x in range(len(items)):
                for y in range(x + 1, len(items)):
                    u = items[x][1] - items[y][1]
                    # d^2 = c . (l_a^2, l_b^2, l_c^2)
                    coef = -np.array([u[1] * u[2], u[2] * u[0], u[0] * u[1]])
                    arcs[tuple(sorted((items[x][0], items[y][0])))] = (t, coef)
        pairs = np.array(list(arcs))
        tid = np.array([v[0] for v in arcs.values()])
        coef = np.array([v[1] for v in arcs.values()])
        src, par = [], []
        for v, a in self.angle.items():
            src.append(v)
            par.append(a)
        count = np.bincount(self.te.ravel())
        for e in np.where(count == 1)[0]:
            a, b = self.edges[e]
            pa, pb = self.angle[a], self.angle[b]
            if abs(pa - pb) > 0.5:
                pa, pb = pa + (pa < 0.5), pb + (pb < 0.5)
            for i in range(1, k + 1):
                src.append(node(e, i / (k + 1)))
                par.append((pa + (pb - pa) * i / (k + 1)) % 1)
        n = nv + len(interior)
        index = {tuple(p): i for i, p in enumerate(pairs)}
        par = np.array(par)
        diff = np.abs(par[:, None] - par[None, :])
        circ = 2 * np.pi * np.minimum(diff, 1 - diff)
        np.fill_diagonal(circ, np.inf)
        self._graphs[k] = (n, pairs, tid, coef, np.array(src), circ, index)
        return self._graphs[k]

    def evaluate(self, lengths, k, grad=False, tau=0.01):
        n, pairs, tid, coef, src, circ, index = self.graph(k)
        sq = lengths[self.te] ** 2
        d = np.sqrt(np.maximum((coef * sq[tid]).sum(1), 1e-16))
        m = csr_matrix((np.r_[d, d], (np.r_[pairs[:, 0], pairs[:, 1]],
                                      np.r_[pairs[:, 1], pairs[:, 0]])), shape=(n, n))
        dist, pred = dijkstra(m, indices=src, return_predecessors=True)
        ratio = dist[:, src] / circ
        ratio[~np.isfinite(circ)] = np.inf
        low = ratio.min()
        a, b, c = sq.T
        h = np.maximum(2 * (a * b + b * c + c * a) - a * a - b * b - c * c, 1e-14)
        area = np.sqrt(h).sum() / 4
        score = area / low ** 2
        if not grad:
            return score
        # gradient of log(area) - 2 log(softmin ratio), in squared lengths
        ga = np.stack([b + c - a, c + a - b, a + b - c], 1) / (4 * np.sqrt(h))[:, None]
        g = np.zeros(len(lengths))
        np.add.at(g, self.te, ga / area)
        flat = np.argsort(ratio, axis=None)[:600]
        vals = ratio.ravel()[flat]
        w = np.exp(-(vals - low) / (tau * low))
        keep = w > 1e-3
        flat, vals, w = flat[keep], vals[keep], w[keep] / w[keep].sum()
        use = np.zeros(len(pairs))
        for f, wt in zip(flat, w):
            i, j = divmod(f, len(src))
            v, soft = src[j], wt / (ratio[i, j] * circ[i, j])
            while v != src[i]:
                p = pred[i, v]
                use[index[(p, v) if p < v else (v, p)]] += soft
                v = p
        hit = np.nonzero(use)[0]
        np.add.at(g, self.te[tid[hit]], -2 * (use[hit] / (2 * d[hit]))[:, None] * coef[hit])
        return score, g


def project(surf, lengths):
    """Keep every triangle non-degenerate."""
    for _ in range(20):
        side = lengths[surf.te]
        excess = 2 * side - side.sum(1, keepdims=True) * 0.995
        bad = excess > 0
        if not bad.any():
            return lengths
        factor = np.ones(len(lengths))
        np.minimum.at(factor, surf.te[bad], (1 - excess[bad] / side[bad]).clip(0.8, 1))
        lengths = lengths * factor
    return lengths


def optimise(surf, mode, start, iters, rate):
    i, j = surf.edges.T
    nv = surf.edges.max() + 1
    x = np.zeros(nv if mode == "conformal" else len(start))
    m, v = np.zeros_like(x), np.zeros_like(x)
    best = (np.inf, start)
    for it in range(1, iters + 1):
        if mode == "conformal":
            ln = start * np.exp((x[i] + x[j]) / 2)
        else:
            ln = project(surf, start * np.exp(x))
            x = np.log(ln / start)
        score, gsq = surf.evaluate(ln, 3, grad=True, tau=0.03 * 0.995 ** it + 0.002)
        if score < best[0] and np.all(2 * ln[surf.te] < ln[surf.te].sum(1, keepdims=True)):
            best = (score, ln)
        gl = gsq * 2 * ln ** 2  # d/d(log length)
        if mode == "conformal":
            g = np.zeros(nv)
            np.add.at(g, i, gl / 2)
            np.add.at(g, j, gl / 2)
        else:
            g = gl
        m = 0.8 * m + 0.2 * g
        v = 0.99 * v + 0.01 * g * g
        step = rate * (1 - 0.9 * it / iters)
        x = x - step * m / (1 - 0.8 ** it) / (np.sqrt(v / (1 - 0.99 ** it)) + 1e-8)
    return best[1]


ATTACKS = [
    # name, genus, mode, start, iters
    ("A01_disk_control_conformal", 0, "conformal", "round", 600),
    ("A02_genus1_conformal", 1, "conformal", "round", 600),
    ("A03_genus2_conformal", 2, "conformal", "round", 600),
    ("A04_genus3_conformal", 3, "conformal", "round", 600),
    ("A05_genus1_free_edges", 1, "free", "round", 600),
    ("A06_genus2_free_edges", 2, "free", "round", 600),
    ("A07_genus1_pinched_necks", 1, "free", "pinched", 600),
    ("A08_genus2_random_start", 2, "free", "random", 600),
    ("A09_genus5_conformal", 5, "conformal", "round", 600),
    ("A10_genus2_wide_necks", 2, "free", "wide", 600),
]


def main(which):
    name, genus, mode, kind, iters = ATTACKS[which]
    surf = Surface(genus, seed=1000 + which)
    start = surf.len0.copy()
    glued = start == 0.2
    if kind == "pinched":
        start[glued] *= 0.4
    elif kind == "wide":
        start[glued] *= 2.0
    elif kind == "random":
        start = start * np.exp(surf.rng.normal(0.0, 0.35, len(start)))
    start = project(surf, start)
    first = surf.evaluate(start, 3)
    best = optimise(surf, mode, start, iters, 0.02)
    scores = {f"k{k}": float(surf.evaluate(best, k)) for k in (3, 7, 11)}
    out = dict(name=name, genus=genus, mode=mode, start=kind, iterations=iters,
               start_score_k3=float(first), scores=scores,
               over_2pi_at_k11=scores["k11"] / (2 * np.pi))
    path = pathlib.Path("results/attacks10")
    (path / f"{name}.json").write_text(json.dumps(out, indent=1) + "\n")
    np.savez_compressed(path / f"{name}.npz", lengths=best, tris=surf.tris, edges=surf.edges)
    print(json.dumps(out))


if __name__ == "__main__":
    main(int(sys.argv[1]))
