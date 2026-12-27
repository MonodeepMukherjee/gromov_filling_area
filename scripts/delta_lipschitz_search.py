"""Search for cheap delta-Lipschitz fillings of the circle, genus 0-3.

A piecewise flat surface M whose rim has length 2 pi is a delta-Lipschitz filling for
delta(M) = min d_M(a, b) / d_circle(a, b). By the scaling law (visualizations/delta_lipschitz),
M gives a counterexample to Gromov's conjecture as soon as

    Q(M) = Area(M) / (2 pi delta(M)^2) < 1.

So no constraint on shortcuts is needed: Q is minimised over all interior edge lengths.

Distances are shortest paths in a graph with Steiner points on the edges. Such paths really
exist on M, so the graph overestimates distances and delta, and the reported Q is a LOWER
estimate of the true Q. A value >= 1 therefore excludes that surface; a value slightly below 1
would have to be refined before it meant anything.

Usage: memguard.py --max-gb 3 -- .venv/bin/python3 scripts/delta_lipschitz_search.py
"""
import argparse
import json
import math
import os
import time
from concurrent.futures import ProcessPoolExecutor

import numba as nb
import numpy as np

OUT = "results/delta_lipschitz"


# ---------------------------------------------------------------- meshes
def hex_disk(m):
    """Hexagonal disk with m rings. Returns (ring, position) per vertex and the triangles."""
    pol = [(0, 0)] + [(r, k) for r in range(1, m + 1) for k in range(6 * r)]
    idx = {p: i for i, p in enumerate(pol)}
    v = lambda r, k: 0 if r == 0 else idx[(r, k % (6 * r))]
    tri = []
    for r in range(1, m + 1):
        for s in range(6):
            for j in range(r):
                o, i = s * r + j, s * (r - 1) + j
                tri.append((v(r - 1, i), v(r, o), v(r, o + 1)))
                if j < r - 1:
                    tri.append((v(r - 1, i), v(r, o + 1), v(r - 1, i + 1)))
    return pol, np.array(tri)


def positions(m, pol, cap=math.pi / 2):
    """Vertices on the spherical cap of angle `cap`, scaled so that the rim has length 2 pi."""
    R = 1 / math.sin(cap)
    out = []
    for r, k in pol:
        p, t = cap * r / m, (2 * math.pi * k / (6 * r) if r else 0.0)
        out.append((R * math.sin(p) * math.cos(t), R * math.sin(p) * math.sin(t),
                    R * math.cos(p)))
    return np.array(out), R


def link(tri, v):
    """Neighbours of the interior vertex v in cyclic order (counterclockwise)."""
    nxt = {}
    for t in tri:
        if v in t:
            i = list(t).index(v)
            nxt[t[(i + 1) % 3]] = t[(i + 2) % 3]
    c = [min(nxt)]
    while len(c) < len(nxt):
        c.append(nxt[c[-1]])
    return c


class Surface:
    """A cap with g handles. Each handle removes two vertex stars and glues their links with
    opposite orientations, so the result is orientable. `throat` < 1 first shrinks the holes."""

    def __init__(self, m, cap, handles, throat=1.0):
        pol, tri = hex_disk(m)
        self.m, self.pol, self.handles = m, pol, handles
        self.xyz, R = positions(m, pol, cap)
        idx = {p: i for i, p in enumerate(pol)}
        rep = np.arange(len(pol))
        gone, self.links = [], []
        for a, b, tw in handles:
            la, lb = link(tri, idx[a]), link(tri, idx[b])
            assert len(la) == len(lb) == 6 and not set(la) & set(lb)
            for c, ring in ((idx[a], la), (idx[b], lb)):
                for v in ring:
                    y = self.xyz[c] + throat * (self.xyz[v] - self.xyz[c])
                    self.xyz[v] = y * R / np.linalg.norm(y)
            for i in range(6):
                rep[lb[i]] = la[(tw - i) % 6]
            gone += [idx[a], idx[b]]
            self.links.append((la, [lb[(tw - i) % 6] for i in range(6)]))
        self.tri_pos = np.array([t for t in tri if not set(t) & set(gone)])
        t = rep[self.tri_pos]
        used = np.unique(t)
        new = -np.ones(len(pol), int)
        new[used] = np.arange(len(used))
        self.tri = new[t]
        self.nv = len(used)
        # Two edges are the same exactly when the gluing of a pair of links identifies them.
        # (Two different edges may join the same pair of glued vertices.)
        glue = {}
        for la, lb in self.links:
            for i in range(6):
                p, q = lb[i], lb[(i + 1) % 6]
                glue[(min(p, q), max(p, q))] = tuple(sorted((la[i], la[(i + 1) % 6])))
        ed, x0 = {}, []
        self.te = np.zeros_like(self.tri)
        for f, (tn, tp) in enumerate(zip(self.tri, self.tri_pos)):
            assert len(set(tn)) == 3
            for k in range(3):
                i, j = (k + 1) % 3, (k + 2) % 3
                key = (min(tp[i], tp[j]), max(tp[i], tp[j]))
                key = glue.get(key, key)
                c = np.linalg.norm(self.xyz[tp[i]] - self.xyz[tp[j]])
                L = 2 * R * math.asin(min(1.0, c / 2 / R))
                if key not in ed:
                    ed[key] = len(x0)
                    x0.append([])
                x0[ed[key]].append(L)
                self.te[f, k] = ed[key]
        self.edges = list(ed)
        self.rim = np.array([new[idx[(m, k)]] for k in range(6 * m)])
        rp = [idx[(m, k)] for k in range(6 * m)]
        self.rim_e = np.array([ed[tuple(sorted((rp[k], rp[(k + 1) % (6 * m)])))]
                               for k in range(6 * m)])
        x = np.array([np.mean(v) for v in x0])
        x[self.rim_e] = 2 * math.pi / (6 * m)
        self.x0 = x ** 2
        self.chi = self.nv - len(self.edges) + len(self.tri)

    def graph(self, s):
        """Steiner graph with s points inside each edge. The squared length of an arc in a flat
        triangle is linear in the squared edge lengths: sum_k C[arc, k] * x[E[arc, k]]."""
        nv, nn = self.nv, self.nv + s * len(self.edges)
        arcs = {}
        for f in range(len(self.tri)):
            t, te = self.tri[f], self.te[f]
            pts = [(t[i], np.eye(3)[i], -1) for i in range(3)]
            for k in range(3):
                i, j = (k + 1) % 3, (k + 2) % 3
                if t[i] > t[j]:
                    i, j = j, i
                for q in range(s):
                    b = np.zeros(3)
                    b[j] = (q + 1) / (s + 1)
                    b[i] = 1 - b[j]
                    pts.append((nv + s * te[k] + q, b, k))
            for a in range(len(pts)):
                for b in range(a):
                    w = pts[a][1] - pts[b][1]
                    c = np.array([-w[1] * w[2], -w[0] * w[2], -w[0] * w[1]])
                    p, q = pts[a][0], pts[b][0]
                    zero = np.flatnonzero((pts[a][1] < 1e-12) & (pts[b][1] < 1e-12))
                    key = (min(p, q), max(p, q), -1 - te[zero[0]] if len(zero) else f)
                    arcs[key] = (te, c)
        P = np.array([k[:2] for k in arcs])
        E = np.array([v[0] for v in arcs.values()])
        C = np.array([v[1] for v in arcs.values()])
        n = len(P)
        src = np.concatenate([P[:, 0], P[:, 1]])
        dst = np.concatenate([P[:, 1], P[:, 0]])
        o = np.argsort(src, kind="stable")
        ptr = np.searchsorted(src[o], np.arange(nn + 1))
        rim, th = [], []
        h = 2 * math.pi / len(self.rim)
        for k, e in enumerate(self.rim_e):
            a, b = self.rim[k], self.rim[(k + 1) % len(self.rim)]
            rim.append(a)
            th.append(k * h)
            for q in range(s):
                q1 = q if a < b else s - 1 - q
                rim.append(nv + s * e + q1)
                th.append((k + (q + 1) / (s + 1)) * h)
        return dict(E=E, C=C, ptr=ptr, dst=dst[o], arc=np.concatenate([np.arange(n)] * 2)[o],
                    rim=np.array(rim), th=np.array(th), nn=nn)


# ---------------------------------------------------------------- distances
@nb.njit(cache=True)
def dijkstra(src, ptr, dst, arc, w, dist, pred, order):
    n = len(ptr) - 1
    dist[:] = np.inf
    pred[:] = -1
    done = np.zeros(n, nb.boolean)
    hk = np.empty(len(dst) + 1)
    hv = np.empty(len(dst) + 1, nb.int64)
    size, cnt = 1, 0
    hk[0], hv[0] = 0.0, src
    dist[src] = 0.0
    while size:
        v = hv[0]
        size -= 1
        k, x = hk[size], hv[size]
        i = 0
        while True:
            c = 2 * i + 1
            if c >= size:
                break
            if c + 1 < size and hk[c + 1] < hk[c]:
                c += 1
            if hk[c] >= k:
                break
            hk[i], hv[i] = hk[c], hv[c]
            i = c
        hk[i], hv[i] = k, x
        if done[v]:
            continue
        done[v] = True
        order[cnt] = v
        cnt += 1
        for j in range(ptr[v], ptr[v + 1]):
            u, d = dst[j], dist[v] + w[arc[j]]
            if d < dist[u]:
                dist[u] = d
                pred[u] = j
                i = size
                size += 1
                while i and hk[(i - 1) // 2] > d:
                    hk[i], hv[i] = hk[(i - 1) // 2], hv[(i - 1) // 2]
                    i = (i - 1) // 2
                hk[i], hv[i] = d, u
    return cnt


@nb.njit(cache=True)
def rim_ratios(rim, th, ptr, dst, arc, w):
    n, N = len(ptr) - 1, len(rim)
    dist, pred, order = np.empty(n), np.empty(n, nb.int64), np.empty(n, nb.int64)
    R = np.ones((N, N))
    for a in range(N):
        dijkstra(rim[a], ptr, dst, arc, w, dist, pred, order)
        for b in range(N):
            if a != b:
                d0 = abs(th[a] - th[b])
                R[a, b] = dist[rim[b]] / min(d0, 2 * np.pi - d0)
    return R


@nb.njit(cache=True)
def soft_delta(rim, th, ptr, dst, arc, w, beta, r0, first, stride):
    """log of a soft minimum of the ratios (normalised so that it lies below the minimum by
    at most log(pairs)/beta) and its derivative in the arc lengths. Each call uses every
    stride-th rim point as a source; successive calls rotate through all of them."""
    n, N = len(ptr) - 1, len(rim)
    dist, pred, order = np.empty(n), np.empty(n, nb.int64), np.empty(n, nb.int64)
    from_v = np.empty(len(dst), nb.int64)
    for v in range(n):
        for j in range(ptr[v], ptr[v + 1]):
            from_v[j] = v
    g = np.zeros(len(w))
    Z, rmin = 0.0, np.inf
    for a in range(first, N, stride):
        cnt = dijkstra(rim[a], ptr, dst, arc, w, dist, pred, order)
        load = np.zeros(n)
        for b in range(N):
            if a != b:
                d0 = abs(th[a] - th[b])
                r = dist[rim[b]] / min(d0, 2 * np.pi - d0)
                rmin = min(rmin, r)
                e = (r0 / r) ** beta      # r0 only avoids overflow
                Z += e
                load[rim[b]] += e / dist[rim[b]]
        for i in range(cnt - 1, 0, -1):
            v = order[i]
            j = pred[v]
            if load[v] != 0.0:
                g[arc[j]] += load[v]
                load[from_v[j]] += load[v]
    return np.log(r0) - np.log(Z) / beta, g / Z, rmin


def area_grad(x, te, tol=1e-4):
    """Area and its derivative; infinite if some triangle has quality at most `tol`."""
    a, b, c = x[te[:, 0]], x[te[:, 1]], x[te[:, 2]]
    h = 2 * (a * b + b * c + c * a) - a * a - b * b - c * c
    if (h <= tol * (a * b + b * c + c * a)).any():
        return np.inf, None
    A = np.sqrt(h) / 4
    g = np.zeros_like(x)
    for k, (p, q, r) in enumerate(((a, b, c), (b, c, a), (c, a, b))):
        np.add.at(g, te[:, k], (2 * (q + r) - 2 * p) / (32 * A))
    return A.sum(), g


def barrier(x, te):
    """-sum log of the triangle quality 16 Area^2 / (ab + bc + ca), and its derivative. It keeps
    the descent away from flat triangles, where the edge lengths stop being a metric."""
    a, b, c = x[te[:, 0]], x[te[:, 1]], x[te[:, 2]]
    s2 = a * b + b * c + c * a
    h = 2 * s2 - a * a - b * b - c * c
    g = np.zeros_like(x)
    for k, (p, q, r) in enumerate(((a, b, c), (b, c, a), (c, a, b))):
        np.add.at(g, te[:, k], -(2 * (q + r) - 2 * p) / h + (q + r) / s2)
    return g


def arcs_len(G, x):
    return np.sqrt(np.maximum((G["C"] * x[G["E"]]).sum(1), 1e-14))


def evaluate(S, x, s):
    G = S.graph(s)
    R = rim_ratios(G["rim"], G["th"], G["ptr"], G["dst"], G["arc"], arcs_len(G, x))
    A = area_grad(x, S.te, 0)[0]
    d = min(R.min(), 1.0)
    return A, d, A / (2 * math.pi * d * d), R


def optimise(S, steps, s=2, lr=0.03, noise=0.0, seed=0, beta0=60):
    rng = np.random.default_rng(seed)
    G = S.graph(s)
    free = np.ones(len(S.x0), bool)
    free[S.rim_e] = False
    u = np.log(S.x0) + noise * rng.normal(size=len(S.x0)) * free
    mo, ve, hist = np.zeros_like(u), np.zeros_like(u), []
    r0, sc = 0.5, 1.0
    ulast = u.copy()
    for it in range(steps):
        fr = it / steps
        beta = beta0 * (1200 / beta0) ** fr
        x = np.exp(u)
        A, gA = area_grad(x, S.te)
        if not np.isfinite(A):          # a triangle degenerated: step back
            u, sc, mo = ulast.copy(), 0.5 * sc, 0 * mo
            continue
        w = arcs_len(G, x)
        ld, gw, rmin = soft_delta(G["rim"], G["th"], G["ptr"], G["dst"], G["arc"], w, beta,
                                  r0, it % 3, 3)
        r0 = rmin
        gx = np.zeros_like(x)
        np.add.at(gx, G["E"].ravel(), ((gw / (2 * w))[:, None] * G["C"]).ravel())
        mu = 3e-4 * 0.01 ** fr
        g = (gA / A - 2 * gx + mu * barrier(x, S.te)) * x * free
        sc = min(1.0, 1.05 * sc)
        Q = A / (2 * math.pi * min(rmin, 1.0) ** 2)
        hist.append(Q)
        ulast = u.copy()
        mo, ve = 0.9 * mo + 0.1 * g, 0.99 * ve + 0.01 * g * g
        k = it + 1
        u = u - sc * lr * (1 - 0.95 * fr) * (mo / (1 - 0.9 ** k)) / (np.sqrt(ve / (1 - 0.99 ** k)) + 1e-9)
    return np.exp(ulast), hist


def handle_layout(m, g, kind, seed):
    """g pairs of far apart vertices: `inner` near the pole, `outer` near the rim, `far` joining
    opposite sides, `near` joining close points."""
    if g == 0:
        return []
    r = {"inner": m // 2, "outer": m - 3, "far": m - 3, "near": m // 2}[kind]
    n = 6 * r
    out = []
    for i in range(g):
        a = round(n * i / (2 * g if kind == "far" else g)) + seed
        b = a + (n // 2 if kind == "far" else 4 if kind == "near" else
                 max(3, round(n / (2 * g))))
        out.append(((r, a % n), (r, b % n), (seed + i) % 6))
    return out


def job(a):
    g, kind, cap, seed, throat, m, steps = a
    t = time.time()
    S = Surface(m, cap, handle_layout(m, g, kind, seed), throat)
    assert S.chi == 1 - 2 * g
    q0 = evaluate(S, S.x0, 6)
    x, hist = optimise(S, steps, noise=0.05 * (seed > 0), seed=seed)
    fine = [evaluate(S, x, s)[:3] for s in (2, 4, 6)]
    return dict(genus=g, kind=kind, cap=round(cap, 4), seed=seed, throat=throat, m=m, start_Q=q0[2],
                start_delta=q0[1], area=fine[-1][0], delta=fine[-1][1],
                Q={str(s): f[2] for s, f in zip((2, 4, 6), fine)},
                hist=[round(h, 5) for h in hist], x=[round(float(v), 7) for v in x],
                seconds=round(time.time() - t, 1))


GRAPHS = (2, 4, 6, 8, 12, 16)      # points per edge of the graphs that measure a polished run


def polish(a):
    """Continue a finished run on a finer graph, so that the descent cannot use the errors of the
    coarse one. Finer graphs, not used in the descent, measure the result."""
    r, steps = a
    t = time.time()
    m, g = r["m"], r["genus"]
    S = Surface(m, r["cap"], handle_layout(m, g, r["kind"], r["seed"]), r["throat"])
    # 1% of the starting metric: finished runs lie on the threshold for flat triangles
    S.x0 = 0.99 * np.array(r["x"]) + 0.01 * S.x0
    x, hist = optimise(S, steps, s=4, lr=0.008, beta0=300)
    fine = [evaluate(S, x, s)[:3] for s in GRAPHS]
    return dict(r, start_Q=r["Q"]["6"], start_delta=r["delta"], area=fine[-1][0],
                delta=fine[-1][1], Q={str(s): f[2] for s, f in zip(GRAPHS, fine)},
                hist=[round(h, 5) for h in hist], x=[round(float(v), 7) for v in x],
                seconds=round(time.time() - t, 1))


def report(res, suffix):
    """Print one line for each run and, unless `suffix` is None, write the runs."""
    for r in res:
        print(f"g={r['genus']} {r['kind']:6s} m={r['m']} cap={r['cap']:.2f} throat={r['throat']} "
              f"start Q={r['start_Q']:.4f} (delta {r['start_delta']:.3f}) -> "
              + " ".join(f"Q{s}={q:.4f}" for s, q in r["Q"].items())
              + f" steps={len(r['hist'])}"
              + f" delta={r['delta']:.3f} {r['seconds']}s")
    if suffix is not None:
        os.makedirs(OUT, exist_ok=True)
        json.dump(res, open(f"{OUT}/search{suffix}.json", "w"), separators=(",", ":"))


def main():
    p = argparse.ArgumentParser()
    p.add_argument("--m", type=int, default=8)
    p.add_argument("--steps", type=int, default=400)
    p.add_argument("--workers", type=int, default=2)
    p.add_argument("--quick", action="store_true")
    p.add_argument("--fine", action="store_true",
                   help="short handles only, on a finer mesh; writes search_fine.json")
    p.add_argument("--refine", action="store_true",
                   help="the best layout at m = 8, 12, 16; writes search_refine.json")
    p.add_argument("--polish", type=int, default=0, metavar="M",
                   help="continue the m = M runs of search_refine.json on a finer graph; writes "
                        "search_polish.json")
    a = p.parse_args()
    H, F = math.pi / 2, math.pi / 4
    # layouts that differ: one handle has far = outer, three have near = inner
    LAYOUTS = {1: ("near", "inner", "outer"), 2: ("near", "inner", "outer", "far"),
               3: ("inner", "outer", "far")}
    jobs = [(0, "none", c, sd, 1.0) for c in (H, F) for sd in (0, 1)]
    for g in (1, 2, 3):
        jobs += [(g, k, c, sd, t) for k in LAYOUTS[g]
                 for c, sd, t in ((H, 0, 1.0), (F, 1, 1.0), (H, 0, 0.1))]
    if a.fine:
        a.m, a.steps = 12, 600
        jobs = [(g, "near", c, sd, t) for g in (1, 2, 3)
                for c, sd in ((H, 0), (math.pi / 3, 1)) for t in (1.0, 0.5, 0.25)]
    if a.refine:            # (genus, kind, cap, seed, throat, m), the longest first
        a.steps = 900
        jobs = [(g, "near" if g else "none", H, 0, 1.0, m)
                for m in (16, 12, 8) for g in (0, 1, 2, 3)]
    if a.quick:
        jobs = jobs[:1] + jobs[4:5]
    with ProcessPoolExecutor(a.workers) as ex:
        if a.polish:
            runs = json.load(open(f"{OUT}/search_refine.json"))
            runs = [r for r in runs if r["m"] == a.polish]
            report(list(ex.map(polish, [(r, a.steps) for r in runs])), "_polish")
            return
        for j in jobs:      # check all gluings before any long computation
            m = j[5] if a.refine else a.m
            assert Surface(m, j[2], handle_layout(m, j[0], j[1], j[3]), j[4]).chi == 1 - 2 * j[0]
        res = list(ex.map(job, [j[:5] + (j[5] if a.refine else a.m, a.steps) for j in jobs]))
    suffix = "_fine" if a.fine else "_refine" if a.refine else ""
    report(res, None if a.quick else suffix)


if __name__ == "__main__":
    main()
