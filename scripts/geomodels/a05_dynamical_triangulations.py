#!/usr/bin/env python3
"""Approach 5: random equilateral surfaces (2D quantum gravity) annealed by Pachner flips.

N is a gluing of T unit equilateral triangles, stored as a flag involution (triangle, side,
end) so that non-orientable gluings need no special cases.  2-2 flips keep T and chi(N) and
connect all triangulations of the same surface.  Area is fixed, so annealing maximises the
orientation-reversing systole.  Midpoint graph during annealing, Steiner graph for the final
value (both over-estimate sys_rev, i.e. under-estimate rho).  Runs about 3 minutes; at T = 80
the schedule is too short to reach good minima.

Usage: a05_dynamical_triangulations.py [--plot-only]
"""
import json
import math
import os
import sys
import time

import numpy as np
from numba import njit

from common import (AQUA, BLUE, ORANGE, RES, bound_line, displacement, graph, plt_setup, rho,
                    save_fig, save_json)

# flag index of (t, side i, end e) = 6 t + 2 i + e ; side i runs corner i -> corner i+1


def polygon_start(word, extra, rng):
    """Fan triangulation of the polygon with side word [(label, sign)], then 1-3 subdivision."""
    n = len(word)
    T = n                                           # cone from a centre
    sig = np.empty(6 * T, int)

    def glue(t, i, u, j, rev):
        a, b = 6 * t + 2 * i, 6 * u + 2 * j
        for e in (0, 1):
            f = b + (e if rev else 1 - e)
            sig[a + e], sig[f] = f, a + e
    for t in range(n):                              # corners: centre, P_t, P_{t+1}
        glue(t, 2, (t + 1) % n, 0, False)
    at = {}
    for t, (lab, sg) in enumerate(word):
        if lab in at:
            u, s2 = at[lab]
            glue(t, 1, u, 1, sg == s2)
        else:
            at[lab] = (t, sg)
    for _ in range(extra):
        t = int(rng.integers(T))
        sig = np.r_[sig, np.zeros(12, int)]
        new = [t, T, T + 1]
        mp = {6 * t + 2 * i + e: 6 * new[i] + e for i in range(3) for e in (0, 1)}
        old = {f: int(sig[f]) for f in mp}
        for f, g in old.items():
            sig[mp[f]] = mp.get(g, g)
            if g not in mp:
                sig[g] = mp[f]
        for i in range(3):                          # triangle i: corners i, i+1, centre
            u, v = new[i], new[(i + 1) % 3]
            sig[6 * u + 2], sig[6 * v + 5] = 6 * v + 5, 6 * u + 2
            sig[6 * u + 3], sig[6 * v + 4] = 6 * v + 4, 6 * u + 3
        T += 2
    assert (sig[sig] == np.arange(6 * T)).all()
    return sig


@njit(cache=True)
def flip(sig, t, i):
    """2-2 move on side i of triangle t; returns False if both sides are the same triangle."""
    f = 6 * t + 2 * i
    g = sig[f]
    u, j, x = g // 6, (g % 6) // 2, g % 2
    if u == t:
        return False
    s1, s2, r1, r2 = (i + 1) % 3, (i + 2) % 3, (j + 1) % 3, (j + 2) % 3
    # quad A P B Q; side flags listed as (start, end)
    AP = (6 * t + 2 * s2, 6 * t + 2 * s2 + 1)
    QA = (6 * t + 2 * s1, 6 * t + 2 * s1 + 1)
    if x == 1:                                      # partner side runs Q -> P
        PB = (6 * u + 2 * r1, 6 * u + 2 * r1 + 1)
        BQ = (6 * u + 2 * r2, 6 * u + 2 * r2 + 1)
    else:                                           # partner side runs P -> Q
        PB = (6 * u + 2 * r2 + 1, 6 * u + 2 * r2)
        BQ = (6 * u + 2 * r1 + 1, 6 * u + 2 * r1)
    old = np.array([AP[1], AP[0], PB[0], PB[1], BQ[0], BQ[1], QA[0], QA[1]])
    # new triangles t = (A, P, B), u = (B, Q, A).  side AP was stored A->P reversed or not:
    # side s2 of t runs A -> P with start flag AP[0]
    old[0], old[1] = AP[0], AP[1]
    new = np.array([6 * t, 6 * t + 1, 6 * t + 2, 6 * t + 3, 6 * u, 6 * u + 1, 6 * u + 2,
                    6 * u + 3])
    tgt = np.empty(8, np.int64)
    for a in range(8):
        h = sig[old[a]]
        for b in range(8):
            if h == old[b]:
                h = new[b]
                break
        tgt[a] = h
    for a in range(8):
        sig[new[a]] = tgt[a]
        sig[tgt[a]] = new[a]
    a, b = 6 * t + 4, 6 * u + 4                     # diagonals B -> A and A -> B
    sig[a], sig[b + 1] = b + 1, a
    sig[a + 1], sig[b] = b, a + 1
    return True


def n_vertices(sig):
    from scipy.sparse import coo_matrix
    from scipy.sparse.csgraph import connected_components
    n = len(sig)
    f = np.arange(n)
    t, i, e = f // 6, (f % 6) // 2, f % 2
    nb = 6 * t + 2 * ((i + np.where(e == 0, 2, 1)) % 3) + 1 - e      # other flag at the corner
    A = coo_matrix((np.ones(2 * n), (np.r_[f, f], np.r_[sig, nb])), shape=(n, n))
    return connected_components(A)


@njit(cache=True)
def sys_mid(sig, best_needed):
    """Reversing systole in hops of length 1/2 between edge midpoints (BFS in the cover)."""
    T = len(sig) // 6
    n = 3 * T                                       # node = triangle side, cover sheet s
    dist = np.empty(2 * n, np.int64)
    queue = np.empty(2 * n, np.int64)
    best = 1 << 30
    for src in range(n):
        if sig[2 * src] // 2 < src:
            continue
        dist[:] = -1
        head, tail = 0, 1
        queue[0] = src
        dist[src] = 0
        g = sig[2 * src]
        o = g // 2 + (n if g % 2 == 0 else 0)       # same point seen from the other side
        done = o == src + n
        if done:
            return 0
        dist[o] = 0
        queue[1] = o
        tail = 2
        while head < tail and dist[src + n] < 0:
            c = queue[head]
            head += 1
            if dist[c] + 1 >= best:
                break
            sh = c // n
            q = c % n
            t = q // 3
            for i in range(3):
                p = 3 * t + i
                if p != q and dist[p + sh * n] < 0:
                    dist[p + sh * n] = dist[c] + 1
                    queue[tail] = p + sh * n
                    tail += 1
                    g = sig[2 * p]
                    r = g // 2 + ((1 - sh) if g % 2 == 0 else sh) * n
                    if dist[r] < 0:
                        dist[r] = dist[c] + 1
                        queue[tail] = r
                        tail += 1
        if dist[src + n] > 0:
            best = min(best, dist[src + n])
            if best < best_needed:
                return best
    return best


@njit(cache=True)
def energy(sig, a, b):
    """a * (vertex-degree irregularity) - (soft minimum of the reversing displacement).

    The hop systole alone is integer valued with huge plateaus; the soft minimum also counts
    HOW MANY short loops there are, and the degree term smooths the curvature.
    """
    T = len(sig) // 6
    n = 3 * T
    seen = np.zeros(6 * T, np.uint8)
    irr, nv = 0., 0
    for f0 in range(6 * T):                         # walk around the corner of flag f0
        if seen[f0]:
            continue
        f, deg = f0, 0
        while not seen[f]:
            seen[f] = 1
            t, i, e = f // 6, (f % 6) // 2, f % 2
            g = 6 * t + 2 * ((i + (2 if e == 0 else 1)) % 3) + 1 - e
            seen[g] = 1
            deg += 1
            f = sig[g]
        irr += deg * deg
        nv += 1
    irr = irr / nv - (3. * T / nv) ** 2
    dist = np.empty(2 * n, np.int64)
    queue = np.empty(2 * n, np.int64)
    acc, cnt = 0., 0
    for src in range(n):
        if sig[2 * src] // 2 < src:
            continue
        dist[:] = -1
        g = sig[2 * src]
        o = g // 2 + (n if g % 2 == 0 else 0)
        dist[src] = 0
        dist[o] = 0
        queue[0], queue[1] = src, o
        head, tail = 0, 2
        while head < tail and dist[src + n] < 0:
            c = queue[head]
            head += 1
            sh, q = c // n, c % n
            t = q // 3
            for i in range(3):
                p = 3 * t + i
                if dist[p + sh * n] < 0:
                    dist[p + sh * n] = dist[c] + 1
                    queue[tail] = p + sh * n
                    tail += 1
                    g = sig[2 * p]
                    r = g // 2 + ((1 - sh) if g % 2 == 0 else sh) * n
                    if dist[r] < 0:
                        dist[r] = dist[c] + 1
                        queue[tail] = r
                        tail += 1
        acc += np.exp(-b * dist[src + n])
        cnt += 1
    return a * irr + np.log(acc / cnt) / b


def steiner_graph(sig, k=5):
    T = len(sig) // 6
    F = np.arange(6 * T).reshape(T, 3, 2)
    c = np.array([[0, 0], [1, 0], [.5, math.sqrt(3) / 2]])
    t = (np.arange(k) + .5) / k
    pts = np.concatenate([c[i] + t[:, None] * (c[(i + 1) % 3] - c[i]) for i in range(3)])
    n = 3 * T * k
    a, b = np.triu_indices(3 * k, 1)
    w = np.linalg.norm(pts[a] - pts[b], axis=1)
    base = (np.arange(T) * 3 * k)[:, None]
    I = [(base + a).ravel()]; J = [(base + b).ravel()]; W = [np.tile(w, T)]
    I, J, W = I * 2, J * 2, W * 2
    I[1], J[1] = I[0] + n, J[0] + n
    side = np.arange(3 * T)
    g = sig[2 * side]
    rev = g % 2 == 0
    for m in range(k):
        x = side * k + m
        y = (g // 2) * k + np.where(rev, m, k - 1 - m)
        for s in (0, 1):
            I.append(x + s * n); J.append(y + np.where(rev, 1 - s, s) * n)
            W.append(np.full(len(x), 1e-9))
    G = graph(2 * n, np.concatenate(I), np.concatenate(J), np.concatenate(W))
    tau = np.r_[np.arange(n) + n, np.arange(n)]
    return G, tau


def steiner_sys(sig, k=5):
    G, tau = steiner_graph(sig, k)
    return displacement(G, tau, np.arange(len(tau) // 2), net=10 ** 9)[0]


WORDS = {0: "aa", 1: "aabbcc", 2: "aabbccddee"}


def compute():
    rng = np.random.default_rng(0)
    rows, hist = [], {}
    for g in (0, 1, 2):
        w = [(c, 1) for c in WORDS[g]]
        if g == 0:
            w = [("a", 1), ("b", 1), ("a", 1), ("b", 1)]
        for T, n in ((10, 1500), (20, 5000), (40, 7000), (80, 4500)):
            if T < len(w):
                continue
            t0, best, bsig = time.time(), -1., None
            for run in range(2):
                sig = polygon_start(w, (T - len(w)) // 2, rng)
                chi = n_vertices(sig)[0] - T // 2
                assert chi == 1 - 2 * g, (chi, g)
                a, b = .25, 1.5
                cur = energy(sig, a, b)
                top = cur
                for s in range(n):
                    old = sig.copy()
                    for _ in range(1 + int(rng.integers(2))):
                        flip(sig, int(rng.integers(T)), int(rng.integers(3)))
                    e = energy(sig, a, b)
                    temp = .5 * (1 - s / n) ** 2 + .005
                    if e <= cur or rng.random() < math.exp((cur - e) / temp):
                        cur = e
                        if e < top - 1e-9 and s > n // 2:
                            top = e
                            v = steiner_sys(sig, 3)
                            if v > best:
                                best, bsig = v, sig.copy()
                    else:
                        sig = old
                v = steiner_sys(sig, 3)
                if v > best:
                    best, bsig = v, sig.copy()
            assert n_vertices(bsig)[0] - T // 2 == chi
            sv = steiner_sys(bsig, 7)
            r = dict(genus_M=g, T=T, sys_rev=sv, area=T * math.sqrt(3) / 4,
                     rho=rho(T * math.sqrt(3) / 4, sv), sec=time.time() - t0)
            rows.append(r)
            hist[(g, T)] = bsig
            print(r, flush=True)
    save_json("a05_triangulations", dict(rows=rows, best={f"g{g}_T{T}": s.tolist()
                                                          for (g, T), s in hist.items()}))


def main():
    if "--plot-only" not in sys.argv:
        compute()
    with open(os.path.join(RES, "a05_triangulations.json")) as h:
        d = json.load(h)
    rows = d["rows"]
    hist = {(g, T): np.array(d["best"][f"g{g}_T{T}"]) for g in (1, 2) for T in (40, 80)}
    plt = plt_setup()
    import networkx as nx
    fig, ax = plt.subplots(1, 3, figsize=(12.5, 4))
    for a, g in zip(ax, (1, 2)):
        s = hist[(g, 40)]
        G = nx.Graph()
        G.add_edges_from((f // 6, int(s[f]) // 6) for f in range(0, len(s), 2))
        nv, lab = n_vertices(s)
        deg = np.bincount(lab) // 2
        pos = nx.kamada_kawai_layout(G)
        c = [np.mean([deg[lab[6 * t + 2 * i]] for i in range(3)]) for t in G]
        nx.draw_networkx_edges(G, pos, ax=a, edge_color="#c2c2c2")
        q = nx.draw_networkx_nodes(G, pos, ax=a, node_size=42, node_color=c, cmap="Blues",
                                   vmin=2, vmax=9, edgecolors="#ffffff", linewidths=.8)
        fig.colorbar(q, ax=a, shrink=.7, label="mean corner degree")
        a.set_axis_off(); a.set_title(f"Dual graph of best N, T = 40, filling genus {g}")
    for g, col, mk in ((0, BLUE, "o"), (1, ORANGE, "s"), (2, AQUA, "^")):
        q = [r for r in rows if r["genus_M"] == g]
        ax[2].plot([r["T"] for r in q], [r["rho"] for r in q], color=col, marker=mk, ms=8,
                   label=f"filling genus {g}")
    ax[2].set_ylim(.8, None); bound_line(ax[2]); ax[2].legend()
    ax[2].set_xticks([10, 20, 40, 80]); ax[2].set_xlabel("number of triangles T")
    ax[2].set_ylabel("ρ after annealing"); ax[2].set_title("Annealed equilateral surfaces\n(T = 80 is under-annealed, not a trend)")
    fig.tight_layout(); save_fig(fig, "a05_triangulations")


if __name__ == "__main__":
    main()
