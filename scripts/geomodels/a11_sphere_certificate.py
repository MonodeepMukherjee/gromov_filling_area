#!/usr/bin/env python3
"""Approach 11: spherical Lipschitz certificates -- turning approach 1 into a lower bound.

If Phi: (X, tau) -> (S^m, -1) is odd and lam-Lipschitz and chi(N) is odd, the Crofton argument
gives Area(N) >= 2 pi / lam^2, i.e.   rho(N) >= c(N) := (pi / (lam * sys_rev))^2,  c <= 1.
c = 1 would prove (*) for N.  We minimise lam over odd maps of finite samples of several
candidate surfaces into S^15.  lam is only enforced on sampled pairs, so c is a numerical
estimate (biased upward by sampling), not a proof.

This route CANNOT prove the conjecture for all surfaces.  Exact obstruction ("hub graph"): points
c, x_1, x_2, x_3 with d(c, x_i) = pi/4 and d(x_i, -x_j) = pi/2 (i != j), and their antipodes.
Its displacement is pi.  An odd 1-Lipschitz map would need angle(x_i, x_j) = pi/2, so the x_i are
orthonormal, but then |c|^2 >= sum (c.x_i)^2 >= 3/2 > 1.  With k arms the optimal symmetric map
has cos^2(lam pi/4) = 3/7 for k = 3 and -> 1/3 as k -> oo, i.e. c -> 0.676.  The graph can be
drawn on a surface of high genus, with expensive metric elsewhere, so c < 1 does occur (such
surfaces have large area: they obstruct the method, not the conjecture).
"""
import json
import os
import sys

import numpy as np
from scipy.sparse.csgraph import dijkstra

from common import BLUE, INK2, ORANGE, PI, RES, plt_setup, rho, save_fig, save_json
from polygons import boundary, chi, cover_graph, pairings, rev_systole


def farthest(D, k):
    c = [0]
    m = D[0].copy()
    while len(c) < k:
        c.append(int(np.argmax(m)))
        m = np.minimum(m, D[c[-1]])
    return np.array(c)


def embed(D1, D2, dim=16, iters=2500, seed=0):
    """Minimise max(angle(x,y)/D1, (pi-angle)/D2) over unit vectors (Adam on a soft max)."""
    n = len(D1)
    rng = np.random.default_rng(seed)
    # start: distance-difference features x -> d(x, tau y) - d(x, y), which are odd
    X = (D2 - D1) @ rng.normal(size=(n, dim)) / n ** .5 * .3
    U, S, Vt = np.linalg.svd(D2 - D1)
    X *= .1
    q = min(dim, n)
    X[:, :q] += U[:, :q] * S[:q]
    i, j = np.triu_indices(n, 1)
    d1, d2 = D1[i, j], D2[i, j]
    ok = (d1 > 1e-6) & (d2 > 1e-6)
    i, j, d1, d2 = i[ok], j[ok], d1[ok], d2[ok]
    m1, m2 = np.zeros_like(X), np.zeros_like(X)
    best = np.inf
    X /= np.linalg.norm(X, axis=1).mean()
    for t in range(1, iters + 1):
        nr = np.linalg.norm(X, axis=1, keepdims=True)
        V = X / nr
        c = np.clip(np.sum(V[i] * V[j], 1), -1 + 1e-9, 1 - 1e-9)
        th = np.arccos(c)
        r1, r2 = th / d1, (PI - th) / d2
        lam = max(r1.max(), r2.max())
        best = min(best, lam)
        beta = 20 * 60 ** (t / iters) / lam
        w1, w2 = np.exp(beta * (r1 - lam)), np.exp(beta * (r2 - lam))
        z = w1.sum() + w2.sum()
        g = -(w1 / d1 - w2 / d2) / z / np.sqrt(1 - c * c)
        gV = np.zeros_like(V)
        np.add.at(gV, i, g[:, None] * V[j]); np.add.at(gV, j, g[:, None] * V[i])
        gX = (gV - np.sum(gV * V, 1, keepdims=True) * V) / nr
        m1 = .9 * m1 + .1 * gX; m2 = .999 * m2 + .001 * gX ** 2
        X = V - .02 * (1 - t / iters + .01) * (m1 / (1 - .9 ** t)) / (
            np.sqrt(m2 / (1 - .999 ** t)) + 1e-12)
    return best


def from_cover(G, half, k=48):
    """Sample k points; half = number of nodes per sheet (tau = +half)."""
    src = np.random.default_rng(0).choice(half, min(half, 400), replace=False)
    D = dijkstra(G, indices=src)
    D1, D2 = D[:, src], D[:, src + half]
    c = farthest(np.minimum(D1, D2), k)
    return D1[np.ix_(c, c)], D2[np.ix_(c, c)]


def main():
    rows = []

    def add(name, genus, D1, D2, area, s):
        lam = max(embed(D1, D2), PI / s)
        r = dict(name=name, genus_M=genus, rho=rho(area, s), lam=lam, sys_rev=s,
                 cert=(PI / (lam * s)) ** 2)
        rows.append(r)
        print(r, flush=True)
    H = PI / 2 - 1e-7
    # 1. round RP^2, and hemisphere / flat / hyperbolic polygons with the best pairings
    k, m = 3, 20
    p = tuple((i, i + k, True) for i in range(k))
    D, A, P = boundary(k, H, 1, m)
    G, h = cover_graph(k, p, H, 1, m)
    add("round RP²", 0, *from_cover(G, h), A, rev_systole(k, p, D, m)[0])
    for k, c, m0 in ((3, -1, 10), (4, -1, 8), (5, -3, 6)):
        ps = [p for p in pairings(k) if any(r for *_, r in p) and chi(k, p) == c]
        if k == 5:
            ps = [ps[i] for i in np.random.default_rng(1).permutation(len(ps))[:250]]
        for nm, R, K in (("flat", 1., 0), ("hemisphere", H, 1)):
            D, A, _ = boundary(k, R, K, m0)
            q = sorted(ps, key=lambda p: -rev_systole(k, p, D, m0)[0])[0]
            m = 96 // k
            D, A, _ = boundary(k, R, K, m)
            G, h = cover_graph(k, q, R, K, m)
            add(f"{nm} {2 * k}-gon", (1 - c) // 2, *from_cover(G, h), A,
                rev_systole(k, q, D, m)[0])
    # 2. Lawson-type surface (the inclusion into S^3 is odd and 1-Lipschitz: c = 1 is known)
    from a01_odd_quadrics_s3 import lawson, s3_tets, surface
    r, (V, F, G, tau, *_ ) = surface(*s3_tets(4), lawson(3), 1)
    src = np.flatnonzero(np.arange(len(V)) < tau)
    src = np.random.default_rng(0).choice(src, 300, replace=False)
    D = dijkstra(G, indices=src)
    D1, D2 = D[:, src], D[:, tau[src]]
    c = farthest(np.minimum(D1, D2), 48)
    add("Lawson cubic", 2, D1[np.ix_(c, c)], D2[np.ix_(c, c)], r["area_N"], r["sys_rev"])
    # 3. annealed triangulations: many systolic loops, little slack
    from a05_dynamical_triangulations import steiner_graph, steiner_sys
    with open(os.path.join(RES, "a05_triangulations.json")) as h:
        d = json.load(h)["best"]
    for g, T in ((0, 10), (1, 20), (1, 80), (2, 40)):
        sig = np.array(d[f"g{g}_T{T}"])
        G, tau = steiner_graph(sig, 3)
        add(f"triangulation T={T}", g, *from_cover(G, len(tau) // 2, 64), T * 3 ** .5 / 4,
            steiner_sys(sig, 5))
    # 4. hub graphs: the obstruction
    hubs = []
    for k in (2, 3, 4, 8):
        W = np.full((2 * k + 2, 2 * k + 2), np.inf)
        n = k + 1
        for i in range(1, n):
            for s in (0, n):
                W[s, s + i] = W[s + i, s] = PI / 4
            for j in range(1, n):
                if i != j:
                    W[i, j + n] = W[j + n, i] = PI / 2
        W[np.isinf(W)] = 0
        D = dijkstra(W)
        s = min(D[i, i + n] for i in range(n))
        lam = embed(D[:n, :n], D[:n, n:], dim=max(8, k + 1), iters=5000)
        hubs.append(dict(arms=k, displacement=float(s), lam=lam, cert=(PI / (lam * s)) ** 2))
        print("hub", hubs[-1], flush=True)
    save_json("a11_certificates", dict(surfaces=rows, hubs=hubs))
    plt = plt_setup()
    fig, (ax, bx) = plt.subplots(1, 2, figsize=(12.5, 4.8),
                                 gridspec_kw=dict(width_ratios=[2, 1]))
    bx.plot([h["arms"] for h in hubs], [h["cert"] for h in hubs], color=ORANGE, marker="o", ms=8)
    bx.axhline(1, color="#191919", lw=1.2, ls=(0, (5, 3)))
    bx.axhline((PI / 4 / np.arccos(3 ** -.5)) ** 2, color=INK2, lw=1.2, ls=":")
    bx.text(8, (PI / 4 / np.arccos(3 ** -.5)) ** 2, "limit 0.676", ha="right", va="bottom",
            color=INK2)
    bx.set_ylim(.6, 1.05); bx.set_xticks([2, 3, 4, 8]); bx.set_xlabel("arms k of the hub graph")
    bx.set_ylabel("c"); bx.set_title("Where it fails: hub graphs")
    y = np.arange(len(rows))[::-1]
    for yy, r in zip(y, rows):
        ax.plot([r["cert"], r["rho"]], [yy, yy], color="#c2c2c2", lw=2, zorder=1)
    ax.scatter([r["cert"] for r in rows], y, s=70, color=ORANGE, zorder=2,
               label="certified by best sphere map, c")
    ax.scatter([r["rho"] for r in rows], y, s=70, color=BLUE, zorder=2, label="actual ρ")
    ax.axvline(1, color="#191919", lw=1.2, ls=(0, (5, 3)))
    ax.text(1, len(rows) - .45, " conjecture: ρ ≥ 1", color=INK2, fontsize=8.5)
    ax.set_yticks(y, [f"{r['name']}, genus {r['genus_M']}" for r in rows])
    ax.set_xscale("log"); ax.set_xticks([1, 2, 5, 10, 25], ["1", "2", "5", "10", "25"])
    ax.minorticks_off(); ax.set_ylim(-.6, len(rows) - .1)
    ax.set_xlabel("ρ and its spherical lower estimate c (log scale)")
    ax.legend(loc="lower right")
    ax.set_title("What a map to the round sphere certifies")
    fig.tight_layout(); save_fig(fig, "a11_certificates")


if __name__ == "__main__":
    sys.exit(main())
