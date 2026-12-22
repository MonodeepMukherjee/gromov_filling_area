#!/usr/bin/env python3
"""Approach 6: zero-area handles -- slits in the round hemisphere.

Cut RP^2 (round, area 2 pi) along two disjoint congruent geodesic slits s1, s2 = T(s1) and
glue them crosswise by T in SO(3): the left bank of s1 to the right bank of s2 and vice versa.
This adds a handle and costs NO area, so rho = (pi / sys_rev)^2 exactly, and the only question
is how much the handle shortens orientation-reversing loops.  Two such pairs give a genus-2
filling at area exactly 2 pi.  If some handle cost nothing at all, area could then be shaved
off elsewhere: a route to a counterexample.  We minimise the loss.

Geodesics are concatenations of great arcs that avoid open slits and change copies on slits,
so a visibility graph on slit points is exact up to slit sampling (over-estimates sys_rev).

Observed: the least loss pi - sys_rev is about the distance between the two slits, so a
zero-area handle becomes free only as it degenerates (slits merging).
"""
import time

import numpy as np
from scipy.sparse.csgraph import dijkstra
from scipy.spatial.transform import Rotation

from common import BLUE, INK2, ORANGE, PI, graph, path, plt_setup, save_fig, save_json

EPS = 1e-9


def slit(c, u, half, m):
    """m sample points (ends included) on the arc with centre c, unit tangent u."""
    t = np.linspace(-half, half, m)
    return np.cos(t)[:, None] * c + np.sin(t)[:, None] * u


def surface_graph(pairs, m):
    """pairs: list of (c, u, half, T).  Slits: s1, s2 = T s1 and antipodes, two banks each.

    Node layout: slit q, bank b (0 left, 1 right), sample i.  Returns csr graph, tau, points."""
    S, N, glue = [], [], []
    for c, u, h, T in pairs:
        s = len(S)
        A = slit(c, u, h, m)
        nrm = np.cross(c, u)
        for M in (np.eye(3), T, -np.eye(3), -T):
            S.append(A @ M.T); N.append(M @ nrm)     # -M reverses orientation, handled by N
        glue += [(s, s + 1), (s + 2, s + 3)]
    Q = len(S)
    P = np.concatenate([np.concatenate([s, s]) for s in S])
    n = len(P)
    sl = np.repeat(np.arange(Q), 2 * m)
    bank = np.tile(np.repeat([0, 1], m), Q)
    idx = np.tile(np.arange(m), 2 * Q)
    end = (idx == 0) | (idx == m - 1)
    NN = np.array(N)
    dot = np.clip(P @ P.T, -1, 1)
    D = np.arccos(dot)
    H = P @ NN.T                                     # signed height over each slit's circle
    ok = np.ones((n, n), bool)
    # leaving bank 0 (left, +N side) needs target height >= 0 seen from the own slit
    sg = np.where(bank == 0, 1, -1)
    own = H[:, sl].T * sg[:, None]                   # own[a, b] = height of b over slit of a
    side = (own > -1e-9) | end[:, None]
    ok &= side & side.T
    for q in range(Q):                               # open arc a->b crossing slit q
        ha, hb = H[:, q][:, None], H[:, q][None]
        opp = (ha * hb < 0) & (sl[:, None] != q) & (sl[None] != q)
        a, b = np.nonzero(opp)
        x = P[a] * np.abs(H[b, q])[:, None] + P[b] * np.abs(H[a, q])[:, None]
        x /= np.linalg.norm(x, axis=1, keepdims=True) + 1e-300
        mid = S[q][0] + S[q][-1]
        mid /= np.linalg.norm(mid)
        ok[a, b] &= ~(x @ mid > (S[q][0] @ mid) + 1e-12)
    ok &= D < PI - 1e-9
    a, b = np.nonzero(np.triu(ok, 1))
    node = lambda q, bk, i: q * 2 * m + bk * m + i
    i = np.arange(m)
    I, J, W = [a], [b], [np.maximum(D[a, b], EPS)]
    for q in range(Q):                               # banks meet at the slit ends
        e = np.array([0, m - 1])
        I.append(node(q, 0, e)); J.append(node(q, 1, e)); W.append(np.full(2, EPS))
    for p, q in glue:
        for bk in (0, 1):
            I.append(node(p, bk, i)); J.append(node(q, 1 - bk, i)); W.append(np.full(m, EPS))
    I, J, W = map(np.concatenate, (I, J, W))
    G = graph(n, I, J, W)
    # antipode: slit q -> its -q partner, same sample; N -> -N maps "left of x along N" to
    # height (-x).(-N) = x.N, so the bank label is preserved
    part = np.array([q + 2 if (q % 4) < 2 else q - 2 for q in range(Q)])
    tau = part[sl] * 2 * m + bank * m + idx
    return G, tau, P


def deficit(pairs, m=9):
    G, tau, P = surface_graph(pairs, m)
    src = np.flatnonzero(np.arange(len(P)) < tau)
    d = dijkstra(G, indices=src)[np.arange(len(src)), tau[src]]
    j = int(np.argmin(d))
    return PI - min(float(d[j]), PI), int(src[j]), G, tau, P


def rand_pair(rng, half, near=None):
    c, u = np.linalg.qr(rng.normal(size=(3, 2)))[0].T
    if near is None:
        T = Rotation.random(random_state=int(rng.integers(1 << 30))).as_matrix()
    else:                                            # T moves the slit by O(half)
        v = rng.normal(size=3); v -= (v @ c) * c
        v *= near * half / np.linalg.norm(v)
        T = (Rotation.from_rotvec(np.cross(c, v))
             * Rotation.from_rotvec(c * rng.uniform(-PI, PI))).as_matrix()
    return c, u, half, T


def perturb(p, rng, step):
    c, u, h, T = p
    R = Rotation.from_rotvec(rng.normal(size=3) * step).as_matrix()
    R2 = Rotation.from_rotvec(c * rng.normal() * step * 4).as_matrix()
    return c, u, h, R @ T @ R2


def disjoint(pairs, frac=1 / 16):
    """All slits and antipodes are pairwise at distance > frac * slit length."""
    S = []
    for c, u, h, T in pairs:
        A = slit(c, u, h, 33)
        S += [A, A @ T.T, -A, -A @ T.T]
    gap = 2 * pairs[0][2] * frac
    return all(np.arccos(np.clip((S[i] @ S[j].T).max(), -1, 1)) > gap
               for i in range(len(S)) for j in range(i))


def optimise(g, h, rng, frac, restarts, steps, rows=None):
    """Smallest loss pi - sys_rev over slit handles whose slits stay frac * length apart."""
    best = None
    for _ in range(restarts):
        cur = None
        for trial in range(16):
            p = [rand_pair(rng, h, None if trial % 4 == 0 else rng.uniform(.3, 4))
                 for _ in range(g)]
            if not disjoint(p, frac):
                continue
            d = deficit(p, 5)[0]
            if rows is not None:
                rows.append(dict(genus=g, half=h, deficit=d))
            if cur is None or d < cur[0]:
                cur = (d, p)
        if cur is None:
            continue
        step = 1.
        for _s in range(steps):                      # step size adapts to acceptance
            # perturb() composes rotations: scale the translation part with the slit length
            q = [perturb(x, rng, h * step) for x in cur[1]]
            d = deficit(q, 5)[0] if disjoint(q, frac) else np.inf
            if d < cur[0]:
                cur, step = (d, q), min(step * 1.6, 2)
            else:
                step = max(step * .93, 1e-3)
        if best is None or cur[0] < best[0]:
            best = cur
    return deficit(best[1], 17)[0], best[1]


def main():
    rng = np.random.default_rng(0)
    rows, best = [], {}
    halves, fracs = (.02, .05, .1, .2, .3), (.03, .06, .125, .25, .5, 1.)
    for g, rs, st in ((1, 10, 90), (2, 5, 90)):
        for h in halves:
            t0 = time.time()
            best[(g, h)] = optimise(g, h, rng, 1 / 16, rs, st, rows)
            fine = best[(g, h)][0]
            print(f"genus {g} half-slit {h}: best deficit {fine:.5f}  deficit/length "
                  f"{fine / (2 * h):.4f}  rho {(PI / (PI - fine)) ** 2:.5f} "
                  f"({time.time() - t0:.0f}s)", flush=True)
    gaps = []
    for fr in fracs:                                 # does the loss vanish as slits merge?
        d = optimise(1, .1, rng, fr, 14, 90)[0]
        gaps.append(dict(gap=fr, loss=d / .2))
        print("genus 1, gap/length >=", fr, "loss/length", round(d / .2, 4), flush=True)
    save_json("a06_slits", dict(random=rows, gap_sweep=gaps, best=[
        dict(genus=g, half=h, deficit=v[0], rho=(PI / (PI - v[0])) ** 2,
             pairs=[dict(c=c.tolist(), u=u.tolist(), T=T.tolist()) for c, u, _, T in v[1]])
        for (g, h), v in best.items()]))
    plt = plt_setup()
    fig = plt.figure(figsize=(12.5, 4.1))
    ax = fig.add_subplot(131, projection="3d")
    d, src, G, tau, P = deficit(best[(1, .3)][1], 17)
    a, b = np.mgrid[0:PI:30j, 0:2 * PI:60j]
    ax.plot_wireframe(np.sin(a) * np.cos(b), np.sin(a) * np.sin(b), np.cos(a),
                      color="#d9d9d9", lw=.4)
    for q in range(4):
        s = P[q * 34:q * 34 + 17] * 1.01
        ax.plot(*s.T, color=BLUE if q % 2 == 0 else ORANGE, lw=4)
    pt = path(G, src, tau[src])
    for x, y in zip(pt[:-1], pt[1:]):
        w = np.arccos(np.clip(P[x] @ P[y], -1, 1))
        if G[x, y] > 1e-6:
            t = np.linspace(0, 1, 30)[:, None]
            z = (np.sin((1 - t) * w) * P[x] + np.sin(t * w) * P[y]) / np.sin(w)
            ax.plot(*(1.01 * z).T, color="#191919", lw=2)
    ax.set_box_aspect((1, 1, 1)); ax.set_axis_off()
    ax.set_title("Glued slits (blue ↔ orange, + antipodes)\nblack: shortest x → −x path")
    ax = fig.add_subplot(132)
    ax.plot([r["gap"] for r in gaps], [r["loss"] for r in gaps], color=BLUE, marker="o", ms=7)
    ax.set_xscale("log"); ax.set_ylim(0, None)
    ax.set_xlabel("smallest allowed slit distance / ℓ"); ax.set_ylabel("(π − sys_rev) / ℓ")
    ax.minorticks_off(); ax.set_xticks([.03, .06, .125, .25, .5, 1],
                                       [".03", ".06", ".125", ".25", ".5", "1"])
    x = np.geomspace(.03, 1, 60)
    ax.plot(x, x, color=INK2, lw=1.2, ls=":", label="loss = slit distance")
    ax.legend(loc="upper left")
    ax.set_title("Least loss of one handle, ℓ = 0.2")
    ax = fig.add_subplot(133)
    for g, c in ((1, BLUE), (2, ORANGE)):
        q = [r for r in rows if r["genus"] == g]
        x = np.array([2 * r["half"] for r in q]) * np.exp(rng.uniform(-.1, .1, len(q)))
        ax.scatter(x, [(PI / (PI - r["deficit"])) ** 2 for r in q], s=12, lw=0, alpha=.5,
                   color=c, label=f"filling genus {g}")
    ax.set_xscale("log"); ax.set_yscale("log")
    ax.axhline(1, color="#191919", lw=1.2, ls=(0, (5, 3)))
    ax.set_xlabel("slit length ℓ"); ax.set_ylabel("ρ = (π / sys_rev)²"); ax.legend()
    ax.minorticks_off(); ax.set_xticks([2 * h for h in halves], [f"{2 * h:g}" for h in halves])
    ax.set_title("All random slit handles")
    fig.tight_layout(); save_fig(fig, "a06_slits")


if __name__ == "__main__":
    main()
