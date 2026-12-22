#!/usr/bin/env python3
"""Approach 8: non-orientable regular maps -- the most symmetric candidate surfaces.

A regular map is a finite group G = <r0, r1, r2>, r_i^2 = (r0 r2)^2 = 1; its flags are the
elements of G and the surface is glued from |G| copies of one right-angled triangle.  It is
non-orientable iff the even words already give all of G.  G-invariant metrics are determined by
the metric of ONE triangle.  We test constant curvature (angles pi/p, pi/q, pi/2, smooth metric)
and all flat right triangles (cone metrics, one shape parameter), for the maps with chi(N) odd
found by random search over involutions in S_n, n <= 9.  Homogeneity means every flag sees the
same distances, so one triangle of sources suffices.  Values just below 1 at genus 0 are the round
RP^2 itself (exact value 1) seen through the finite side sampling.

Usage: a08_regular_maps.py [--plot-only]
"""
import json
import math
import os
import sys

import numpy as np

from common import (BLUE, INK2, ORANGE, PI, RES, bound_line, graph, plt_setup, rho, save_fig,
                    save_json)
from scipy.sparse.csgraph import dijkstra


def generate(gens, cap):
    """Regular representation: list of elements and right multiplication tables, or None."""
    e = tuple(range(len(gens[0])))
    idx, elems, tab = {e: 0}, [e], []
    i = 0
    while i < len(elems):
        row = []
        for g in gens:
            h = tuple(elems[i][x] for x in g)
            if h not in idx:
                if len(elems) >= cap:
                    return None
                idx[h] = len(elems)
                elems.append(h)
            row.append(idx[h])
        tab.append(row)
        i += 1
    return np.array(tab)


def order(a, b):
    p, n = tuple(a[x] for x in b), 1
    e, q = tuple(range(len(a))), p
    while q != e:
        q = tuple(p[x] for x in q); n += 1
    return n


def rand_inv(n, rng):
    p = list(range(n)); s = rng.permutation(n)
    for j in range(int(rng.integers(1, n // 2 + 1))):
        a, b = int(s[2 * j]), int(s[2 * j + 1]); p[a], p[b] = b, a
    return tuple(p)


def signed_ok(tab):
    """True iff the orientation cover (words by parity) is connected."""
    n = len(tab)
    seen = np.zeros((n, 2), bool); seen[0, 0] = True
    st = [(0, 0)]
    while st:
        x, s = st.pop()
        for y in tab[x]:
            if not seen[y, 1 - s]:
                seen[y, 1 - s] = True; st.append((int(y), 1 - s))
    return seen[0, 1]


def search(rng, tries=60000, cap=1200):
    found = {}
    for _ in range(tries):
        n = int(rng.integers(3, 10))
        r0, r2 = rand_inv(n, rng), rand_inv(n, rng)
        if r0 == r2 or order(r0, r2) != 2:
            continue
        r1 = rand_inv(n, rng)
        p, q = order(r0, r1), order(r1, r2)
        if p < 3 or q < 3:
            continue
        tab = generate((r0, r1, r2), cap)
        if tab is None:
            continue
        N = len(tab)
        chi = N // (2 * p) + N // (2 * q) - N // 4
        if chi % 2 == 0 or not signed_ok(tab):
            continue
        key = (p, q, N)
        if key not in found:
            found[key] = (chi, tab)
    return found


def triangle(p, q, mode, m, angle=None):
    """Side samples of the flag triangle.  Corners: V vertex, E edge mid, F face centre.

    r0 fixes side EF, r1 fixes side VF, r2 fixes side VE.  Returns side id, distances, area."""
    t = (np.arange(m) + .5) / m
    if mode == "flat":
        P = np.array([[1, 0], [0, 0], [0, math.tan(angle)]])          # V, E, F
        S = [P[1] + t[:, None] * (P[2] - P[1]), P[0] + t[:, None] * (P[2] - P[0]),
             P[0] + t[:, None] * (P[1] - P[0])]
        X = np.concatenate(S)
        return np.linalg.norm(X[:, None] - X[None], axis=2), math.tan(angle) / 2
    A, B = PI / q, PI / p                                              # angles at V and F
    K = 1 if A + B > PI / 2 else -1
    if abs(A + B - PI / 2) < 1e-12:
        return triangle(p, q, "flat", m, A)
    s, c, ac = (math.sin, math.cos, math.acos) if K > 0 else (math.sinh, math.cosh, math.acosh)
    VE, EF = ac(math.cos(B) / math.sin(A)), ac(math.cos(A) / math.sin(B))
    P = np.array([[s(VE), 0, c(VE)], [0, 0, 1], [0, s(EF), c(EF)]])
    J = np.array([K, K, 1.])
    acs = (lambda x: np.arccos(np.clip(x, -1, 1))) if K > 0 else \
        (lambda x: np.arccosh(np.maximum(x, 1)))

    def seg(a, b):
        L = float(acs((a * J) @ b))
        return np.array([(a * s(L * (1 - u)) + b * s(L * u)) / s(L) for u in t])
    X = np.concatenate([seg(P[1], P[2]), seg(P[0], P[2]), seg(P[0], P[1])])
    return acs((X * J) @ X.T), K * (A + B - PI / 2)


def measure(tab, D, area, m):
    n = len(tab)
    npt = 3 * m
    # points on side i of flag x are identified with those of flag x r_i: use min as owner
    x = np.repeat(np.arange(n), npt); side = np.tile(np.repeat([0, 1, 2], m), n)
    j = np.tile(np.arange(npt), n)
    y = tab[x, side]
    own = np.minimum(x, y)
    flip = (y < x).astype(int)                      # crossing reverses the local orientation
    node = own * npt + j
    # sheet of flag x at owner: owner sheet xor flip
    a, b = np.triu_indices(npt, 1)
    I, Jj, W = [], [], []
    base = np.arange(n)[:, None] * npt
    for s in (0, 1):
        ia, ib = (base + a).ravel(), (base + b).ravel()
        I.append(node[ia] + (s ^ flip[ia]) * n * npt)
        Jj.append(node[ib] + (s ^ flip[ib]) * n * npt)
        W.append(np.tile(D[a, b], n))
    G = graph(2 * n * npt, np.concatenate(I), np.concatenate(Jj), np.concatenate(W))
    src = np.unique(node[:npt])                     # flag 0 only, by homogeneity
    d = dijkstra(G, indices=src)[np.arange(len(src)), src + n * npt]
    return rho(n * area, float(d.min())), float(d.min())


def compute():
    rng = np.random.default_rng(5)
    maps = search(rng)
    print("maps with odd chi:", len(maps), flush=True)
    rows = []
    for (p, q, N), (chi, tab) in sorted(maps.items(), key=lambda z: -z[1][0]):
        m = 6 if N > 400 else 10
        r = dict(p=p, q=q, flags=N, chi=int(chi), genus_M=(1 - int(chi)) // 2)
        r["rho_const"], r["sys_const"] = measure(tab, *triangle(p, q, "const", m), m)
        ang = np.linspace(.2, PI / 2 - .2, 13 if N <= 400 else 7)
        v = [measure(tab, *triangle(p, q, "flat", m, a), m)[0] for a in ang]
        i = int(np.argmin(v))
        r["rho_flat"], r["angle"] = v[i], float(ang[i])
        rows.append(r)
        if len(rows) <= 25:
            print(r, flush=True)
    save_json("a08_regular_maps", rows)
    print("min rho for genus >= 1:", min((min(r["rho_const"], r["rho_flat"]), r["p"], r["q"],
                                         r["genus_M"]) for r in rows if r["genus_M"]), flush=True)


def main():
    if "--plot-only" not in sys.argv:
        compute()
    with open(os.path.join(RES, "a08_regular_maps.json")) as h:
        rows = json.load(h)
    plt = plt_setup()
    fig, ax = plt.subplots(1, 2, figsize=(12.5, 4.3), gridspec_kw=dict(width_ratios=[1.7, 1]))
    gs = sorted({r["genus_M"] for r in rows})
    g = np.array([gs.index(r["genus_M"]) for r in rows])
    for key, c, mk, lab, dx in (("rho_const", BLUE, "o", "constant curvature", -.12),
                                ("rho_flat", ORANGE, "^", "best flat triangles", .12)):
        ax[0].scatter(g + dx, [r[key] for r in rows], s=45, color=c, marker=mk,
                      edgecolor="#ffffff", label=lab)
    ax[0].set_yscale("log"); bound_line(ax[0]); ax[0].minorticks_off()
    ax[0].set_yticks([1, 2, 3, 5, 8], ["1", "2", "3", "5", "8"])
    ax[0].set_xticks(range(len(gs)), gs); ax[0].set_ylim(.9, 9)
    ax[0].set_xlabel("genus of filling"); ax[0].set_ylabel("ρ (log scale)")
    ax[0].legend(loc="upper left")
    ax[0].set_title(f"{len(rows)} non-orientable regular map types with χ(N) odd")
    low = sorted(rows, key=lambda r: min(r["rho_const"], r["rho_flat"]))[:10][::-1]
    y = np.arange(len(low))
    v = [min(r["rho_const"], r["rho_flat"]) for r in low]
    ax[1].barh(y, v, height=.6, color=BLUE)
    for yy, vv in zip(y, v):
        ax[1].text(vv + .02, yy, f"{vv:.3f}", va="center", color=INK2)
    ax[1].set_yticks(y, [f"{{{r['p']},{r['q']}}}, genus {r['genus_M']}" for r in low])
    ax[1].axvline(1, color="#191919", lw=1.2, ls=(0, (5, 3))); ax[1].grid(axis="y", visible=False)
    ax[1].set_xlabel("ρ, better of the two metrics"); ax[1].set_title("The ten lowest (0.998 = round RP², exact 1)")
    fig.tight_layout(); save_fig(fig, "a08_regular_maps")


if __name__ == "__main__":
    main()
