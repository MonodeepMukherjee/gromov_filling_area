#!/usr/bin/env python3
"""Approach 1: zero sets of odd functions on the round S^3 (Lawson-type surfaces).

If f: S^3 -> R is odd, X = {f=0} is invariant under tau = -1, tau is free and swaps the two
sides of X, hence reverses the orientation of X.  Since d_X(x,-x) >= d_{S^3}(x,-x) = pi, every
such X with odd chi(X)/2 is a test surface for (*).  The Lawson surface xi_{2,2} (genus 4)
has the topology of the FIRST OPEN CASE, genus-2 fillings.

Crofton argument (exact, any dimension): N = X/tau in RP^n with w_1(N)^2 != 0 meets almost
every codimension-2 projective subspace, so Area(N) >= Area(RP^2) = 2 pi.  Hence a filling
admitting an odd 1-Lipschitz map X -> S^n satisfies the conjecture.  Here we measure how much
slack is left.
"""
import itertools
import sys

import numpy as np

from common import (AQUA, BLUE, ORANGE, INK2, PI, antipodal_perm, bound_line, components, displacement,
                    euler, heron, marching, plt_setup, rho, save_fig, save_json,
                    steiner, surf3d)


def s3_tets(n):
    """Centrally symmetric triangulation of S^3 = boundary of [-n,n]^4, Kuhn simplices."""
    g = np.arange(-n, n)
    T = []
    for ax in range(4):
        rest = [i for i in range(4) if i != ax]
        base = np.stack(np.meshgrid(g, g, g, indexing="ij"), -1).reshape(-1, 3)
        for sgn in (-n, n):
            for perm in itertools.permutations(range(3)):
                p = np.zeros((len(base), 4, 4), int)
                p[:, :, ax] = sgn
                cur = base.copy()
                for s in range(4):
                    p[:, s][:, rest] = cur
                    if s < 3:
                        cur = cur.copy()
                        cur[:, perm[s]] += 1
                T.append(p)
    T = np.concatenate(T).reshape(-1, 4)
    m = 2 * n + 1
    key = (T + n) @ np.array([m ** 3, m ** 2, m, 1])
    u, inv = np.unique(key, return_inverse=True)
    P = np.stack([(u // m ** k) % m for k in (3, 2, 1, 0)], 1) - n
    P = np.tan(P * (PI / 4) / n)                      # equalise the cube-to-sphere map
    return P / np.linalg.norm(P, axis=1, keepdims=True), inv.reshape(-1, 4)


def norm1(V):
    return V / np.linalg.norm(V, axis=1, keepdims=True)


def surface(P, T, func, k=2, metric=None):
    """Measure {func=0}: dict with area of N, sys_rev, rho, genus; plus mesh."""
    f = func(P)
    V, F = marching(P, T, f + 1e-9 * np.sign(P @ np.array([1, .31, .17, .07])), norm1)
    d = np.stack([V[F[:, 1]] - V[F[:, 0]], V[F[:, 2]] - V[F[:, 1]], V[F[:, 0]] - V[F[:, 2]]], 1)
    L = np.linalg.norm(d, axis=2)
    L = 2 * np.arcsin(np.minimum(L / 2, 1)) if metric is None else metric(V, F, d)
    L = np.maximum(L, 1e-9)
    comp, chi = components(len(V), F), euler(len(V), F)
    G, E = steiner(len(V), F, L, k)
    tau = antipodal_perm(V)
    s, arg = displacement(G, tau, np.flatnonzero(np.arange(len(V)) < tau))
    A = heron(L).sum() / 2
    return dict(area_N=A, sys_rev=s, rho=rho(A, s), chi_X=int(chi), components=int(comp),
                genus_X=(2 - chi) / 2 if comp == 1 else None), (V, F, G, tau, arg, E)


def lawson(m):
    return lambda P: (np.imag((P[:, 0] + 1j * P[:, 1]) ** m)
                      + np.imag((P[:, 2] + 1j * P[:, 3]) ** m))


def main():
    P, T = s3_tets(5)
    print("tets", len(T), flush=True)
    rows = []
    cal, _ = surface(P, T, lambda p: p @ np.array([.3, .5, .7, .41]))
    print("calibration great S^2", cal, flush=True)
    keep = {}
    for t in (0, .1, .2, .3, .35, .4, .5, .6, .8, 1):
        f = lambda p, t=t: (1 - t) * (p @ np.array([.6, .2, .7, .3])) + t * lawson(3)(p)
        r, mesh = surface(P, T, f, 1)
        r["t"] = t
        rows.append(r)
        keep[t] = mesh
        print(r, flush=True)
    P2, T2 = s3_tets(6)
    l5, _ = surface(P2, T2, lawson(5), k=1)
    print("Lawson degree 5", l5, flush=True)
    rng = np.random.default_rng(1)
    ex = np.array([e for e in itertools.product(range(4), repeat=4) if sum(e) == 3])
    Pc, Tc = s3_tets(4)
    rand = []
    for _ in range(16):
        c = rng.normal(size=len(ex))
        lin = rng.normal(size=4) * rng.uniform(0, .6)
        r, _m = surface(Pc, Tc, lambda p: np.prod(p[:, None, :] ** ex[None], 2) @ c + p @ lin, 1)
        rand.append(r)
    odd = [r for r in rand if r["components"] == 1 and (r["chi_X"] // 2) % 2]
    print("random cubics: connected, odd chi:", len(odd), "min rho", min(r["rho"] for r in odd))
    save_json("a01_odd_s3", dict(calibration=cal, path=rows, lawson5=l5, random_cubics=rand))

    plt = plt_setup()
    fig = plt.figure(figsize=(12, 4.2))
    ax = fig.add_subplot(131, projection="3d")
    V, F, G, tau, arg, E = keep[1]
    R = np.linalg.qr(np.array([[1, .2, .1, .3], [0, 1, .2, .1], [.1, 0, 1, .4],
                               [.3, .5, .2, 1]]))[0]
    Q = V @ R
    S = Q[:, :3] / (1.25 - Q[:, 3:])
    surf3d(ax, S, F, c=Q[F].mean(1)[:, 3], lim=1.15)
    ax.set_title("Lawson-type surface Im z³ + Im w³ = 0\ngenus 4 cover ↔ genus-2 filling")
    ax = fig.add_subplot(132)
    for g, c, mk in ((0, BLUE, "o"), (2, AQUA, "^"), (4, ORANGE, "s")):
        q = [r for r in rows if r["genus_X"] == g]
        ax.plot([r["t"] for r in q], [r["rho"] for r in q], color=c, marker=mk, ms=7,
                label=f"filling genus {g // 2}")
    oth = [r for r in rows if r["genus_X"] not in (0, 2, 4)]
    if oth:
        ax.plot([r["t"] for r in oth], [r["rho"] for r in oth], "^", color="#898781", ms=7,
                label="other topology")
    bound_line(ax); ax.legend(loc="lower right", bbox_to_anchor=(1, .12)); ax.set_ylim(.9, None)
    ax.set_xlabel("t in (1−t)·linear + t·Lawson cubic"); ax.set_ylabel("ρ = area / ((2/π) sys²)")
    ax.set_title("Deforming the round sphere into it")
    ax = fig.add_subplot(133)
    ax.scatter([r["sys_rev"] for r in odd], [r["area_N"] for r in odd], s=45, color=BLUE,
               edgecolor="#fcfcfb")
    x = np.linspace(3.1, max(r["sys_rev"] for r in odd) * 1.02, 50)
    ax.plot(x, 2 / PI * x ** 2, color=INK2, ls="--", lw=1.4)
    ax.text(x[-1], 2 / PI * x[-1] ** 2, "ρ = 1 ", ha="right", va="bottom", color=INK2)
    ax.set_xlabel("sys_rev(N)"); ax.set_ylabel("Area(N)")
    ax.set_title(f"{len(odd)} random odd cubics, χ(N) odd")
    fig.tight_layout()
    save_fig(fig, "a01_odd_s3")


if __name__ == "__main__":
    sys.exit(main())
