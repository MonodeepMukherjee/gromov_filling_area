"""Figure: two hemispheres of 21 squares against one disk of 41 squares (n = 7).

The disk is the certified surface in ``results/finsler/double_filling_n7.json``: its boundary runs
twice round C_14 and all graph distances between boundary points are at least those of C_14.
"""

from __future__ import annotations

import json
from collections import defaultdict

import numpy as np
from matplotlib.collections import PolyCollection
from scipy.interpolate import CubicSpline
from scipy.optimize import brentq, minimize

from style import INK, INK2, ORANGE, RES, SURFACE, footer, heading, plt, save


def glue(squares):
    """Corner classes of the abstract surface: glue two sides when they cancel."""
    side = defaultdict(list)
    for i, q in enumerate(squares):
        for j in range(4):
            side[frozenset((q[j], q[(j + 1) % 4]))].append((i, j, q[j], q[(j + 1) % 4]))
    par = {(i, j): (i, j) for i in range(len(squares)) for j in range(4)}

    def find(x):
        while par[x] != x:
            par[x] = par[par[x]]
            x = par[x]
        return x

    free, partner = [], {}
    for sides in side.values():
        (i, j, a, b), (k, m, c, d) = sides
        if (a, b) == (d, c):
            par[find((i, j))] = find((k, (m + 1) % 4))
            par[find((i, (j + 1) % 4))] = find((k, m))
            partner[(i, j)], partner[(k, m)] = (k, m), (i, j)
        else:
            free += [(i, j), (k, m)]
    ids = {v: t for t, v in enumerate(sorted({find(x) for x in par}))}
    Q = [[ids[find((i, j))] for j in range(4)] for i in range(len(squares))]
    code = {Q[i][j]: squares[i][j] for i in range(len(squares)) for j in range(4)}
    nxt = {Q[i][j]: Q[i][(j + 1) % 4] for i, j in free}
    B = [next(iter(nxt))]
    while nxt[B[-1]] != B[0]:
        B.append(nxt[B[-1]])
    return Q, B, code, free, partner


def outline(Q, B):
    count = defaultdict(int)
    for q in Q:
        for v in q:
            count[v] += 1
    N = len(B)
    corners = [i for i in range(N) if count[B[i]] == 1]
    length = [(b - a) % N for a, b in zip(corners, corners[1:] + corners[:1])]
    # inscribe a pentagon with these side lengths in the unit circle
    R = brentq(lambda r: sum(2 * np.arcsin(x / (2 * r)) for x in length) - 2 * np.pi,
               max(length) / 2 + 1e-9, 100)
    turn = np.array([2 * np.arcsin(x / (2 * R)) for x in length])
    ang = np.pi / 2 + turn[np.argmin(length)] / 2 - np.concatenate(
        [[0], np.cumsum(np.roll(turn, -int(np.argmin(length))))])
    out, k = np.zeros((N, 2)), int(np.argmin(length))
    for t in range(len(corners)):
        s = (k + t) % len(corners)
        a, b = (np.array([np.cos(x), np.sin(x)]) for x in ang[t:t + 2])
        u = np.arange(length[s]) / length[s]
        bulge = 0.36 * np.linalg.norm(b - a) * (u * (1 - u))[:, None] * (a + b) / np.linalg.norm(a + b)
        out[(corners[s] + np.arange(length[s])) % N] = a + u[:, None] * (b - a) + bulge
    return out


def layout(Q, B, nv):
    """Rim on a rounded pentagon whose corners are the five rim vertices that lie on one square
    only; interior relaxed so that the squares are as square as they can be."""
    E = sorted({tuple(sorted((q[i], q[(i + 1) % 4]))) for q in Q for i in range(4)})
    E, Qa = np.array(E), np.array(Q)
    P = np.zeros((nv, 2))
    P[B] = outline(Q, B)
    inner = np.setdiff1d(np.arange(nv), B)
    A, rhs = np.zeros((nv, nv)), np.zeros((nv, 2))
    for a, b in E:
        A[a, b] = A[b, a] = -1
    A[np.diag_indices(nv)] = -A.sum(1)
    P[inner] = np.linalg.solve(A[np.ix_(inner, inner)], -(A[np.ix_(inner, B)] @ P[B]) + rhs[inner])

    def energy(z):
        X = P.copy()
        X[inner] = z.reshape(-1, 2)
        G = np.zeros_like(X)
        d = X[E[:, 0]] - X[E[:, 1]]
        s = (d**2).sum(1) - side**2
        e = 9 * (s**2).sum()
        g = 36 * s[:, None] * d
        np.add.at(G, E[:, 0], g)
        np.add.at(G, E[:, 1], -g)
        c = X[Qa]  # parallelogram defect and signed area barrier
        h = c[:, 0] - c[:, 1] + c[:, 2] - c[:, 3]
        e += 0.35 * (h**2).sum()
        for t, sg in enumerate((1, -1, 1, -1)):
            np.add.at(G, Qa[:, t], 0.7 * sg * h)
        for t in range(4):  # every corner stays convex
            p, q, r = c[:, t - 1], c[:, t], c[:, (t + 1) % 4]
            u, v = q - p, r - q
            w = orient * (u[:, 0] * v[:, 1] - u[:, 1] * v[:, 0])
            if (w <= 1e-5).any():
                return 1e9, np.zeros_like(z)
            e += 4e-5 * (1 / w).sum()
            f = (-4e-5 / w**2 * orient)[:, None]
            gu, gv = np.column_stack([v[:, 1], -v[:, 0]]), np.column_stack([-u[:, 1], u[:, 0]])
            np.add.at(G, Qa[:, t - 1], -f * gu)
            np.add.at(G, Qa[:, t], f * (gu - gv))
            np.add.at(G, Qa[:, (t + 1) % 4], f * gv)
        return e, G[inner].ravel()

    side = np.linalg.norm(P[B[1]] - P[B[0]])
    c = P[Qa]
    area = 0.5 * np.sum(c[:, :, 0] * np.roll(c[:, :, 1], -1, 1)
                        - np.roll(c[:, :, 0], -1, 1) * c[:, :, 1], 1)
    orient = np.sign(np.median(area))
    # untangle first: Tutte's drawing has convex faces, so it is a feasible start
    r = minimize(energy, P[inner].ravel(), jac=True, method="L-BFGS-B", options={"maxiter": 4000})
    P[inner] = r.x.reshape(-1, 2)
    return P


def walls(Q, free, partner, P):
    out, seen = [], set()
    for e in free:
        if e in seen:
            continue
        path, x = [], e
        while True:
            i, j = x
            path.append((P[Q[i][j]] + P[Q[i][(j + 1) % 4]]) / 2)
            y = (i, (j + 2) % 4)
            if y in partner:
                x = partner[y]
                continue
            path.append((P[Q[i][y[1]]] + P[Q[i][(y[1] + 1) % 4]]) / 2)
            seen |= {e, y}
            break
        out.append(np.array(path))
    return out


def smooth(path):
    t = np.concatenate([[0], np.cumsum(np.linalg.norm(np.diff(path, axis=0), axis=1))])
    return CubicSpline(t, path)(np.linspace(0, t[-1], 160))


def rosette(n, tilt=0.44, rings=(0, 0.36, 0.67, 1.0)):
    """The round hemisphere seen from above (equal-area projection) with n great circles, n odd,
    each passing the pole at distance ``tilt``; and the dual squares, one for each crossing."""
    proj = lambda X: X[..., :2] / np.sqrt(1 + X[..., 2:])  # noqa: E731
    paths = []
    for m in range(n):
        a = 2 * np.pi * m / n
        near = np.array([np.sin(tilt) * np.cos(a), np.sin(tilt) * np.sin(a), np.cos(tilt)])
        side = np.array([-np.sin(a), np.cos(a), 0])
        t = np.linspace(-np.pi / 2, np.pi / 2, 241)[:, None]
        paths.append(proj(np.cos(t) * near + np.sin(t) * side))
    # corner (m, r): the face behind the r consecutive circles m, ..., m + r - 1
    def corner(m, r):
        c = 2 * np.pi * (m + (r - 1) / 2) / n
        if 2 * r > n:  # rim points come in pairs r = (n - 1) / 2 and (n + 1) / 2
            r = n - r
        return rings[r] * np.array([np.cos(c), np.sin(c)])

    T = np.array([[corner(m + 1, r - 1), corner(m, r), corner(m, r + 1), corner(m + 1, r)]
                  for r in range(1, (n + 1) // 2) for m in range(n)])
    return T, paths


def main():
    rec = json.loads((RES / "double_filling_n7.json").read_text())
    Q, B, code, free, partner = glue(rec["squares"])
    P = layout(Q, B, len(code))
    n = 7
    fig = plt.figure(figsize=(14, 8.7))
    heading(fig, "41 squares do the work of two 21-square hemispheres",
            "Fillings of the 14-cycle without shortcuts. A hemisphere takes 21 squares, two of them "
            "42. A single disk whose rim runs twice round the cycle\ntakes 41, that is 20½ per turn: "
            "at n = 7 rational chains beat the hemisphere for the first time.", gap=0.05)
    T, paths = rosette(n)
    disc = np.exp(1j * np.linspace(0, 2 * np.pi, 400))
    for y in (0.468, 0.102):
        ax = fig.add_axes([0.045, y, 0.215, 0.346])
        ax.add_collection(PolyCollection(T, facecolors="#e9e9e9", edgecolors=SURFACE,
                                         linewidths=2.4))
        ax.add_patch(plt.Circle((0, 0), 1, fc="#e9e9e9", ec="none", zorder=0))
        for w in paths:
            ax.plot(w[:, 0], w[:, 1], color="#6b6b6b", lw=1.4)
        ax.plot(disc.real, disc.imag, color=INK, lw=1.6)
        ax.set_xlim(-1.05, 1.05), ax.set_ylim(-1.05, 1.05), ax.set_aspect("equal"), ax.axis("off")
        fig.text(0.268, y + 0.173, "21", fontsize=27, fontweight="semibold", va="center")
    mid = 0.458
    for x, big in ((0.365, "42"), (0.928, "41")):
        fig.text(x, mid + 0.012, big, fontsize=48, fontweight="semibold", ha="center", va="center")
        fig.text(x, mid - 0.048, "squares for\ntwo turns", fontsize=12.5, color=INK2, ha="center",
                 va="top", linespacing=1.35)
    ax = fig.add_axes([0.405, 0.075, 0.475, 0.765])
    ax.add_collection(PolyCollection(P[np.array(Q)], facecolors="#fdeadf", edgecolors=SURFACE,
                                     linewidths=2.4))
    for w in walls(Q, free, partner, P):
        s = smooth(w)
        ax.plot(s[:, 0], s[:, 1], color=ORANGE, lw=1.7)
    ring = P[B + B[:1]]
    ax.plot(ring[:, 0], ring[:, 1], color=INK, lw=1.8)
    out = ring[:-1] - np.roll(ring[:-1], 1, 0) + np.roll(ring[:-1], -1, 0) - ring[:-1]
    out = np.column_stack([-out[:, 1], out[:, 0]])
    out *= np.sign((out * ring[:-1]).sum(1))[:, None] / np.linalg.norm(out, axis=1)[:, None]
    deg = defaultdict(int)
    for q in Q:
        for v in q:
            deg[v] += 1
    for v in sorted(set(code) - set(B)):
        if deg[v] != 4:
            ax.plot(*P[v], "o", ms=19, color=SURFACE, mec=INK, mew=1.4, zorder=5)
            ax.text(*P[v], str(deg[v]), fontsize=11.5, fontweight="semibold", ha="center",
                    va="center_baseline", zorder=6)
    cyc = {}
    for t in range(2 * n):
        d = [min((t - p) % (2 * n), (p - t) % (2 * n)) for p in range(n + 1)]
        cyc[sum(1 << p for p in range(n) if d[p + 1] > d[p])] = t
    for v, o in zip(B, out):
        ax.text(*(P[v] + 0.062 * o), str(cyc[code[v]]), fontsize=11, color=INK2, ha="center",
                va="center")
    lo, hi = ring.min(0), ring.max(0)
    ax.set_xlim(lo[0] - 0.1, hi[0] + 0.1), ax.set_ylim(lo[1] - 0.1, hi[1] + 0.1)
    ax.set_aspect("equal"), ax.axis("off")
    footer(fig, "Curves are the walls dual to the squares, so every square is one crossing. Rim "
                "numbers name the points of the 14-cycle; each is met twice. Circled: interior "
                "vertices where 3 or 5 squares meet instead of 4.\nThe gluing pattern is checked in "
                "exact arithmetic and in Lean (CalibrationGapN7.lean). The planar drawing is only a "
                "layout.", y=0.022)
    save(fig, "03_fortyone_squares")


if __name__ == "__main__":
    main()
