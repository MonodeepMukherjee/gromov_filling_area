#!/usr/bin/env python3
"""Approach 7: ovalless real algebraic curves of bidegree (3,3) in S^2 x S^2.

P(z,w) = sum a_ij z^i w^j (i,j <= 3) with a_{3-i,3-j} = (-1)^{i+j} conj(a_ij) is invariant under
(antipode, antipode), which has no fixed point on CP^1 x CP^1.  A smooth X = {P=0} is a genus-4
curve with tau free: genus-2 fillings again, and EVERY non-hyperelliptic genus-4 curve lies on
a quadric, so this is the generic complex structure of its type.  Metrics: induced from
S^2(a) x S^2(b).  By Wirtinger Area(X) = 3*4 pi (a^2 + b^2), a check on the mesh.

X is meshed as a 3-sheeted cover of the z-sphere whose 12 branch points are mesh vertices.
"""
import itertools

import numpy as np
from scipy.spatial import ConvexHull, cKDTree

from common import (BLUE, ORANGE, PI, bound_line, components, displacement, euler, heron,
                    path, plt_setup, rho, save_fig, save_json, steiner, surf3d)

PERM = np.array(list(itertools.permutations(range(3))))


def s2c(p):
    return (p[..., 0] + 1j * p[..., 1]) / (1 - p[..., 2])


def c2s(z):
    d = 1 + np.abs(z) ** 2
    return np.stack([2 * z.real / d, 2 * z.imag / d, (np.abs(z) ** 2 - 1) / d], -1)


def real_poly(rng):
    a = rng.normal(size=(4, 4)) + 1j * rng.normal(size=(4, 4))
    return project(a)


def project(a):
    s = (-1.) ** np.add.outer(np.arange(4), np.arange(4))
    a = (a + s * np.conj(a[::-1, ::-1])) / 2
    return a / np.linalg.norm(a)


def roots(a, p):
    """The three w over sphere points p, as points of S^2: (n, 3, 3)."""
    z = s2c(p)
    big = np.abs(z) > 1                              # homogeneous evaluation for stability
    u = np.where(big, 1 / np.where(big, z, 1), z)
    pw = u[:, None] ** np.arange(4)
    c = np.where(big[:, None], pw[:, ::-1] @ a, pw @ a)
    C = np.zeros((len(p), 3, 3), complex)
    C[:, 1, 0] = C[:, 2, 1] = 1
    C[:, :, 2] = -c[:, :3] / c[:, 3:]
    return c2s(np.linalg.eigvals(C))


def branch(a):
    th = np.exp(2j * PI * np.arange(16) / 16)
    d, c, b, A = (th[:, None] ** np.arange(4) @ a).T
    disc = b * b * c * c - 4 * A * c ** 3 - 4 * b ** 3 * d - 27 * A * A * d * d + 18 * A * b * c * d
    co = np.fft.fft(disc) / 16
    return c2s(np.roots(co[:13][::-1]))


def match(R, S):
    """Permutation q with S[q[s]] continuing R[s]."""
    d = np.linalg.norm(R[:, :, None] - S[:, None], axis=3)
    cost = np.stack([d[:, np.arange(3), p].sum(1) for p in PERM], 1)
    return PERM[np.argmin(cost, 1)]


def mesh(a, n, rng):
    B = branch(a)
    i = np.arange(n) + .5
    ph = np.arccos(1 - i / n); th = PI * (1 + 5 ** .5) * i
    H = np.stack([np.sin(ph) * np.cos(th), np.sin(ph) * np.sin(th), np.cos(ph)], 1)
    half = [B[k] for k in range(12) if B[k] @ [.3, .5, .8] > 0]
    assert len(half) == 6
    B = np.array(half)
    ring = []
    for b in B:                                     # graded rings: w ~ sqrt near branches
        u = np.linalg.svd(b[None])[2][1:]
        for r in (.02, .05, .1, .17):
            t = np.linspace(0, 2 * PI, 9)[:-1] + r * 40
            ring.append(b * np.cos(r) + np.sin(r) * (np.cos(t)[:, None] * u[0]
                                                     + np.sin(t)[:, None] * u[1]))
    X = np.concatenate([H] + ring)
    allb = np.r_[B, -B]
    far = np.linalg.norm(H[:, None] - allb[None], axis=2).min(1) > .2
    X = np.concatenate([H[far]] + ring)
    P = np.r_[B, X, -B, -X]
    m = len(P) // 2
    T = ConvexHull(P).simplices
    nb = len(B)
    isb = np.zeros(len(P), bool); isb[:nb] = isb[m:m + nb] = True
    W = roots(a, P)
    for v in np.flatnonzero(isb):                   # merge the double root
        d = [np.linalg.norm(W[v, x] - W[v, y]) for x, y in ((0, 1), (0, 2), (1, 2))]
        x, y = ((0, 1), (0, 2), (1, 2))[int(np.argmin(d))]
        c = W[v, x] + W[v, y]; c /= np.linalg.norm(c)
        o = W[v, 3 - x - y].copy()
        W[v] = [c, c, o]
    lab = np.arange(3 * len(P)).reshape(-1, 3)
    lab[isb, 1] = lab[isb, 0]
    e = np.unique(np.sort(np.concatenate([T[:, [0, 1]], T[:, [1, 2]], T[:, [0, 2]]]), 1), axis=0)
    sw = isb[e[:, 0]]
    e[sw] = e[sw][:, ::-1]                          # continue from the regular end
    cur, q = W[e[:, 0]], np.tile(np.arange(3), (len(e), 1))
    steps = 10
    for s in range(1, steps + 1):
        x = P[e[:, 0]] * (1 - s / steps) + P[e[:, 1]] * (s / steps)
        x /= np.linalg.norm(x, axis=1, keepdims=True)
        S = roots(a, x) if s < steps else W[e[:, 1]]
        p = match(cur, S)
        cur = np.take_along_axis(S, p[:, :, None], 1)
        q = p
    # q maps sheet of e0 to sheet of e1
    d = {(int(x), int(y)): r for (x, y), r in zip(e, q)}
    F = []
    for t in T:
        t = sorted(t, key=lambda v: isb[v])         # regular vertices first
        u, v, w = map(int, t)
        uv = d[(u, v)] if (u, v) in d else np.argsort(d[(v, u)])
        uw = d[(u, w)] if (u, w) in d else np.argsort(d[(w, u)])
        for s in range(3):
            if not isb[w] and (v, w) in d and d[(v, w)][uv[s]] != uw[s]:
                return None
            F.append((lab[u, s], lab[v, uv[s]], lab[w, uw[s]]))
    F = np.array(F)
    used, inv = np.unique(F, return_inverse=True)
    F = inv.reshape(-1, 3)
    Z, Y = P[used // 3], W[used // 3, used % 3]
    dd, tau = cKDTree(np.c_[Z, Y]).query(-np.c_[Z, Y])
    if dd.max() > 1e-3 or (tau[tau] != np.arange(len(tau))).any():
        return None
    return Z, Y, F, tau


def measure(M, a, b, k=1):
    Z, Y, F, tau = M
    X = np.c_[a * Z, b * Y]
    L = np.stack([np.linalg.norm(X[F[:, (e + 1) % 3]] - X[F[:, e]], axis=1) for e in range(3)], 1)
    G, E = steiner(len(X), F, L, k)
    s, arg = displacement(G, tau, np.flatnonzero(np.arange(len(X)) < tau), net=64)
    A = heron(L).sum() / 2
    return dict(area_N=A, wirtinger=6 * PI * (a * a + b * b), sys_rev=s, rho=rho(A, s)), \
        (G, tau, arg, E)


def main():
    rng = np.random.default_rng(4)
    rows, best = [], None
    fails = 0
    for i in range(34):
        if i < 14 or best is None:
            a = real_poly(rng)
        else:
            a = project(best[1] + rng.normal(size=(4, 4, 2)) @ [1, 1j] * .06)
        M = mesh(a, 450, rng)
        if M is None or components(len(M[0]), M[2]) != 1 or euler(len(M[0]), M[2]) != -6:
            fails += 1
            continue
        for t in ((.15, .3, .5) if i < 14 else (best[2],)):
            ang = t * PI / 2
            r, aux = measure(M, np.cos(ang), np.sin(ang))
            r["mix"], r["phase"] = t, "random" if i < 14 else "refine"
            rows.append(r)
            if best is None or r["rho"] < best[0]:
                best = (r["rho"], a, t, M, aux, r)
                print(i, r, flush=True)
    print("meshed", 34 - fails, "failed", fails, "Wirtinger error max",
          max(abs(r["area_N"] / r["wirtinger"] - 1) for r in rows), flush=True)
    save_json("a07_real_curves", dict(rows=rows, failed_meshes=fails, best=dict(
        rho=best[0], mix=best[2], re=best[1].real.tolist(), im=best[1].imag.tolist())))
    plt = plt_setup()
    fig = plt.figure(figsize=(12.5, 4.2))
    Z, Y, F, tau = best[3]
    G, tau, arg, E = best[4]
    pt = path(G, arg, tau[arg])
    for i, (X, nm) in enumerate(((Z, "z"), (Y, "w"))):
        ax = fig.add_subplot(1, 3, i + 1, projection="3d")
        # sheet-independent height field drawn as radial offset by the other coordinate
        O = Y if i == 0 else Z
        S = X * (1 + .22 * O[:, 2:])
        surf3d(ax, S, F, c=O[F].mean(1)[:, 2], alpha=.5, lim=.95)
        q = np.array([S[v] if v < len(S) else S[E[v - len(S)]].mean(0) for v in pt])
        ax.plot(*(1.03 * q).T, color=ORANGE, lw=3, zorder=10)
        ax.set_title(f"Genus-4 curve over the {nm}-sphere (3 sheets)\noffset = height of other "
                     "factor; orange: x → τx")
    ax = fig.add_subplot(133)
    for ph, c, x0 in (("random", BLUE, 0), ("refine", ORANGE, 1)):
        q = [r["rho"] for r in rows if r["phase"] == ph]
        ax.scatter(x0 + rng.uniform(-.25, .25, len(q)), q, s=28, color=c, alpha=.7, lw=0)
    ax.set_xticks([0, 1], ["random curves", "local refinement"]); ax.set_ylim(.8, None)
    bound_line(ax); ax.set_ylabel("ρ"); ax.set_title("Bidegree (3,3), induced metrics")
    fig.tight_layout(); save_fig(fig, "a07_real_curves")


if __name__ == "__main__":
    main()
