"""Step 3, from the hemisphere: triangulated image of the round hemisphere in E(X_8), then
area reduction over interior vertices with the rim fixed (local finite-difference gradients).
"""
import numpy as np
from dim4 import bh4, to_l
from hemisphere import area

PI = np.pi


def hemi_points(nr, nt):
    """Image of the hemisphere: rings R_k (polar angle from the pole), T_j azimuths. Returns the
    l-coordinates on a (nr+1) x nt grid, the rim at R = pi/2, and the triangulation."""
    r = PI / 2 * np.arange(nr + 1) / nr
    t = 2 * PI * np.arange(nt) / nt
    R, T = np.meshgrid(r, t, indexing="ij")
    th = PI / 4 * np.arange(4)                     # first four anchors
    D = np.arccos(np.clip(np.sin(R)[..., None] * np.cos(T[..., None] - th), -1, 1))
    l = to_l(D).reshape(-1, 4)
    I, J = np.meshgrid(np.arange(nr), np.arange(nt), indexing="ij")
    a, b = I * nt + J, I * nt + (J + 1) % nt
    q = np.stack([a, a + nt, b + nt, b], -1).reshape(-1, 4)
    F = np.vstack([q[:, [0, 1, 2]], q[:, [0, 2, 3]]])
    return l, F, nr * nt


def tri_area(P, F):
    return 0.5 * sum(bh4(P[b] - P[a], P[c] - P[a]) for a, b, c in F)


def reduce_area(P, F, rim, iters=60, h=1e-6, log=False):
    """Gradient descent with backtracking; interior gradient by one-sided differences per vertex."""
    n = len(P)
    free = np.setdiff1d(np.arange(n), rim)
    adj = [[] for _ in range(n)]
    for t, tri in enumerate(F):
        for v in tri:
            adj[v].append(t)

    def local(P, v):
        return 0.5 * sum(bh4(P[b] - P[a], P[c] - P[a]) for a, b, c in (F[t] for t in adj[v]))

    def grad():
        g = np.zeros_like(P)
        for v in free:
            base = local(P, v)
            for k in range(4):
                Q = P.copy()
                Q[v, k] += h
                g[v, k] = (local(Q, v) - base) / h
        return g

    A = tri_area(P, F)
    step = 0.05
    for it in range(iters):
        g = grad()
        while step > 1e-8:
            Q = P.copy()
            Q[free] -= step * g[free] / (np.abs(g[free]).max() + 1e-12)
            Q[free] = np.clip(Q[free], -PI / 4, PI / 4)   # stay inside the cell E(X_8)
            Aq = tri_area(Q, F)
            if Aq < A:
                P, A = Q, Aq
                step *= 1.5
                break
            step *= 0.5
        if log and it % 10 == 0:
            print("  it", it, "area", A, "step", step, flush=True)
        if step <= 1e-8:
            break
    return P, A


if __name__ == "__main__":
    import time
    for nr, nt in ((12, 32),):
        l, F, nrim = hemi_points(nr, nt)
        rim = np.arange(nrim - 0, nrim + 0)  # placeholder, replaced below
        rimidx = np.arange(nr * nt, (nr + 1) * nt)  # last ring is the rim R = pi/2
        print("in cube:", np.abs(l).max() <= PI / 4 + 1e-9, "hemisphere area(n=4)", area(4))
        t = time.time()
        A0 = tri_area(l, F)
        print("triangulated hemisphere", nr, nt, A0, "time", round(time.time() - t, 2),
              flush=True)
        P, A = reduce_area(l, F, rimidx, iters=150, log=True)
        print("in cell after reduction:", np.abs(P).max() <= PI / 4 + 1e-9)
        np.savez_compressed("/tmp/claude-0/s/015669248445/scratchpad/hemi4_reduced.npz", P=P, F=F)
        print("reduced", A, "time", round(time.time() - t, 1), flush=True)
