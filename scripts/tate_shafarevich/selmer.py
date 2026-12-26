"""Selmer bodies: which periods can a 1-Lipschitz multi-valued function with given rim values have?

K(phi) = {periods a : some closed 1-form of norm <= 1 has periods a and rim values phi}.
Then Area >= pi^2/2 + max <a, b> over a in K(phi), b in K(psi), phi and psi being the distances
to two boundary points a quarter turn apart.  Every reported bound is recomputed from the
functions themselves (feasibility restored by scaling), so solver error cannot inflate it.
"""
import clarabel
import numpy as np
from scipy import sparse as sp

from surface import Surface, pairing, rim_distance


TIGHT = 2e-5  # accepted shortfall of the rim scale from 1

SLACK = 1e-5  # solver slack in |grad| <= 1; `certificate` divides it out again


class Body:
    """Support-function queries for K(lam * phi_k)."""

    def __init__(self, M, k, lam=1.0):
        self.M, self.k = M, k
        self.phi = lam * rim_distance(M.N, k)
        F, nf = len(M.tri), M.nv - M.N
        self.nf, self.n = nf, nf + 2 * M.g
        rows, cols, vals = [], [], []
        rhs = np.zeros((F, 3)); rhs[:, 0] = 1 + SLACK
        for c in range(3):
            v = M.tri[:, c]; free = v >= M.N
            for d in range(2):
                r = 3 * np.arange(F) + 1 + d
                G = M.grad[:, d, c]
                rows.append(r[free]); cols.append(v[free] - M.N); vals.append(-G[free])
                rhs[~free, 1 + d] += G[~free] * self.phi[v[~free]]
                for p in range(2 * M.g):
                    J = M.jump[:, c, p]; on = J != 0
                    rows.append(r[on]); cols.append(np.full(on.sum(), nf + p))
                    vals.append(-(G * J)[on])
        self.A = sp.csc_matrix((np.concatenate(vals), (np.concatenate(rows),
                               np.concatenate(cols))), shape=(3 * F, self.n))
        self.b = rhs.ravel()
        self.cones = [clarabel.SecondOrderConeT(3)] * F
        self.set = clarabel.DefaultSettings(); self.set.verbose = False
        self.set.max_threads = 1
        self.set.max_iter = 60

    def solve(self, c):
        """Maximise <c, periods>.  Returns (periods, vertex values, max gradient norm).

        The solver occasionally diverges on a thin cone; then the direction is nudged and the
        slack raised.  The function returned is judged by its own gradient, never by the status.
        """
        c = np.asarray(c, float) / np.linalg.norm(c)
        rng = np.random.default_rng(0)
        for extra in (0, 0, 1e-5, 3e-5, 1e-4, 3e-4):
            b = self.b.copy(); b[::3] += extra
            q = np.zeros(self.n); q[self.nf:] = -c
            s = clarabel.DefaultSolver(sp.csc_matrix((self.n, self.n)), q, self.A, b,
                                       self.cones, self.set).solve()
            x = np.array(s.x)
            f, a = np.r_[self.phi, x[:self.nf]], x[self.nf:]
            norm = float(np.linalg.norm(self.M.gradient(f, a), axis=1).max())
            if norm < 1 + 1e-3:
                return a, f, norm
            c = c + 1e-3 * rng.normal(size=c.shape)
        raise RuntimeError(f"{s.status}, gradient {norm}")


def max_rim_scale(M, k):
    """Largest lam such that lam * phi_k extends to a single-valued 1-Lipschitz function."""
    B = Body(M, k)
    keep = np.r_[np.arange(B.nf), [B.nf]]
    F = len(M.tri)
    fixed = B.b.reshape(F, 3).copy(); fixed[:, 0] = 0
    A = sp.hstack([B.A[:, :B.nf], sp.csc_matrix(-fixed.reshape(-1, 1))]).tocsc()
    b = np.zeros(3 * F); b[::3] = 1 + SLACK
    q = np.zeros(len(keep)); q[-1] = -1
    s = clarabel.DefaultSolver(sp.csc_matrix((len(q), len(q))), q, A, b, B.cones, B.set).solve()
    x = np.array(s.x)
    f = np.r_[x[-1] * B.phi, x[:-1]]
    norm = np.linalg.norm(M.gradient(f, np.zeros(2 * M.g)), axis=1).max()
    return float(x[-1] / max(1., norm))  # attained by f / norm, whatever the solver reports


def polygon(body, n=32):
    """Inner polygon of a two-dimensional K, with the maximising periods."""
    t = 2 * np.pi * np.arange(n) / n
    return np.array([body.solve([np.cos(x), np.sin(x)])[0] for x in t])


def sharp(b):
    """The vector c with <a, b> = c . a."""
    b = np.reshape(b, (-1, 2))
    return np.c_[b[:, 1], -b[:, 0]].ravel()


def best_twist(A, B, starts=3, iters=12, seed=0):
    """Alternating maximisation of the pairing over K(phi) x K(psi)."""
    rng = np.random.default_rng(seed)
    best = None
    for s in range(starts):
        b = rng.normal(size=2 * A.M.g)
        old = -np.inf
        for _ in range(iters):
            a, f, nf = A.solve(sharp(b))
            b, h, nh = B.solve(-sharp(a))
            v = pairing(a, b)
            if v < old + 1e-6:
                break
            old = v
        if best is None or v > best[0]:
            best = (v, a, b, f, h, nf, nh)
    return best


def certificate(M, a, b, f, h):
    """Lower bound for the area, from the functions alone."""
    s = max(1., np.linalg.norm(M.gradient(f, a), axis=1).max())
    t = max(1., np.linalg.norm(M.gradient(h, b), axis=1).max())
    direct = abs(M.wedge(f, a, h, b))
    stokes = abs(M.rim_integral(f, h) + pairing(a, b))
    assert abs(direct - stokes) < 1e-8, (direct, stokes)
    return direct / (s * t)


def valid_filling(g, start=.03, step=.002, **kw):
    """A stretch eps for which no rim vertex has a short cut, and the proof.

    For every rim vertex the exact rim distance extends to a 1-Lipschitz function, so
    d_M(p, x) = d_rim(p, x) for each rim vertex p and every rim point x (up to TIGHT).
    """
    eps = start
    while eps < .1:
        M = Surface(g, eps=eps, **kw)
        if min(max_rim_scale(M, k) for k in (0, M.N // 8, M.N // 3)) >= 1 - TIGHT:
            lam = min(max_rim_scale(M, k) for k in range(M.N))
            if lam >= 1 - TIGHT:
                return M, lam
        eps += step
    raise RuntimeError("no stretch up to 10% removes the short cuts")
