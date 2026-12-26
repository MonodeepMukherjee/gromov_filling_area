"""High-index saddle dynamics for N points on S^2 with the logarithmic energy.

The Hopf circles over the points are the link of a homogeneous polynomial f of degree N. Its phase
is balanced when the points are a critical configuration of  E = - sum_{i<j} log |p_i - p_j|^2,
so every saddle of E is a candidate for an embedded minimal surface of genus (N - 1)^2 in S^3.

The dynamics reverses the force along the k lowest modes of the Hessian. Its stable equilibria are
the saddles of index k, which plain descent cannot reach when k > 0.
"""
from __future__ import annotations

import numpy as np
from numba import njit


@njit(cache=True)
def frames(p):
    n = len(p)
    B = np.empty((n, 3, 2))
    for i in range(n):
        k = np.argmin(np.abs(p[i]))
        a = np.zeros(3)
        a[k] = 1.0
        u = np.array([p[i, 1] * a[2] - p[i, 2] * a[1], p[i, 2] * a[0] - p[i, 0] * a[2],
                      p[i, 0] * a[1] - p[i, 1] * a[0]])
        u /= np.sqrt((u * u).sum())
        B[i, :, 0] = u
        B[i, 0, 1] = p[i, 1] * u[2] - p[i, 2] * u[1]
        B[i, 1, 1] = p[i, 2] * u[0] - p[i, 0] * u[2]
        B[i, 2, 1] = p[i, 0] * u[1] - p[i, 1] * u[0]
    return B


@njit(cache=True)
def energy(p):
    e = 0.0
    for i in range(len(p)):
        for j in range(i):
            e -= np.log(((p[i] - p[j]) ** 2).sum())
    return e


@njit(cache=True)
def force(p, B):
    """Gradient and Hessian of the energy in the tangent frames, and the smallest distance."""
    n = len(p)
    g, H = np.zeros(2 * n), np.zeros((2 * n, 2 * n))
    amb = np.zeros((n, 3))
    dmin = 4.0
    for i in range(n):
        for j in range(n):
            if i == j:
                continue
            d = p[i] - p[j]
            r = (d * d).sum()
            dmin = min(dmin, r)
            amb[i] -= 2 * d / r
            for a in range(2):
                for b in range(2):
                    s, t = 0.0, 0.0
                    for k in range(3):
                        s += B[i, k, a] * B[j, k, b]
                    da = (d * B[i, :, a]).sum()
                    H[2 * i + a, 2 * j + b] = 2 * s / r - 4 * da * (d * B[j, :, b]).sum() / r ** 2
                    t = da * (d * B[i, :, b]).sum()
                    H[2 * i + a, 2 * i + b] += (-2.0 / r if a == b else 0.0) + 4 * t / r ** 2
    for i in range(n):
        rad = (amb[i] * p[i]).sum()
        for a in range(2):
            g[2 * i + a] = (amb[i] * B[i, :, a]).sum()
            H[2 * i + a, 2 * i + a] -= rad
    return g, H, np.sqrt(dmin)


@njit(cache=True)
def step(p, B, y):
    q = p.copy()
    for i in range(len(p)):
        q[i] += B[i, :, 0] * y[2 * i] + B[i, :, 1] * y[2 * i + 1]
        q[i] /= np.sqrt((q[i] ** 2).sum())
    return q


@njit(cache=True)
def dynamics(p, k, steps=600, tol=1e-12, strict=False):
    """Index-k saddle dynamics with Newton-like step lengths. Returns (points, residual).

    Near a critical point Newton's method takes over; if strict, only when the index is k, so that
    a small push away from another saddle does not fall back onto it."""
    res = 1e9
    for _ in range(steps):
        B = frames(p)
        g, H, dmin = force(p, B)
        res = np.sqrt((g * g).sum())
        if res < tol or dmin < 1e-3 or not np.isfinite(res):
            break
        ev, U = np.linalg.eigh(H)
        c = U.T @ g
        y = np.zeros(len(c))
        near = res < 1e-2 and (not strict or (ev < -1e-6).sum() == k)
        for i in range(len(c)):
            if abs(ev[i]) > 1e-7:
                y[i] = -c[i] / ev[i] if near else (c[i] if i < k else -c[i]) / max(abs(ev[i]), .3)
        m = np.abs(y).max()
        if m > .2:
            y *= .2 / m
        p = step(p, B, U @ y)
    return p, res


@njit(cache=True)
def modes(p):
    B = frames(p)
    ev, U = np.linalg.eigh(force(p, B)[1])
    return B, ev, U


def classify(p):
    """Energy, index, and number of flat directions beyond the three rotations."""
    ev = modes(p)[1]
    return energy(p), int((ev < -1e-4).sum()), int((abs(ev) <= 1e-4).sum()) - 3


def key(p):
    return np.sort(np.linalg.norm(p[:, None] - p[None], axis=-1)[np.triu_indices(len(p), 1)])


class Landscape:
    """Distinct critical configurations up to isometries of S^2, and descents between them."""

    def __init__(self, n):
        self.n, self.items, self.edges = n, [], set()

    def add(self, p, res):
        if not res < 1e-9:
            return None
        k, e = key(p), energy(p)
        for i, it in enumerate(self.items):                # loose in the points: a degenerate
            if abs(e - it['energy']) < 1e-7 and abs(k - it['key']).max() < 1e-2:   # minimum is
                return i                                   # found only to low accuracy
        e, index, flat = classify(p)
        self.items.append(dict(points=p, key=k, energy=e, index=index, flat=flat))
        return len(self.items) - 1

    def explore(self, starts=40, seed=0):
        rng = np.random.default_rng(seed)
        t = 2 * np.pi * np.arange(self.n) / self.n
        self.add(*dynamics(np.c_[np.cos(t), np.sin(t), 0 * t], 0))      # the regular polygon
        for k in range(self.n - 1):
            for _ in range(starts):
                p = rng.normal(size=(self.n, 3))
                self.add(*dynamics(p / np.linalg.norm(p, axis=1)[:, None], k))
        done = 0
        while done < len(self.items):                                   # downward search
            it = self.items[done]
            B, ev, U = modes(it['points'])
            for trial in range(24 * it['index']):
                m = it['index'] - 1 - trial % it['index']
                y = U[:, :it['index']] @ rng.normal(size=it['index'])
                q = step(it['points'], B, .05 * y / np.linalg.norm(y))
                j = self.add(*dynamics(q, m, 1500, 1e-12, True))
                if j is not None and self.items[j]['energy'] < it['energy'] - 1e-9:
                    self.edges.add((done, j))
            done += 1
        order = np.argsort([it['energy'] for it in self.items])
        back = {int(o): i for i, o in enumerate(order)}
        self.items = [self.items[o] for o in order]
        self.edges = sorted({(back[i], back[j]) for i, j in self.edges})
        return self
