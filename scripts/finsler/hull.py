"""The bipartite injective hull of the cycle C_{2n}, stored as bit strings.

A vertex is a sign vector ``s`` in {-1, 1}^n (bit ``i`` of the code is 1 when ``s_i = +1``). Its
height function is ``f(0) = (n - sum s) / 2``, ``f(p + 1) = f(p) + s_p``, extended by
``f(p + n) = n - f(p)``. Two vertices are adjacent when their heights differ by exactly 1
everywhere, which happens when the flipped positions are odd in number and alternate in sign.
There are ``(3^n - 1) / 2`` edges.

Every square-celled even surface that fills C_{2n} without shortcuts maps to this graph by a
1-Lipschitz, parity-preserving retraction, so squares of the hull are the only cells needed.

The dihedral group of order 4n acts by ``rot`` (keeps the orientation of the cycle) and ``refl``
(reverses it). Edge functions are symmetrised with the matching character (+1, -1).
"""

from __future__ import annotations

import numba as nb
import numpy as np


@nb.njit(cache=True)
def rot(n, s):
    """(s_0, ..., s_{n-1}) -> (s_1, ..., s_{n-1}, -s_0)."""
    return (s >> 1) | ((1 - (s & 1)) << (n - 1))


@nb.njit(cache=True)
def refl(n, s):
    r = 0
    for i in range(n):
        if (s >> i) & 1:
            r |= 1 << (n - 1 - i)
    return r


@nb.njit(cache=True)
def flip_masks(n, s, out):
    """All admissible flip masks at ``s`` (odd size, alternating signs); returns their number."""
    cnt = top = 0
    mask = np.empty(1 << n, np.int64)
    last = np.empty(1 << n, np.int64)
    size = np.empty(1 << n, np.int64)
    for i in range(n):
        mask[top], last[top], size[top] = 1 << i, i, 1
        top += 1
    while top:
        top -= 1
        m, p, k = mask[top], last[top], size[top]
        if k & 1:
            out[cnt] = m
            cnt += 1
        for j in range(p + 1, n):
            if ((s >> j) & 1) != ((s >> p) & 1):
                mask[top], last[top], size[top] = m | (1 << j), j, k + 1
                top += 1
    return cnt


@nb.njit(cache=True)
def ternary(n):
    t = np.zeros(1 << n, np.int64)
    for m in range(1 << n):
        v, p = 0, 1
        for i in range(n):
            if (m >> i) & 1:
                v += p
            p *= 3
        t[m] = v
    return t


@nb.njit(cache=True)
def edge_code(tern, u, v):
    """Code of the undirected edge and the sign of the direction u -> v."""
    m = u ^ v
    i = 0
    while not (m >> i) & 1:
        i += 1
    return 2 * tern[m] + tern[u & ~m], (1 if ((u >> i) & 1) == 0 else -1)


@nb.njit(cache=True)
def _orbits(n, tern):
    var = np.zeros(3**n, np.int32)
    sgn = np.zeros(3**n, np.int8)
    masks = np.empty(1 << n, np.int64)
    size, first = [], []
    nv = 0
    for u in range(1 << n):
        for t in range(flip_masks(n, u, masks)):
            v = u ^ masks[t]
            c, s0 = edge_code(tern, u, v)
            if var[c]:
                continue
            nv += 1
            a, b, cnt, zero = u, v, 0, False
            for r in range(2):
                chi = 1 if r == 0 else -1
                for _ in range(2 * n):
                    cc, ss = edge_code(tern, a, b)
                    val = chi * ss * s0
                    if var[cc] == 0:
                        var[cc], sgn[cc] = nv, val
                        cnt += 1
                    elif sgn[cc] != val:
                        zero = True
                    a, b = rot(n, a), rot(n, b)
                a, b = refl(n, a), refl(n, b)
            size.append(-cnt if zero else cnt)
            first.append((np.int64(u), np.int64(v)))
    return var, sgn, np.array(size), first


class Hull:
    """Edge orbits of the hull. ``idx[code]`` is the orbit of an edge (-1: forced to zero)."""

    def __init__(self, n):
        self.n = n
        self.tern = ternary(n)
        var, self.sgn, size, first = _orbits(n, self.tern)
        keep = np.nonzero(size > 0)[0]
        new = np.full(len(size) + 1, -1, np.int32)
        new[keep + 1] = np.arange(len(keep))
        self.idx = np.where(var > 0, new[var], -1).astype(np.int32)
        self.k = len(keep)
        # representative directed edge of each orbit, oriented so that alpha(u -> v) = +x_i
        self.rep = []
        for i in keep:
            u, v = map(int, first[i])
            c, s = edge_code(self.tern, u, v)
            self.rep.append((u, v) if s * self.sgn[c] > 0 else (v, u))

    def var(self, u, v):
        """(orbit, sign) with alpha(u -> v) = sign * x[orbit]; orbit -1 means 0."""
        c, s = edge_code(self.tern, u, v)
        return int(self.idx[c]), int(s * self.sgn[c])

    def cycle(self):
        """Codes of the vertices 0, 1, ..., 2n - 1 of C_{2n}."""
        n, out = self.n, []
        for k in range(2 * n):
            d = [min((k - p) % (2 * n), (p - k) % (2 * n)) for p in range(n + 1)]
            out.append(sum(1 << p for p in range(n) if d[p + 1] > d[p]))
        return out


def heights(n, s):
    """Heights f(0), ..., f(n - 1) of a vertex code."""
    sg = [1 if (s >> i) & 1 else -1 for i in range(n)]
    f = [(n - sum(sg)) // 2]
    for i in range(n - 1):
        f.append(f[-1] + sg[i])
    return f


@nb.njit(cache=True)
def orbit_reps(n):
    seen = np.zeros(1 << n, np.bool_)
    out = []
    for u in range(1 << n):
        if seen[u]:
            continue
        out.append(u)
        a = u
        for _ in range(2):
            for _ in range(2 * n):
                seen[a] = True
                a = rot(n, a)
            a = refl(n, a)
    return np.array(out)


@nb.njit(cache=True)
def neighbours(n):
    """Adjacency in CSR form."""
    ptr = np.zeros((1 << n) + 1, np.int64)
    adj = np.empty(3**n - 1, np.int32)
    masks = np.empty(1 << n, np.int64)
    k = 0
    for u in range(1 << n):
        for t in range(flip_masks(n, u, masks)):
            adj[k] = u ^ masks[t]
            k += 1
        ptr[u + 1] = k
    return ptr, adj
