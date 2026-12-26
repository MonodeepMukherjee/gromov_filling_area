"""Surfaces of constant curvature with one geodesic boundary circle, as glued right-angled hexagons.

A cubic one-face ribbon graph of genus g gives 4g-2 hexagons. Hexagon h has corners c = 3h, 3h+1,
3h+2. Going round it with the interior on the left we meet: boundary arc c, seam c, next arc, ...
`mate[c]` is the seam glued to seam c. Seam lengths are free; they determine everything.
Lengths here are hyperbolic (curvature -1). Rescaling the boundary to 2 pi gives K = -k^2 with
k = L / (2 pi) and area 2 pi (2g - 1) / k^2.
"""
import numpy as np
from numba import njit


def faces(mate):
    """Cyclic order of the arcs along the boundary (list of lists, one per boundary circle)."""
    seen, out = set(), []
    for c0 in range(len(mate)):
        if c0 in seen:
            continue
        c, f = c0, []
        while c not in seen:
            seen.add(c); f.append(c)
            c = nxt(mate[c])            # end of arc c = start of seam c = end of seam mate[c]
        out.append(f)
    return out


def nxt(c):
    return c - c % 3 + (c + 1) % 3


def prv(c):
    return c - c % 3 + (c + 2) % 3


def canonical(mate):
    """Relabelling-invariant form, so that isomorphic gluings compare equal."""
    best = None
    for r in range(len(mate)):
        new = {}; order = []; stack = [r]
        while stack:
            c = stack.pop(0)
            if c in new:
                continue
            for d in (c, nxt(c), prv(c)):
                new[d] = len(order); order.append(d)
            stack += [mate[d] for d in (c, nxt(c), prv(c))]
        if len(order) < len(mate):
            return None                 # disconnected
        key = tuple(new[mate[d]] for d in order)
        best = key if best is None or key < best else best
    return best


def random_gluing(g, rng):
    n = 12 * g - 6
    while True:
        p = rng.permutation(n); m = np.empty(n, int)
        m[p[::2]] = p[1::2]; m[p[1::2]] = p[::2]
        if len(faces(m)) == 1:
            key = canonical(m)
            if key is not None:
                return key


def arcs(delta):
    """Arc c lies between seam c-1 and seam c, opposite seam c+1. `delta` is indexed by corner."""
    d = delta.reshape(-1, 3); C, S = np.cosh(d), np.sinh(d)
    p, o = np.roll(np.arange(3), 1), np.roll(np.arange(3), -1)
    return np.arccosh((C[:, p] * C + C[:, o]) / (S[:, p] * S)).ravel()


def positions(mate, a):
    f = faces(mate)[0]; s = np.zeros(len(mate)); t = 0.
    for c in f:
        s[c] = t; t += a[c]
    return s, t


@njit(cache=True, error_model="numpy")
def go(F, l):
    """Move a frame (columns: point, tangent, left normal) forward by l, in place."""
    c, s = np.cosh(l), np.sinh(l)
    for i in range(3):
        p, t = F[i, 0], F[i, 1]
        F[i, 0] = c * p + s * t; F[i, 1] = s * p + c * t


@njit(cache=True, error_model="numpy")
def left(F):
    for i in range(3):
        t, n = F[i, 1], F[i, 2]
        F[i, 1] = n; F[i, 2] = -t


@njit(cache=True, error_model="numpy")
def back(F):
    for i in range(3):
        F[i, 1] = -F[i, 1]; F[i, 2] = -F[i, 2]


@njit(cache=True, error_model="numpy")
def _orthos(mate, delta, a, s, cut, cap):
    """Common perpendiculars of length < cut, each starting in the arc that contains its foot.

    Coordinates: base frame at the start of arc c0, signature (-, +, +)."""
    out = np.empty((cap, 5)); code = np.empty((cap, 2), np.int64); n = 0
    N = len(mate); sh = np.sinh(cut); F = np.empty((3, 3))
    stF = np.empty((400, 3, 3)); stc = np.empty(400, np.int64); stk = np.empty(400, np.int64)
    for c0 in range(N):
        F[:] = np.eye(3); c = c0; sp = 0
        for k0 in (4, 5, 6):               # the three seams of the base hexagon
            go(F, a[c]); left(F)
            stF[sp] = F; stc[sp] = c; stk[sp] = k0; sp += 1
            go(F, delta[c]); left(F)
            c = c - c % 3 + (c + 1) % 3
        ca, sa = np.cosh(a[c0]), np.sinh(a[c0])
        while sp:
            sp -= 1
            F[:] = stF[sp]; c = stc[sp]; k = stk[sp]
            # distance from arc c0 (not from its whole line) to the seam's line
            m0, m1 = F[0, 2], F[1, 2]
            lo = min(abs(m0), abs(-m0 * ca + m1 * sa))
            if abs(m1) < abs(m0) and 0 < np.arctanh(m1 / m0) < a[c0]:
                lo = np.sqrt(m0 * m0 - m1 * m1)
            if lo > sh:
                continue
            c = mate[c]
            go(F, delta[c]); back(F)       # start of the glued seam, seen from the new hexagon
            for j in range(2):
                go(F, delta[c]); left(F)
                c = c - c % 3 + (c + 1) % 3
                ch = -F[2, 2]
                if 1 + 1e-12 < ch < 1e12:
                    d = np.arccosh(ch); r = F[1, 2] / F[0, 2]
                    if d < cut and abs(r) < 1:
                        u = np.arctanh(r); v = np.arctanh(-F[2, 1] / F[2, 0])
                        if -1e-9 <= u <= a[c0] + 1e-9:
                            if n == cap:
                                raise ValueError("raise cap")
                            out[n, 0] = d; out[n, 1] = s[c0] + u; out[n, 2] = s[c] + v
                            out[n, 3] = c0; out[n, 4] = c
                            code[n, 0] = c0; code[n, 1] = 2 * k + j; n += 1
                go(F, a[c]); left(F)
                if sp >= 400 or k > 2 ** 59:
                    raise ValueError("search too deep")
                stF[sp] = F; stc[sp] = c; stk[sp] = 2 * k + j; sp += 1
    return out[:n], code[:n]


@njit(cache=True, error_model="numpy")
def follow(mate, delta, a, s, L, code):
    """Antipodal distance minus L/2 for given path codes (see _orthos and antipodal)."""
    out = np.empty(len(code)); F = np.empty((3, 3))
    for i in range(len(code)):
        c0, k = code[i, 0], code[i, 1]; F[:] = np.eye(3); c = c0
        top = 0
        while (k >> top) > 7:
            top += 1                       # number of left/right choices after the first seam
        first = (k >> top) - 4
        go(F, a[c]); left(F)
        for _ in range(first):
            go(F, delta[c]); left(F)
            c = c - c % 3 + (c + 1) % 3
            go(F, a[c]); left(F)
        for b in range(top - 1, -1, -1):
            c = mate[c]
            go(F, delta[c]); back(F)
            for q in range(((k >> b) & 1) + 1):
                go(F, delta[c]); left(F)
                c = c - c % 3 + (c + 1) % 3
                if b > 0 or q < ((k >> b) & 1):
                    go(F, a[c]); left(F)
        d = np.arccosh(max(-F[2, 2], 1.))
        D = abs(s[c0] + np.arctanh(F[1, 2] / F[0, 2]) - s[c] - np.arctanh(-F[2, 1] / F[2, 0])) % L
        D = min(D, L - D)
        out[i] = 2 * np.arcsinh(np.sinh(d / 2) * np.cosh((L / 2 - D) / 2)) - L / 2
    return out


def orthos(mate, delta, cut=None, cap=100000):
    """Array of (length, foot 1, foot 2, arc 1, arc 2), path codes, and the boundary length L."""
    a = arcs(delta); s, L = positions(mate, a)
    o, c = _orthos(np.asarray(mate), delta, a, s, L / 2 if cut is None else cut, cap)
    ok = np.isfinite(o).all(1)         # feet lost to rounding occur only for very short seams
    return o[ok], c[ok], L


def antipodal(o, L):
    """Distance between the antipodal boundary points best served by each perpendicular."""
    D = np.abs(o[:, 1] - o[:, 2]) % L; D = np.minimum(D, L - D)
    return 2 * np.arcsinh(np.sinh(o[:, 0] / 2) * np.cosh((L / 2 - D) / 2)), D


@njit(cache=True, error_model="numpy")
def _closed(mate, delta, a, depth):
    """Smallest trace > 3 among closed seam-crossing paths with at most `depth` crossings."""
    N = len(mate); best = 1e300; F = np.empty((3, 3))
    stF = np.empty((60, 3, 3)); stc = np.empty(60, np.int64); std = np.empty(60, np.int64)
    for c0 in range(N):
        stF[0] = np.eye(3); stc[0] = c0; std[0] = 0; sp = 1      # frame at the start of seam c0
        while sp:
            sp -= 1
            F[:] = stF[sp]; c = mate[stc[sp]]; d = std[sp] + 1
            go(F, delta[c]); back(F)
            for j in range(2):
                go(F, delta[c]); left(F)
                c = c - c % 3 + (c + 1) % 3
                go(F, a[c]); left(F)
                if c == c0:
                    t = F[0, 0] + F[1, 1] + F[2, 2]
                    if 3 + 1e-9 < t < best:
                        best = t
                if d < depth:
                    stF[sp] = F; stc[sp] = c; std[sp] = d; sp += 1
    return best


def systole(mate, delta, depth=13):
    """Shortest closed geodesic crossing at most `depth` seams (longer words are not searched)."""
    t = _closed(np.asarray(mate), delta, arcs(delta), depth)
    return float(np.arccosh((t - 1) / 2))
