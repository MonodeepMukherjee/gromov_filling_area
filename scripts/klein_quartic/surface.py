"""The Klein quartic and its competitors as one hyperbolic 14-gon with different side pairings.

The regular 14-gon with interior angles 2 pi/7 has hyperbolic area 8 pi.  Its odd side j is glued
to side j + k by an orientation-preserving isometry:

    k = 1   sphere (genus 0, a control where the answer is known)
    k = 3   the hyperelliptic curve y^2 = x^7 - 1 (Wiman), centre = a generic fixed point of Z7
    k = 5   the Klein quartic, centre = a heptagon centre (one of the 24 flexes)
    k = 7   the hyperelliptic curve again, centre = a Weierstrass point

So the four surfaces have the same polygon, the same hole and the same area; only the gluing
changes.  Deck transformations are SU(1,1) matrices [[a, b], [b*, a*]] acting on the unit disc.

    python3 surface.py        prints the checks quoted in the README
"""
import math

import numpy as np

PI = math.pi
AP = math.acosh(math.cos(PI / 7) / math.sin(PI / 14))              # centre to side
RC = math.acosh(1 / (math.tan(PI / 14) * math.tan(PI / 7)))        # centre to corner
NAMES = {1: "sphere (control)", 3: "Wiman curve, generic Z7 point", 5: "Klein quartic",
         7: "Wiman curve, Weierstrass point"}


def rot(t):
    return np.array([[np.exp(.5j * t), 0], [0, np.exp(-.5j * t)]])


def boost(d):
    c, s = math.cosh(d / 2), math.sinh(d / 2)
    return np.array([[c, s], [s, c]], complex)


def act(g, z):
    return (g[..., 0, 0] * z + g[..., 0, 1]) / (g[..., 1, 0] * z + g[..., 1, 1])


def hdist(z, w):
    """Hyperbolic distance in the unit disc."""
    return 2 * np.arctanh(np.abs((z - w) / (1 - np.conj(z) * w)))


def partner(j, k):
    """The side glued to side j."""
    return (j + k) % 14 if j % 2 else (j - k) % 14


def pairings(k):
    """For every side j the isometry that carries the 14-gon to its neighbour across partner(j)."""
    out = {}
    for j in range(14):
        i = partner(j, k)
        a = rot(2 * PI * j / 14) @ boost(AP)
        b = rot(2 * PI * i / 14) @ boost(AP) @ rot(PI)
        out[j] = b @ np.linalg.inv(a)
    return out


def vertex_classes(k):
    """Number of points of the glued surface that come from corners of the 14-gon."""
    par = list(range(14))                                 # corner c lies between sides c, c+1

    def find(a):
        while par[a] != a:
            a = par[a]
        return a
    for j in range(1, 14, 2):
        i = partner(j, k)
        for p, q in (((j - 1) % 14, i), (j, (i - 1) % 14)):
            par[find(p)] = find(q)
    return len({find(a) for a in range(14)})


def genus(k):
    """Euler characteristic V - 7 + 1 = 2 - 2g."""
    return (2 - (vertex_classes(k) - 6)) // 2


def _key(g):
    x = 2 * g[:, 0, 0] * g[:, 0, 1]                       # hyperboloid image of the centre
    return np.round(np.c_[x.real, x.imag] * 1e3).astype(np.int64)


def elements(k, radius):
    """All deck transformations that move the centre by at most `radius` (identity excluded).

    A geodesic of length R from the centre only meets tiles whose centre is within R + RC, so a
    breadth-first search with that slack is complete.
    """
    gens = np.array(list(pairings(k).values()))
    lim = math.cosh(radius + RC)
    front = np.eye(2, dtype=complex)[None]
    seen, out = _key(front), [front]

    def view(a):
        a = np.ascontiguousarray(a)
        return a.view([('', a.dtype)] * 2).ravel()
    while len(front):
        m = np.einsum('aij,bjk->abik', front, gens).reshape(-1, 2, 2)
        m = m[np.abs(m[:, 0, 0]) ** 2 + np.abs(m[:, 0, 1]) ** 2 <= lim]
        key = _key(m)
        idx = np.unique(key, axis=0, return_index=True)[1]
        m, key = m[idx], key[idx]
        new = ~np.isin(view(key), view(seen))
        front, seen = m[new], np.concatenate([seen, key[new]])
        out.append(front)
    e = np.concatenate(out)
    d = 2 * np.arctanh(np.minimum(np.abs(act(e, 0)), 1 - 1e-16))
    return e[(d <= radius) & (d > 1e-9)]


def length_spectrum(k, cutoff=7.2):
    e = elements(k, cutoff)
    t = np.abs(np.trace(e, axis1=1, axis2=2)).real
    return np.unique(np.round(2 * np.arccosh(np.maximum(t / 2, 1)), 5))


# ---------------------------------------------------------------- the group PGL(2,7) of order 336
def pgl27():
    """Elements of PGL(2,7) as normalised 4-tuples, with their determinant class (+1 for PSL)."""
    out = {}
    for a in range(7):
        for b in range(7):
            for c in range(7):
                for d in range(7):
                    det = (a * d - b * c) % 7
                    if det:
                        out[_norm((a, b, c, d))] = 1 if det in (1, 2, 4) else -1
    return out


def _norm(m):
    lead = next(x for x in m if x)
    inv = pow(lead, 5, 7)
    return tuple(x * inv % 7 for x in m)


def mul(m, n):
    a, b, c, d = m
    e, f, g, h = n
    return _norm(((a * e + b * g) % 7, (a * f + b * h) % 7, (c * e + d * g) % 7,
                  (c * f + d * h) % 7))


def order(m):
    e, n, p = (1, 0, 0, 1), 1, m
    while p != e:
        p, n = mul(p, m), n + 1
    return n


def group_facts():
    """Order statistics, and whether the outer involutions form a single conjugacy class.

    The 28 outer involutions are the orientation-reversing symmetries of order two.  Mirror
    reflections are among them, so one class means that all of them fix points: the Klein quartic
    has no fixed-point-free antiholomorphic involution.
    """
    grp = pgl27()
    count = {1: {}, -1: {}}
    for m, s in grp.items():
        o = order(m)
        count[s][o] = count[s].get(o, 0) + 1
    outer = [m for m, s in grp.items() if s < 0 and order(m) == 2]
    x = outer[0]
    cls = set()
    for g in grp:
        a, b, c, d = g
        cls.add(mul(mul(g, x), _norm((d, -b % 7, -c % 7, a))))
    return {"order": len(grp), "psl_orders": count[1], "outer_orders": count[-1],
            "outer_involutions": len(outer), "one_class": cls == set(outer)}


if __name__ == "__main__":
    print("PGL(2,7):", group_facts())
    for k in (1, 3, 5, 7):
        spec = length_spectrum(k)[:3] if k > 1 else "-"
        print(f"k={k}: genus {genus(k)}, corner classes {vertex_classes(k)}, "
              f"shortest geodesics {spec}  [{NAMES[k]}]")
