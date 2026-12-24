"""The 24 heptagons of the Klein quartic, as a function on the hyperbolic disc.

The reflection group of the (2,3,7) triangle maps onto PGL(2,7).  Folding a point into the basic
triangle and multiplying the reflections used gives its heptagon (a coset of the dihedral group of
order 14) and its colour: the 24 heptagons form 8 triples, the fixed heptagons of the 8 cyclic
subgroups of order 7.

    python3 tiling.py       checks relations, counts and invariance under the side pairings k = 5
"""
import math

import numba as nb
import numpy as np

from surface import PI, _norm, act, mul, order, pairings, pgl27

R_IN = math.acosh(math.cos(PI / 3) / math.sin(PI / 7))
R_OUT = math.acosh(1 / (math.tan(PI / 7) * math.tan(PI / 3)))


@nb.njit(cache=True)
def _fold(w, mirror, table, one, group, dist):
    """Fold every point into the basic triangle; the group element and mirror distances."""
    for i in range(len(w)):
        z = w[i]
        n = 1 - abs(z) ** 2
        x0, x1, x2, g, j, clean = (2 - n) / n, 2 * z.real / n, 2 * z.imag / n, one, 0, 0
        while clean < 3:
            m = mirror[j]
            s = x0 * m[0] + x1 * m[1] + x2 * m[2]
            if s < -1e-12:
                x0, x1, x2 = x0 + 2 * s * m[0], x1 - 2 * s * m[1], x2 - 2 * s * m[2]
                g, clean = table[g, j], 0
            else:
                clean += 1
            j = (j + 1) % 3
        group[i] = g
        for j in range(3):
            m = mirror[j]
            dist[i, j] = math.asinh(abs(x0 * m[0] + x1 * m[1] + x2 * m[2]))


def generators():
    """Three outer involutions with orders (r1 r2, r1 r3, r2 r3, r1 r2 r3) = (7, 2, 3, 8)."""
    out = [m for m, s in pgl27().items() if s < 0 and order(m) == 2]
    for r1 in out:
        for r2 in out:
            if order(mul(r1, r2)) != 7:
                continue
            for r3 in out:
                if (order(mul(r1, r3)), order(mul(r2, r3))) == (2, 3) \
                        and order(mul(mul(r1, r2), r3)) == 8:
                    return r1, r2, r3
    raise AssertionError


class Tiling:
    def __init__(self):
        gens = generators()
        elems = list(pgl27())
        idx = {m: i for i, m in enumerate(elems)}
        self.table = np.array([[idx[mul(m, r)] for r in gens] for m in elems])
        self.one = idx[_norm((1, 0, 0, 1))]

        def cosets(sub):
            lab = np.full(336, -1)
            for i, m in enumerate(elems):
                if lab[i] < 0:
                    lab[[idx[mul(m, h)] for h in sub]] = lab.max() + 1
            return lab
        r1, r2, _ = gens
        z7 = [(1, 0, 0, 1)]
        while len(z7) < 7:
            z7.append(mul(z7[-1], mul(r1, r2)))
        dih = z7 + [mul(z, r1) for z in z7]
        norm = [m for m in elems if mul(mul(m, z7[1]), self._inv(m)) in z7]
        self.sizes = (len(set(dih)), len(norm))
        self.heptagon, self.colour = cosets(dih), cosets(norm)
        self.parity = np.array([s < 0 for s in pgl27().values()])
        # hyperboloid normals of the three mirrors, positive on the basic triangle
        a, b, d = PI / 14, 3 * PI / 14, R_IN
        self.mirror = np.array([[0, -math.sin(a), math.cos(a)], [0, math.sin(b), -math.cos(b)],
                                [math.sinh(d), -math.cosh(d) * math.cos(a),
                                 -math.cosh(d) * math.sin(a)]])

    @staticmethod
    def _inv(m):
        a, b, c, d = m
        return _norm((d, -b % 7, -c % 7, a))

    def fold(self, w):
        """Heptagon, colour, distances to the three mirrors, and group element of points w."""
        w = np.asarray(w, complex)
        g, d = np.empty(w.size, np.int64), np.empty((w.size, 3))
        _fold(w.ravel(), self.mirror, self.table, self.one, g, d)
        g = g.reshape(w.shape)
        return self.heptagon[g], self.colour[g], d.reshape(w.shape + (3,)), g


if __name__ == "__main__":
    t = Tiling()
    print("stabiliser and normaliser orders", t.sizes, " heptagons", len(set(t.heptagon)),
          " colours", np.bincount([t.colour[np.flatnonzero(t.heptagon == h)[0]]
                                   for h in range(24)]))
    rng = np.random.default_rng(0)
    w = np.sqrt(rng.random(4000)) * .85 * np.exp(2j * PI * rng.random(4000))
    base = t.fold(w)
    for k in (5, 9):
        same = [np.mean(t.fold(act(g, w))[0] == base[0]) for g in pairings(k).values()]
        print("k", k, "fraction of points whose heptagon is preserved by the side pairings",
              round(min(same), 4), round(max(same), 4))
