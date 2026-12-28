"""Dyck's surface as H^2 / Gamma, Gamma = kernel of a surjection Delta(2,3,8) -> G (order 96).

G is the projective automorphism group of the Fermat quartic X^4 + Y^4 + Z^4 = 0:
diagonal matrices diag(i^a, i^b, 1) (16 elements) extended by the permutations of the coordinates
(6), total 96.  A surjection sending the rotations x (order 2), y (order 3), z (order 8) with
xyz = 1 to elements of G of the same orders has torsion-free kernel, because every elliptic element
of Delta is conjugate to a power of x, y or z.  Then Gamma has index 96, area 8 pi, genus 3, and
the Fermat quartic is the unique genus 3 curve with 96 automorphisms, so this kernel is Dyck's.

Geometry: the reflection triangle with angles pi/8 at 0, pi/2 at V_x, pi/3 at V_y.  Rotations of
the Fuchsian group are the double-angle rotations about the three corners; z fixes the origin.

    python3 dyck_group.py     checks the orders, the relation and the generation
"""
import itertools
import math

import numpy as np

PI = math.pi
I = 1j


def norm(m):
    """Projective normal form: divide by the first entry of modulus 1 (group entries are roots of 1)."""
    f = m.flatten()
    k = next(i for i, v in enumerate(f) if abs(v) > .5)
    return m / f[k]


def key(m):
    return tuple(np.round(norm(m).flatten(), 6))


def perm(p):
    out = np.zeros((3, 3), complex)
    for i, j in enumerate(p):
        out[j, i] = 1
    return out


def generators():
    return [np.diag([I, 1, 1]), np.diag([1, I, 1]), perm((1, 0, 2)), perm((0, 2, 1))]


def fermat_group():
    gens = generators()
    els = {key(np.eye(3)): np.eye(3, dtype=complex)}
    front = [np.eye(3, dtype=complex)]
    while front:
        nxt = []
        for m in front:
            for g in gens:
                n = norm(g @ m)
                k = key(n)
                if k not in els:
                    els[k] = n
                    nxt.append(n)
        front = nxt
    return els


def order(m, key_fn=key):
    e, p, n = key(np.eye(3)), norm(m), 1
    while key(p) != e:
        p, n = norm(p @ m), n + 1
    return n


def find_generators(els):
    """X of order 2, Y of order 3, Z = (XY)^{-1} of order 8, generating all of G."""
    I3 = np.eye(3, dtype=complex)
    ks = list(els)
    for xk in ks:
        X = els[xk]
        if order(X) != 2:
            continue
        for yk in ks:
            Y = els[yk]
            if order(Y) != 3:
                continue
            Z = norm(np.linalg.inv(X @ Y))
            if order(Z) != 8:
                continue
            gen = {key(I3)}
            front = [I3]
            while front:
                nxt = []
                for m in front:
                    for g in (X, Y):
                        n = norm(g @ m)
                        if key(n) not in gen:
                            gen.add(key(n))
                            nxt.append(n)
                front = nxt
            if len(gen) == len(els):
                return X, Y, Z
    raise RuntimeError("no generating triple")


if __name__ == "__main__":
    els = fermat_group()
    print("|G| =", len(els))
    X, Y, Z = find_generators(els)
    print("orders", order(X), order(Y), order(Z), " XYZ = 1 ->", key(X @ Y @ Z) == key(np.eye(3)))
