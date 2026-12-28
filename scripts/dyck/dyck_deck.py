"""Deck group of Dyck's surface in the Poincare disc: the kernel Gamma of Delta(2,3,8) -> G.

Delta = <x, y, z | x^2, y^3, z^8, xyz> acts on the disc by SU(1,1) matrices.  z fixes the origin
(the order-8 point), x and y fix the corners V_x and V_y of the reflection triangle with angles
pi/8 (at 0), pi/2 (at V_x), pi/3 (at V_y).  A word is kept in Gamma when its image in G is trivial.

    python3 dyck_deck.py R        enumerates Gamma within hyperbolic radius R of the origin
"""
import math
import sys

import numpy as np

import dyck_group as dg

PI = math.pi


def act(g, z):
    return (g[0, 0] * z + g[0, 1]) / (g[1, 0] * z + g[1, 1])


def rot_about(p, phi):
    """Rotation by phi about the point p of the disc (SU(1,1) form)."""
    t = np.array([[1, p], [np.conj(p), 1]], complex) / math.sqrt(1 - abs(p) ** 2)
    r = np.diag([np.exp(.5j * phi), np.exp(-.5j * phi)])
    return t @ r @ np.linalg.inv(t)


def triangle_generators():
    """x, y, z with xyz = identity (up to sign), from the reflection triangle."""
    cc = math.acosh(math.cos(PI / 3) / math.sin(PI / 8))                       # |0 V_x|
    cb = math.acosh((math.cos(PI / 2) + math.cos(PI / 8) * math.cos(PI / 3))
                    / (math.sin(PI / 8) * math.sin(PI / 3)))                  # |0 V_y|
    vx = math.tanh(cc / 2) + 0j
    vy = math.tanh(cb / 2) * np.exp(1j * PI / 8)
    for sy in (1, -1):
        x, y, z = rot_about(vx, PI), rot_about(vy, sy * 2 * PI / 3), rot_about(0j, PI / 4)
        for prod in (x @ y @ z, z @ y @ x):
            if np.allclose(np.abs(prod), np.eye(2)) and np.allclose(
                    prod * np.conj(prod[0, 0]) / abs(prod[0, 0]), np.eye(2), atol=1e-9):
                return x, y, z
    raise RuntimeError("triangle generators do not satisfy xyz = 1")


def sign_free(m):
    """Fix the sign of an SU(1,1) matrix (M and -M are the same Mobius map)."""
    s = 1 if (m[0, 0].real > 1e-12 or (abs(m[0, 0].real) <= 1e-12 and m[0, 0].imag > 0)) else -1
    return s * m


def mkey(m):
    return tuple(np.round(np.concatenate([sign_free(m).real.ravel(),
                                          sign_free(m).imag.ravel()]), 7))


def enumerate_gamma(R, slack=2.0):
    x, y, z = triangle_generators()
    gx, gy, gz = dg.find_generators(dg.fermat_group())
    gens = [(x, gx), (y, gy), (z, gz)]
    ginv = [(np.linalg.inv(a), np.linalg.inv(b)) for a, b in gens]
    gens = gens + [(a, dg.norm(b)) for a, b in ginv]
    lim = math.tanh((R + slack) / 2)
    seen = {mkey(np.eye(2, dtype=complex)): (np.eye(2, dtype=complex), np.eye(3, dtype=complex))}
    front = [(np.eye(2, dtype=complex), np.eye(3, dtype=complex))]
    while front:
        nxt = []
        for m, im in front:
            for a, b in gens:
                n = m @ a
                if abs(act(n, 0)) >= lim:
                    continue
                k = mkey(n)
                if k not in seen:
                    seen[k] = (n, dg.norm(im @ b))
                    nxt.append((n, dg.norm(im @ b)))
        front = nxt
    e = dg.key(np.eye(3))
    gam = [sign_free(m) for m, im in seen.values() if dg.key(im) == e]
    gam = [g for g in gam if abs(act(g, 0)) > 1e-12]
    dist = np.array([2 * math.atanh(abs(act(g, 0))) for g in gam])
    o = np.argsort(dist)
    return np.array(gam)[o], dist[o], len(seen)


if __name__ == "__main__":
    R = float(sys.argv[1]) if len(sys.argv) > 1 else 5.0
    x, y, z = triangle_generators()
    print("xyz = identity: ", np.allclose(np.abs(x @ y @ z), np.eye(2)))
    gam, dist, nd = enumerate_gamma(R)
    print("Delta elements enumerated:", nd, " Gamma elements within R:", len(gam))
    tt = np.abs(np.trace(gam, axis1=1, axis2=2))
    print("min |trace| of nontrivial Gamma elements (>2 means no torsion):", tt.min())
    print("shortest translation lengths:", np.round(sorted(
        set(np.round(2 * np.arccosh(np.maximum(tt / 2, 1)), 4)))[:5], 4))
