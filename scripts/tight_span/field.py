"""Evaluate the saved calibration of E(X_6) at points, using the 12 symmetries."""
import os
from itertools import permutations

import numpy as np
from common import S, phi

RES = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "results", "tight_span")


class Calibration:
    def __init__(self):
        d = np.load(os.path.join(RES, "calibration.npz"))
        self.x, N = d["x"], len(d["x"]) - 1
        self.cell = {}
        for t, b in zip(d["reps"].astype(int), d["B"].astype(float)):
            for p in permutations(range(3)):
                for g in (t[:, p], N - t[:, p]):
                    self.cell[tuple(np.sort(g.sum(1) * 10**6 + g @ [10**4, 100, 1]))] = b[list(p)]

    def __call__(self, z):
        x, N = self.x, len(self.x) - 1
        c = np.clip(np.searchsorted(x, z, side="right") - 1, 0, N - 1)
        f = (z - x[c]) / (x[c + 1] - x[c])
        o = np.argsort(-f, axis=1, kind="stable")
        t = np.repeat(c[:, None], 4, 1)
        for k in range(3):
            t[np.arange(len(z)), k + 1:, o[:, k]] += 1
        key = np.sort(t.sum(2) * 10**6 + t @ [10**4, 100, 1], axis=1)
        return np.array([self.cell[tuple(k)] for k in key])


def hemisphere(nr=60, nt=240):
    """Triangulated image of the round hemisphere in E(X_6), in z coordinates."""
    r = np.pi / 2 * np.sin(np.pi / 2 * np.arange(nr + 1) / nr)
    t = 2 * np.pi * np.arange(nt) / nt
    R, T = np.meshgrid(r, t, indexing="ij")
    f = [np.arccos(np.clip(np.sin(R) * np.cos(T - i * S), -1, 1)) / S for i in range(3)]
    z = np.stack([f[0] - f[1], f[2] - f[1], f[0] + f[2] - 3], -1).reshape(-1, 3)
    I, J = np.meshgrid(np.arange(nr), np.arange(nt), indexing="ij")
    a, b = I * nt + J, I * nt + (J + 1) % nt
    q = np.stack([a, a + nt, b + nt, b], -1).reshape(-1, 4)
    return z, np.vstack([q[:, [0, 1, 2]], q[:, [0, 2, 3]]])


def pairing(cal, P, T, sub=6):
    """Per triangle: integral of the calibration (sub^2 sample points) and area."""
    a, b, c = P[T[:, 0]], P[T[:, 1]], P[T[:, 2]]
    n = 0.5 * np.cross(b - a, c - a)
    tot = np.zeros(len(T))
    for i in range(sub):
        for j in range(sub - i):
            for d in ((1 / 3,) if i + j == sub - 1 else (1 / 3, 2 / 3)):
                u, v = (i + d) / sub, (j + d) / sub
                z = a + u * (b - a) + v * (c - a)
                tot += np.einsum("ij,ij->i", cal(np.clip(z, -1, 1)), n)
    tot /= sub * sub
    return tot * np.sign(tot.sum()), phi(n)
