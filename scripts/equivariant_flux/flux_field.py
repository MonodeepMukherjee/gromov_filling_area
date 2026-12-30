"""Evaluate a saved calibration at points of the cube, and integrate it over surfaces."""
import json
import os

import numpy as np

from flux_core import bivector, gauge, pairs, w_to_g
from flux_lower import OUT, Complex


class Field:
    def __init__(self, name):
        meta = json.load(open(os.path.join(OUT, name + ".json")))
        self.C = Complex(meta["n"], meta["N"], meta["kind"])
        self.x = np.load(os.path.join(OUT, name + ".npz"))["x"]
        self.value = meta["value"]
        self.cache = {}

    def __call__(self, w):
        """Coefficients b_ij (i < j) of omega in the coordinates g, at points w of the cube."""
        C, n, N, t = self.C, self.C.n, self.C.N, self.C.x
        w = np.clip(w, -1, 1)
        c = np.clip(np.searchsorted(t, w, side="right") - 1, 0, N - 1)
        f = (w - t[c]) / (t[c + 1] - t[c])
        odd = c % 2
        f = np.where(odd == 1, 1 - f, f)
        o = np.argsort(-f, axis=1, kind="stable")
        S = np.repeat((c + odd)[:, None], n + 1, 1)
        r = np.arange(len(w))
        for k in range(n):
            S[r, k + 1:, o[:, k]] += (1 - 2 * odd)[r, o[:, k]][:, None]
        S, inv = np.unique(S.reshape(len(w), -1), axis=0, return_inverse=True)
        return self.simplex(S.reshape(-1, n + 1, n))[inv.ravel()]

    def simplex(self, S):
        C, n = self.C, self.C.n

        def alpha(a, b):
            k, s = C.edge(S[:, a], S[:, b])
            return s * self.x[np.searchsorted(C.keys, k)]
        A = np.diff(w_to_g(C.x[S])[:, [0] + list(range(1, n + 1))], axis=1).cumsum(1)
        I, J = pairs(n)
        P = [(a, b) for a in range(1, n + 1) for b in range(a + 1, n + 1)]
        W = np.stack([A[:, a - 1][:, I] * A[:, b - 1][:, J] - A[:, a - 1][:, J] * A[:, b - 1][:, I]
                      for a, b in P], 1)
        z = np.stack([alpha(0, a) + alpha(a, b) - alpha(0, b) for a, b in P], 1)
        return np.linalg.solve(W, 2 * z[..., None])[..., 0]


def pairing(field, w, T, sub=8):
    """Per triangle: integral of the form (sub^2 sample points) and least Riemannian area."""
    n = w.shape[1]
    g = w_to_g(w)
    a, b, c = T.T
    A = bivector(np.stack([g[b] - g[a], g[c] - g[a]], -1)) / 2
    tot = np.zeros(len(T))
    for i in range(sub):
        for j in range(sub - i):
            for d in ((1 / 3,) if i + j == sub - 1 else (1 / 3, 2 / 3)):
                u, v = (i + d) / sub, (j + d) / sub
                tot += (field(w[a] + u * (w[b] - w[a]) + v * (w[c] - w[a])) * A).sum(1)
    return tot / sub**2, gauge(A, n)
