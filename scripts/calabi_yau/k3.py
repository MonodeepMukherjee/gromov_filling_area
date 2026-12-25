"""Numerical Ricci-flat (Calabi-Yau) metrics on the Fermat quartic K3 surface.

    X = { z0^4 + z1^4 + z2^4 + z3^4 = 0 } in CP^3.

Donaldson's algorithm: the Kaehler potential K_k = (1/k) log(s^* G s), with s the degree-k
monomials that form a basis of H^0(X, O(k)), is iterated by the T-operator

    G_new^{-1} = (N / Vol) * integral over X of  s s^* / (s^* G s)  dvol_Omega,

whose fixed point (the balanced metric) converges to the Ricci-flat metric as k grows.
Points come from random lines meeting X (Shiffman-Zelditch sampling, distributed like the
Fubini-Study volume) and are reweighted to the Calabi-Yau volume |Omega|^2.

Accuracy is Donaldson's sigma = average of |1 - eta / <eta>|, where eta = det g / |Omega|^2.
For a Ricci-flat metric eta is constant (the complex Monge-Ampere equation), so sigma = 0.

Everything is processed in blocks of points so memory stays small (CLAUDE.md, RAM rule 3).
"""
from __future__ import annotations

import itertools
import math

import numpy as np

DEG = 4


def monomials(k: int) -> np.ndarray:
    """Exponents of degree-k monomials in 4 variables, minus those divisible by z0^4.

    On X, z0^4 = -(z1^4 + z2^4 + z3^4), so the remaining monomials are a basis of
    H^0(X, O(k)); their number is C(k+3,3) - C(k-1,3).
    """
    out = [e for e in itertools.product(range(k + 1), repeat=4) if sum(e) == k and e[0] < 4]
    return np.array(sorted(out, reverse=True), dtype=np.int64)


def sample_points(n: int, rng: np.random.Generator) -> np.ndarray:
    """n points (a multiple of 4) of X from random complex lines, as unit vectors in C^4."""
    m = -(-n // 4)
    p = rng.normal(size=(m, 4)) + 1j * rng.normal(size=(m, 4))
    q = rng.normal(size=(m, 4)) + 1j * rng.normal(size=(m, 4))
    pts = []
    for a, b in zip(p, q):
        # (a + t b)^4 summed over coordinates: coefficients of t^4 ... t^0
        c = [np.sum(math.comb(4, j) * a ** (4 - j) * b ** j) for j in range(4, -1, -1)]
        for t in np.roots(c):
            z = a + t * b
            pts.append(z / np.linalg.norm(z))
    return np.array(pts)[:n]


def eval_sections(Z: np.ndarray, E: np.ndarray):
    """Monomials s (P x N) and their derivatives D (P x N x 4) at homogeneous points Z."""
    P = Z.shape[0]
    pw = np.ones((P, 4, E.max() + 1), complex)
    for j in range(1, E.max() + 1):
        pw[:, :, j] = pw[:, :, j - 1] * Z
    s = np.ones((P, len(E)), complex)
    for i in range(4):
        s *= pw[:, i, E[:, i]]
    D = np.empty((P, len(E), 4), complex)
    for i in range(4):
        e = E[:, i]
        d = e * pw[:, i, np.maximum(e - 1, 0)]
        rest = np.ones((P, len(E)), complex)
        for j in range(4):
            if j != i:
                rest *= pw[:, j, E[:, j]]
        D[:, :, i] = d * rest
    return s, D


def ambient_hessian(s, D, G, k):
    """g_{m nbar} = d_m dbar_n (1/k) log(s^* G s) as a P x 4 x 4 Hermitian array."""
    # pairwise products only: a three-operand einsum would cost O(P N^2) without BLAS
    Gs = s @ G.T                       # (G s)_alpha with s as column: G[a,b] s_b
    S = np.real(np.einsum("pa,pa->p", s.conj(), Gs))
    GD = np.matmul(G, D)                               # (G D)_{a m} at each point
    A = np.matmul(D.conj().transpose(0, 2, 1), GD)     # D_n^* G D_m
    b = np.matmul(s.conj()[:, None, :], GD)[:, 0]      # s^* G D_m
    g = A / S[:, None, None] - np.einsum("pn,pm->pnm", b.conj(), b) / S[:, None, None] ** 2
    return g / k, S


def local_frame(Z):
    """Affine chart (largest |z_i| set to 1) and the two local coordinates of X.

    Returns the rescaled points, the tangent frame J (P x 4 x 2) of X in that chart, and
    |dQ/dz_e|^2 for the eliminated coordinate e, so that |Omega|^2 = 1 / |dQ/dz_e|^2.
    """
    P = len(Z)
    i0 = np.argmax(np.abs(Z), 1)
    Zc = Z / Z[np.arange(P), i0][:, None]
    dQ = DEG * Zc ** 3
    dQm = np.abs(dQ).copy()
    dQm[np.arange(P), i0] = -1
    e = np.argmax(dQm, 1)
    J = np.zeros((P, 4, 2), complex)
    for p in range(P):
        loc = [j for j in range(4) if j not in (i0[p], e[p])]
        for c, j in enumerate(loc):
            J[p, j, c] = 1
            J[p, e[p], c] = -dQ[p, j] / dQ[p, e[p]]
    return Zc, J, np.abs(dQ[np.arange(P), e]) ** 2


class K3Data:
    """Points of X with chart data, prepared once and reused for every k."""

    def __init__(self, n: int, seed: int = 0):
        rng = np.random.default_rng(seed)
        self.Z = sample_points(n, rng)
        self.Zc, self.J, self.dQ2 = local_frame(self.Z)
        # Fubini-Study volume density of X in the chart, to reweight to |Omega|^2.
        detfs = self.det_metric(np.eye(1), monomials(1)[:, :], k=1, fs=True)
        self.w = 1.0 / (self.dQ2 * detfs)   # |Omega|^2 / dvol_FS (up to a constant)
        self.w /= self.w.mean()

    def det_metric(self, G, E, k, fs=False, block=4000):
        out = np.empty(len(self.Zc))
        for a in range(0, len(self.Zc), block):
            Zb = self.Zc[a:a + block]
            if fs:
                s, D = Zb, np.broadcast_to(np.eye(4), (len(Zb), 4, 4)).astype(complex)
                Gm = np.eye(4)
            else:
                s, D = eval_sections(Zb, E)
                Gm = G
            g, _ = ambient_hessian(s, D, Gm, k)
            Jb = self.J[a:a + block]
            gl = np.einsum("pna,pnm,pmb->pab", Jb.conj(), g, Jb)
            out[a:a + block] = np.real(np.linalg.det(gl))
        return out

    def eta(self, G, E, k):
        return self.det_metric(G, E, k) * self.dQ2

    def sigma(self, G, E, k):
        et = self.eta(G, E, k)
        m = np.sum(self.w * et) / np.sum(self.w)
        return float(np.sum(self.w * np.abs(1 - et / m)) / np.sum(self.w)), et / m

    def t_operator(self, G, E, block=4000):
        N = len(E)
        M = np.zeros((N, N), complex)
        for a in range(0, len(self.Zc), block):
            s, _ = eval_sections(self.Zc[a:a + block], E)
            S = np.real(np.sum(s.conj() * (s @ G.T), 1))
            wb = self.w[a:a + block] / S
            M += (wb[:, None] * s).T @ s.conj()
        M *= N / self.w.sum()
        Gn = np.linalg.inv(M)
        Gn = 0.5 * (Gn + Gn.conj().T)
        return Gn / np.trace(Gn).real * N


def balanced(data: K3Data, k: int, iters: int = 12, log=print):
    E = monomials(k)
    G = np.eye(len(E), dtype=complex)
    hist = [data.sigma(G, E, k)[0]]
    for it in range(iters):
        G = data.t_operator(G, E)
        hist.append(data.sigma(G, E, k)[0])
        log(f"  k={k} iter {it + 1}: sigma = {hist[-1]:.5f}")
    return E, G, hist
