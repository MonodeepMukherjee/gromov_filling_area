#!/usr/bin/env python3
"""Second-order test of the collar bound A(r) >= 2 pi sin r at the round hemisphere.

Collar metric ds^2 + f^2 dtheta^2 with f = cos s + e g + e^2 h. For fixed parity the functions
g = cos s tan^k s cos(m theta), k < m, k = m mod 2, change no tilted semicircle at first order.
At second order the mean length of the shortest path near the semicircle of tilt b changes by
q(b) e^2 (fixed path, plus the gain from bending). To avoid shortcuts the mean of h must repay
-q, and the least cost in collar area is
    2 pi e^2 int_0^r mean(h) ds = 2 pi e^2 int M(c) / (2 c^2) (-q) dc,   c = cos b,
with the positive Abel weight M. A negative cost would break the sharp bound.
"""
import json
import math
from pathlib import Path

import numpy as np
from scipy.linalg import eigh, solve_banded

OUT = Path(__file__).resolve().parents[1] / "results" / "collar_area"


def forms(b, m, n=1200):
    """(first-order lengths, averaging loss, bending gain) with q = loss - gain.

    The quadratic forms use the basis k = 2 or 3, ..., m - 2."""
    ks = np.arange(2 + m % 2, m, 2)
    d = math.pi / n
    x = -math.pi / 2 + d * np.arange(n + 1)
    s = np.arctan(math.tan(b) * np.cos(x))
    mid, p, xm = (s[1:] + s[:-1]) / 2, np.diff(s) / d, x[:-1] + d / 2
    F, Fs, Fss = np.cos(mid), -np.sin(mid), -np.cos(mid)
    l = np.sqrt(p * p + F * F)
    t = np.tan(mid)
    g = F * t ** ks[:, None]                                   # (k, element)
    gs = Fs * t ** ks[:, None] + ks[:, None] * t ** (ks[:, None] - 1) / F
    # relative size of the first-order lengths; zero for this family
    first = (F / l * g * np.cos(m * xm)).sum(1) / (F / l * g).sum(1)
    # Lagrangian L(s, p) = sqrt(p^2 + f^2): second derivatives, and mixed ones with e
    Lpp, Lsp = F * F / l ** 3, -p * F * Fs / l ** 3
    Lss = (Fs * Fs + F * Fss) / l - (F * Fs) ** 2 / l ** 3
    Lep = -p * F * g / l ** 3
    Les = (g * Fs + F * gs) / l - F * g * F * Fs / l ** 3
    diag = np.zeros(n + 1)
    diag[:-1] += d * (Lss / 4 - Lsp / d + Lpp / d ** 2)
    diag[1:] += d * (Lss / 4 + Lsp / d + Lpp / d ** 2)
    off = d * (Lss / 4 - Lpp / d ** 2)
    H = np.zeros((3, n - 1))
    H[1], H[0, 1:], H[2, :-1] = diag[1:-1], off[1:-1], off[1:-1]
    fixed = np.einsum("ie,je,e->ij", g, g, p * p / l ** 3) * d / 2 / 2       # mean of cos^2 = 1/2
    null = (np.cos(x) / (1 + (math.tan(b) * np.cos(x)) ** 2))[1:-1]         # changing the tilt
    null = null / np.linalg.norm(null)
    gain = 0
    for trig in (np.cos(m * xm), np.sin(m * xm)):
        B = np.zeros((len(ks), n + 1))
        B[:, :-1] += d * (Les / 2 - Lep / d) * trig
        B[:, 1:] += d * (Les / 2 + Lep / d) * trig
        B = B[:, 1:-1]
        B = B - np.outer(B @ null, null)
        X = solve_banded((1, 1), H, B.T)
        X = X - np.outer(null, null @ X)
        gain = gain + B @ X / 2 / 2
    return first, fixed, (gain + gain.T) / 2


def cost_matrix(r, m, nq=24, n=1200):
    """Matrix of the least second-order change of mean collar area, and of the norm of g."""
    F = math.cos(r)
    y, w = np.polynomial.legendre.leggauss(nq)
    u = (y + 1) * math.pi / 4                                   # c^2 = F^2 + (1 - F^2) sin^2 u
    S = 1 - F * F
    tot, worst = 0, 0
    for ui, wi in zip(u, w * math.pi / 4):
        c = math.sqrt(F * F + S * math.sin(ui) ** 2)
        U = math.sqrt(S) * math.sin(ui)
        dc = S * math.sin(ui) * math.cos(ui) / c
        first, loss, gain = forms(math.acos(c), m, n)
        worst = max(worst, np.abs(first).max())
        tot = tot - wi * dc * (2 / math.pi) * (c * U + c ** 3 / U) / (2 * c * c) * (loss - gain)
    ks = np.arange(2 + m % 2, m, 2)
    s, ws = np.polynomial.legendre.leggauss(60)
    s, ws = (s + 1) * r / 2, ws * r / 2
    g = np.cos(s) * np.tan(s) ** ks[:, None]
    return tot, np.einsum("is,js,s->ij", g, g, ws) / 2, worst


def main():
    OUT.mkdir(parents=True, exist_ok=True)
    rows = []
    for m in range(4, 21):
        for r in (0.1, 0.25, 0.5, 0.75, 1.0, 1.25, 1.45):
            K, G, first = cost_matrix(r, m)
            D = 1 / np.sqrt(np.diag(G))
            ks = np.arange(2 + m % 2, m, 2)
            # at most 4 lowest powers together: the full Gram matrix is numerically singular
            z = min(4, len(ks))
            e = eigh((K * D * D[:, None])[:z, :z], (G * D * D[:, None])[:z, :z], eigvals_only=True)
            rows.append(dict(m=m, r=r, single=[float(v) for v in np.diag(K) / np.diag(G)],
                             lowest=float(e[0]), first_order=float(first)))
    K1, G1, _ = cost_matrix(0.5, 8, 24, 1200)
    K2, _, _ = cost_matrix(0.5, 8, 48, 3000)
    res = dict(rows=rows, refinement=float(np.abs(np.diag(K2) / np.diag(K1) - 1).max()))
    (OUT / "second_order.json").write_text(json.dumps(res, indent=1))
    print("lowest single", min(min(q["single"]) for q in rows), "lowest joint",
          min(q["lowest"] for q in rows), "first", max(q["first_order"] for q in rows),
          "refinement", res["refinement"])
    for q in rows:
        if q["m"] in (4, 5, 8, 13, 20):
            print(q["m"], q["r"], round(q["lowest"], 4), [round(v, 3) for v in q["single"][:5]])


if __name__ == "__main__":
    main()
