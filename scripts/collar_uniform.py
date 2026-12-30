#!/usr/bin/env python3
"""Uniform second-order collar bound: constants of the proof, and how far the criterion reaches.

In x = tan s a semicircle of tilt b is x = B sin t, B = tan b. For the bump
f = cos s (1 + e psi(x) cos(m theta)), psi(B sin t) = phi(sin t), the second variation is at most
    (1 + B^2)^(-3/2) / 2 * ( B^2 |A|^2 - |P(a G + B (A - Y))|^2 ),   a = (1 + B^2) / B,
with A = cos t phi e^{imt}, G' = phi' e^{imt}, Y' = sin t phi e^{imt}, norms on [0, pi] and P the
projection off constants. All three are combinations of e^{int}, n odd, orthogonal on [0, pi].
"""
import json
import math
from pathlib import Path

import numpy as np
from scipy.linalg import eigh

ROOT = Path(__file__).resolve().parents[1]
OUT, VIS = ROOT / "results/collar_area", ROOT / "visualizations/collar_area"
BOUND = dict(GA=15.3, GY=8.6, mean=4.1, AY=93.0, Z=171.0)       # constants of the proof


def modes(m):
    """Coefficients in e^{int}, n = 0..2m, of A, G, Y for a real basis of phi'."""
    n = np.arange(2 * m + 1)
    ls = np.arange((m - 3) % 2, m - 2, 2)
    b = np.zeros((len(ls), 2 * m + 1), complex)
    for i, l in enumerate(ls):                                  # cos(lt) or sin(lt)
        b[i, m + l] += 0.5 if l % 2 == 0 else -0.5j
        b[i, m - l] += 0.5 if l % 2 == 0 else 0.5j
    k = n - m
    sh = lambda c, j: np.roll(c, j, axis=1)                     # noqa: E731
    dphi = (sh(b, 1) + sh(b, -1)) / 2                           # cos t phi' = d/dt phi
    phi = np.divide(dphi, 1j * k, out=np.zeros_like(dphi), where=k != 0)
    phi[:, m] = -phi.sum(1)                                     # phi(0) = 0
    A = (sh(phi, 1) + sh(phi, -1)) / 2
    S = (sh(phi, 1) - sh(phi, -1)) / 2j
    nz = np.where(n == 0, 1, n)
    return A, b / (1j * nz), S / (1j * nz), n


def grams(m):
    """Symmetric matrices, divided by pi, of the pieces of the criterion."""
    A, G, Y, n = modes(m)
    mean = np.where(n % 2 == 1, 2j / np.where(n == 0, 1, n), 0)  # integral of e^{int} on [0, pi]
    ip = lambda X, W: (X @ W.conj().T).real                     # noqa: E731
    sy = lambda M: (M + M.T) / 2                                # noqa: E731
    iG, iZ = (G @ mean)[:, None], ((A - Y) @ mean)[:, None]
    return dict(G=ip(G, G), GA=sy(ip(G, A)), GY=sy(ip(G, Y)), AY=sy(ip(A, Y)), YY=ip(Y, Y),
                mean=sy(ip(iG, iZ)) / math.pi ** 2, Z=ip(iZ, iZ) / math.pi ** 2,
                GG=ip(iG, iG) / math.pi ** 2)


def criterion(q, B):
    """(|P(a G + B Z)|^2 - B^2 |A|^2) / pi with Z = A - Y; positive means extra area."""
    a = (1 + B * B) / B
    return (a * a * (q["G"] - q["GG"]) + 2 * a * B * (q["GA"] - q["GY"] - q["mean"])
            + B * B * (q["YY"] - 2 * q["AY"] - q["Z"]))


def reach(q):
    """Largest B up to which the criterion is positive definite (scan, then bisection)."""
    low = lambda B: eigh(criterion(q, B), q["G"], eigvals_only=True)[0]     # noqa: E731
    grid = np.geomspace(0.05, 50, 60)
    prev = 0.0
    for B in grid:
        if low(B) <= 0:
            lo, hi = prev, B
            for _ in range(40):
                mid = (lo + hi) / 2
                lo, hi = (mid, hi) if low(mid) > 0 else (lo, mid)
            return lo
        prev = B
    return math.inf


def main():
    rows = []
    for m in list(range(3, 41)) + [50, 64, 80, 100, 128, 160, 200]:
        q = grams(m)
        c = {k: float(np.abs(eigh(q[k], q["G"], eigvals_only=True)).max()) for k in BOUND}
        c["GG"] = float(eigh(q["GG"], q["G"], eigvals_only=True)[-1])
        rows.append(dict(m=m, reach=float(math.atan(reach(q))), constants=c))
    OUT.mkdir(parents=True, exist_ok=True)
    (OUT / "uniform.json").write_text(json.dumps(rows, indent=1))
    for k in list(BOUND) + ["GG"]:
        print(k, "largest found", round(max(r["constants"][k] for r in rows), 4), "proof uses",
              BOUND.get(k, 0.095))
    print("reach", [(r["m"], round(r["reach"], 4)) for r in rows][::4], rows[-1]["reach"])

    import matplotlib
    matplotlib.use("Agg")
    import matplotlib.pyplot as plt
    plt.rcParams.update({"font.size": 11, "axes.spines.top": False, "axes.spines.right": False,
                         "axes.titlelocation": "left", "axes.grid": True, "grid.color": "#ececec",
                         "axes.axisbelow": True, "axes.titlesize": 12})
    fig, ax = plt.subplots(figsize=(8, 4.8))
    for par, c, name in ((0, "#257de0", "m even"), (1, "#00b894", "m odd")):
        x, y = zip(*[(r["m"], r["reach"]) for r in rows if r["m"] % 2 == par])
        ax.semilogx(x, y, "o-", color=c, ms=6, mec="white", lw=2, label=name)
    ax.legend(frameon=False, title="computed, all bumps with m waves together")
    ax.axhline(math.atan(0.12), color="#f47230", lw=2)
    ax.text(3, math.atan(0.12) + 0.03, "proved for every number of waves: 0.119")
    ax.set(xlabel="number of waves m", ylabel="collar depth", ylim=(0, 1.65),
           title="Depth up to which the second-order criterion is positive")
    ax.set_xticks([3, 5, 10, 20, 50, 100, 200], ["3", "5", "10", "20", "50", "100", "200"])
    ax.minorticks_off()
    fig.savefig(VIS / "02_uniform.png", dpi=200, bbox_inches="tight", facecolor="white")


if __name__ == "__main__":
    main()
