#!/usr/bin/env python3
"""Numerical check of step 5 of the neighbourhood theorem (results/collar_area/README.md).

1. Mean length of bent paths for random collars w = u + v + h (mean, waves <= 6, higher waves) and
   random bends with waves <= 6, against the expansion used in the proof. The remainder must be
   of third order in the size e.
2. The term with the derivative of z, integrated by parts through polar coordinates.
"""
import json
import math
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parents[1]
OUT, VIS = ROOT / "results/collar_area", ROOT / "visualizations/collar_area"
NODE, WT = np.polynomial.legendre.leggauss(64)
T, DT = (NODE + 1) * math.pi / 2, WT * math.pi / 2
M0, HIGH, NY = 6, (7, 9, 12), 64          # third-order terms alias to the mean only beyond 64 waves
Y0 = 2 * math.pi * np.arange(NY) / NY


def random_case(seed):
    """Polynomials in x (value, derivative) for each wave number, and bends sin t (a + b cos t)."""
    rng = np.random.default_rng(seed)
    X = 0.4
    w = {m: (np.polynomial.Polynomial(rng.normal(size=5) / X ** np.arange(5)), rng.uniform(0, 6))
         for m in (0, *range(1, M0 + 1), *HIGH)}
    bend = {m: (*rng.normal(size=2) * 0.3, rng.uniform(0, 6)) for m in range(1, M0 + 1)}
    return w, bend


def compare(w, bend, e, B):
    """(mean length - pi, expansion) for collar e w and bend e zeta."""
    th = Y0[:, None] + T
    x0, p0 = B * np.sin(T), B * np.cos(T)
    z, dz = 0, 0
    for m, (a, b, c) in bend.items():
        g, dg = np.sin(T) * (a + b * np.cos(T)), a * np.cos(T) + b * np.cos(2 * T)
        z = z + g * np.cos(m * th + c)
        dz = dz + dg * np.cos(m * th + c) - m * g * np.sin(m * th + c)
    val = lambda x, ms, d=0: sum((w[m][0].deriv(d) if d else w[m][0])(x)            # noqa: E731
                                 * (np.cos(m * th + w[m][1]) if m else 1) for m in ms)
    x, p = x0 + e * z, p0 + e * dz
    W = e * val(x, w)
    L = np.sqrt(p * p + (1 + x * x) * (1 + W) ** 2) / (1 + x * x)
    D2 = 1 + B * B
    low = range(1, M0 + 1)
    v, vx, u = val(x0, low), val(x0, low, 1), w[0][0](x0)
    first = e * (u @ DT) / math.sqrt(D2)
    # the proof drops all products of the bend with u and h, and of different wave groups
    dens = (z * vx * D2 + dz ** 2 / 2 - z ** 2 / 2 - p0 * v * dz - x0 * v * z
            + p0 ** 2 * (u ** 2 + v ** 2 + val(x0, HIGH) ** 2) / 2)
    second = e * e * (dens @ DT).mean() / D2 ** 1.5
    return (L @ DT).mean() - math.pi, first + second


def by_parts(seed, n=1600, X=0.4, tau=0.05):
    """int dB c(B) int dt z'(B sin t) eta(t), directly and as -int z H' dx.

    Also returns int |z H'| dx, the size against which errors are measured, and |H| at the ends."""
    rng = np.random.default_rng(seed)
    P = np.polynomial.Polynomial(rng.normal(size=6) / X ** np.arange(6))
    a, b = rng.normal(size=2)
    lo, hi = tau, X - tau

    def cut(B):                                            # smooth cut-off, zero outside (lo, hi)
        y = np.clip((B - lo) / (hi - lo), 1e-9, 1 - 1e-9)
        return np.where((B > lo) & (B < hi), np.exp(4 - 1 / (y * (1 - y))), 0)
    Bs, dB = np.linspace(lo, hi, 601, retstep=True)
    eta = np.sin(T) * (a + b * np.cos(T))
    direct = sum(c * (P.deriv()(B * np.sin(T)) * eta) @ DT for B, c in zip(Bs, cut(Bs))) * dB
    # polar coordinates: H(x) = int cut(B) eta / B drho, B^2 = x^2 + rho^2, sin t = x/B, cos t = rho/B
    rho, dr = np.linspace(-X, X, n + 1, retstep=True)
    xs, dx = np.linspace(0, X, n + 1, retstep=True)
    R = np.sqrt(xs[:, None] ** 2 + rho ** 2) + 1e-300
    H = (cut(R) * (xs[:, None] / R) * (a + b * rho / R) / R).sum(1) * dr
    H1 = np.diff(H)                                        # exact increments, midpoint values of z
    zm = P((xs[1:] + xs[:-1]) / 2)
    return (float(direct), float(-(zm * H1).sum()), float(np.abs(zm * H1).sum()),
            float(abs(H[0]) + abs(H[-1])))


def main():
    es = [0.04, 0.02, 0.01, 0.005]
    rows = []
    for seed in range(12):
        w, bend = random_case(seed)
        B = 0.05 + 0.3 * (seed % 4) / 3
        c = [compare(w, bend, e, B) for e in es]
        rows.append(dict(seed=seed, B=B, e=es, length=[a for a, _ in c],
                         remainder=[abs(a - b) for a, b in c]))
    order = [math.log2(q["remainder"][-2] / q["remainder"][-1]) for q in rows]
    parts = [by_parts(s) for s in range(8)]
    err = max(abs(a - b) / c for a, b, c, _ in parts)
    print("orders", np.round(order, 3), "by parts, relative error", err, "ends", max(c for *_, c in parts))
    (OUT / "step5.json").write_text(json.dumps(dict(rows=rows, order=order, by_parts=parts), indent=1))

    import matplotlib
    matplotlib.use("Agg")
    import matplotlib.pyplot as plt
    import matplotlib.ticker
    plt.rcParams.update({"font.size": 11, "axes.spines.top": False, "axes.spines.right": False,
                         "axes.titlelocation": "left", "axes.grid": True, "grid.color": "#ececec",
                         "axes.axisbelow": True, "axes.titlesize": 12})
    fig, ax = plt.subplots(figsize=(8, 4.8))
    for i, q in enumerate(rows):
        ax.loglog(es, q["remainder"], "-", color="#257de0", lw=1.5, alpha=0.6,
                  label="12 random collars and bends" if not i else None)
    r = np.median([q["remainder"][0] for q in rows]) * 6
    ax.loglog(es, r * (np.array(es) / es[0]) ** 3, "--", color="#191919", lw=1.5, label="slope 3")
    ax.loglog(es, r * (np.array(es) / es[0]) ** 2, ":", color="#666666", lw=1.5, label="slope 2")
    ax.set(xlabel="size e of the deformation", ylabel="|length − expansion|",
           title="What the expansion of step 5 leaves out is of third order")
    ax.set_xticks(es, [str(e) for e in es])
    ax.xaxis.set_minor_locator(matplotlib.ticker.NullLocator())
    ax.legend(frameon=False)
    fig.savefig(VIS / "05_step5.png", dpi=200, bbox_inches="tight", facecolor="white")


if __name__ == "__main__":
    main()
