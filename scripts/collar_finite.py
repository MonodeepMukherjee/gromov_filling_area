#!/usr/bin/env python3
"""Finite-size test of the second-order prediction for collars near the hemisphere.

f = cos s (1 + e w), w = (tan s / tan r)^k cos(m theta), r = 0.5. For each of 48 starting points
the path between opposite rim points near the semicircle of tilt b is shortened by Newton's method
(the tilt stays fixed). Mean length minus pi, divided by e^2, is compared with the prediction."""
import json
import math
from pathlib import Path

import numpy as np
from scipy.linalg import solve_banded

import collar_second_order as cs

ROOT = Path(__file__).resolve().parents[1]
OUT, VIS = ROOT / "results/collar_area", ROOT / "visualizations/collar_area"
SCALE = math.tan(0.5)


def element(x, p, th, e, k, m):
    """Length element in x = tan s with its first and second derivatives in (x, p)."""
    y = x / SCALE
    c = e * np.cos(m * th)
    F, F1 = 1 + c * y ** k, c * k * y ** (k - 1) / SCALE if k else 0 * x
    F2 = c * k * (k - 1) * y ** max(k - 2, 0) / SCALE ** 2 if k > 1 else 0 * x
    a = 1 + x * x
    # L = sqrt(p^2 / a^2 + F^2 / a)
    g, gx = p * p / a ** 2 + F * F / a, -4 * x * p * p / a ** 3 + 2 * F * F1 / a - 2 * x * F * F / a ** 2
    gxx = (p * p * (24 * x * x / a ** 4 - 4 / a ** 3) + 2 * (F1 * F1 + F * F2) / a
           - 8 * x * F * F1 / a ** 2 + F * F * (8 * x * x / a ** 3 - 2 / a ** 2))
    gp, gpp, gxp = 2 * p / a ** 2, 2 / a ** 2, -8 * x * p / a ** 3
    L = np.sqrt(g)
    return (L, gx / (2 * L), gp / (2 * L), gxx / (2 * L) - gx * gx / (4 * L ** 3),
            gxp / (2 * L) - gx * gp / (4 * L ** 3), gpp / (2 * L) - gp * gp / (4 * L ** 3))


def shortest(b, e, k, m, th0, n=1500, straight=False):
    """Length of the shortened path of tilt b from th0 to th0 + pi."""
    d = math.pi / n
    t = d * np.arange(n + 1)
    null = np.sin(t)[1:-1] / np.linalg.norm(np.sin(t)[1:-1])
    x = math.tan(b) * np.sin(t)
    for _ in range(12):
        L, Lx, Lp, Lxx, Lxp, Lpp = element((x[1:] + x[:-1]) / 2, np.diff(x) / d,
                                           th0 + t[:-1] + d / 2, e, k, m)
        if straight:
            break
        g = (d * Lx / 2 - Lp)[1:] + (d * Lx / 2 + Lp)[:-1]
        g = g - null * (null @ g)
        if np.abs(g).max() < 1e-13:
            break
        dg = d * (Lxx / 4 - Lxp / d + Lpp / d ** 2)[1:] + d * (Lxx / 4 + Lxp / d + Lpp / d ** 2)[:-1]
        H = np.zeros((3, n - 1))
        H[1] = dg
        H[0, 1:] = H[2, :-1] = (d * (Lxx / 4 - Lpp / d ** 2))[1:-1]
        s = solve_banded((1, 1), H, np.stack([g, null], 1))
        x[1:-1] -= s[:, 0] - s[:, 1] * (null @ s[:, 0]) / (null @ s[:, 1])
    assert x.min() > -1e-12
    return L.sum() * d


def mean_change(b, e, k, m, straight=False):
    th = 2 * math.pi * np.arange(48) / 48
    base = shortest(b, 0.0, k, m, 0.0)
    v = [shortest(b, e, k, m, a, straight=straight) - base for a in th]
    return float(np.mean(v)) / e ** 2


def predicted(b, k, m):
    i = (k - 2 - m % 2) // 2
    _, loss, gain = cs.forms(b, m, 4000)
    return float(loss[i, i] - gain[i, i]) / SCALE ** (2 * k)


def gauge_defect(b, e, m):
    """A bump constant in depth is a change of the angle: the shortest path stays pi long."""
    from scipy.optimize import minimize_scalar
    base = shortest(b, 0.0, 0, m, 0.0)
    bent, plain = [], []
    for a in 2 * math.pi * np.arange(12) / 12:
        # tilt is free here, since tilting is part of the change of the angle
        bent.append(minimize_scalar(lambda c: shortest(c, e, 0, m, a, 600), bounds=(b / 2, 1.5 * b),
                                    method="bounded").fun - shortest(b, 0.0, 0, m, 0.0, 600))
        plain.append(shortest(b, e, 0, m, a, straight=True) - base)
    return float(np.abs(bent).max()), float(np.mean(plain))


def main():
    es, rows = [0.01, 0.02, 0.04, 0.08, 0.16], []
    for m, k in ((4, 2), (5, 3), (8, 2), (8, 6)):
        for b in (0.12, 0.4):
            rows.append(dict(m=m, k=k, b=b, predicted=predicted(b, k, m), e=es,
                             measured=[mean_change(b, e, k, m) for e in es]))
            q = rows[-1]
            print(m, k, b, q["predicted"], [round(v / q["predicted"], 4) for v in q["measured"]])
    g = gauge_defect(0.4, 0.05, 4)
    print("gauge", g)
    (OUT / "finite.json").write_text(json.dumps(dict(rows=rows, gauge=g), indent=1))

    import matplotlib
    matplotlib.use("Agg")
    import matplotlib.ticker
    import matplotlib.pyplot as plt
    plt.rcParams.update({"font.size": 11, "axes.spines.top": False, "axes.spines.right": False,
                         "axes.titlelocation": "left", "axes.grid": True, "grid.color": "#ececec",
                         "axes.axisbelow": True, "axes.titlesize": 12})
    fig, ax = plt.subplots(figsize=(8.4, 5))
    x = np.geomspace(0.009, 0.18, 50)
    sel = [q for q in rows if q["b"] == 0.4]
    for q, c in zip(sel, ("#257de0", "#f47230", "#00b894", "#6a4ce2")):
        ax.loglog(x, -q["predicted"] * x ** 2, color=c, lw=1.5)
        ax.loglog(es, -np.array(q["measured"]) * np.array(es) ** 2, "o", color=c, ms=8, mec="white",
                  label=f"{q['m']} waves, growing like $\\tan^{q['k']} s$")
    ax.set(xlabel="size of the bump at depth 0.5", ylabel="mean shortening of the paths",
           title="Shortest paths of depth 0.4: measured (dots), predicted (lines)")
    ax.set_xticks(es, [str(e) for e in es])
    ax.xaxis.set_minor_locator(matplotlib.ticker.NullLocator())
    ax.legend(frameon=False)
    fig.savefig(VIS / "03_finite.png", dpi=200, bbox_inches="tight", facecolor="white")


if __name__ == "__main__":
    main()
