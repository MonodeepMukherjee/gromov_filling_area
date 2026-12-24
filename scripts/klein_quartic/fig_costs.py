"""Figures 4 and 6: cost against hole size, and the price of handles against the exact bound."""
import json
import math

import numpy as np

from conformal import bergman_at_centre
from handle_cost import X_MAX, area_bound
from look import (AQUA, BLUE, GRID, INK, INK2, ORANGE, RES, SURFACE, VIOLET, YELLOW, footer,
                  heading, plt, save)
from round_hole import cost_at
from surface import PI


def table():
    out = {}
    for e in json.loads((RES / "bounds.json").read_text()):
        out.setdefault((e["k"], e["kind"]), []).append((e["r"], e["value"]))
    return {q: np.array(sorted(v)).T for q, v in out.items()}


def x1(k, r):
    return PI * bergman_at_centre(k) * np.tanh(np.asarray(r) / 2) ** 2


def frame(ax, ticks, xlab, ylab):
    for y in ticks:
        ax.axhline(y, color=GRID, lw=.8, zorder=0)
    ax.set_yticks(ticks, [f"{t:g}" for t in ticks])
    ax.minorticks_off()
    ax.set_xlabel(xlab, fontsize=12.5, labelpad=9)
    ax.set_title(ylab, loc="left", fontsize=12, color=INK2, pad=12)
    for s in ("top", "right", "left"):
        ax.spines[s].set_visible(False)


def hemisphere(ax, x):
    ax.axhline(1, color=INK2, lw=1.6, ls=(0, (5, 4)), zorder=2)
    ax.annotate("hemisphere = 1", (x, 1), (0, -7), textcoords="offset points", fontsize=11.5,
                va="top", ha="right", color=INK2)


def sizes():
    t = table()
    rows = [e for e in json.loads((RES / "canonical.json").read_text()) if e["k"] == 5]
    fig = plt.figure(figsize=(14, 8.8))
    lo, up = t[5, "lower"], t[5, "upper"]
    heading(fig, "No metric tested on the punctured Klein quartic beats the hemisphere",
            "Cost = area ÷ 2π after scaling each metric until no shortcut joins two rim points, "
            "against the size of the hole.\nBest canonical metric: 4.36. The best conformal metric "
            "approaches 1 from above as the hole shrinks and the handles become negligible.",
            x=.05, top=.957, gap=.052)
    ax = fig.add_axes([.06, .125, .70, .66])
    ax.set_yscale("log")
    frame(ax, [1, 1.5, 2, 3, 5, 10, 20], "Hole radius r in the hyperbolic metric",
          "Cost (log scale)")
    r = np.linspace(.36, 1.8, 200)
    hyp = np.array([cost_at(5, 0, q)[0] for q in r])
    ax.plot(r, hyp, color=ORANGE, lw=2.4, zorder=4)
    x = [e["r"] for e in rows]
    ax.plot(x, [e["Bergman"] for e in rows], "o", ms=9, color=VIOLET, mec=SURFACE, mew=1.6,
            zorder=6)
    ax.plot(x, [e["Calabi flat"] for e in rows], "-o", color=YELLOW, lw=2.2, ms=8, mec=SURFACE,
            mew=1.6, zorder=5)
    ax.plot(x, [e["collar"] for e in rows], "-o", color=AQUA, lw=2.2, ms=8, mec=SURFACE, mew=1.6,
            zorder=5)
    ax.fill_between(lo[0], lo[1], up[1], color=BLUE, alpha=.35, lw=0, zorder=4)
    ax.plot(lo[0], lo[1], "-o", color=BLUE, lw=2.2, ms=8, mec=SURFACE, mew=1.6, zorder=6)
    s = np.linspace(0, 1.5, 200)
    ax.plot(s, area_bound(x1(5, s)) / 2 / PI, color=INK, lw=1.8, ls=(0, (1.5, 2)), zorder=3)
    hemisphere(ax, 1.5)
    ax.set(xlim=(0, 1.52), ylim=(.8, 22))
    ends = [(YELLOW, "Calabi's flat metric", "56 equilateral triangles"),
            (ORANGE, "Hyperbolic metric", "exact formula"),
            (VIOLET, "Bergman metric", "nearly equal to the hyperbolic one"),
            (AQUA, "Best radial rescaling", "hyperbolic × function of the\ndistance to the hole"),
            (BLUE, "Best conformal metric", "band: certified lower bound to\naudited example"),
            (INK, "Proved for all metrics", "with this conformal hole size")]
    for i, (c, a, b) in enumerate(ends):
        y = .765 - .098 * i
        fig.patches.append(plt.Rectangle((.785, y - .016), .016, .008, color=c,
                                         transform=fig.transFigure))
        fig.text(.810, y, a, fontsize=12.5, fontweight="semibold", va="top")
        fig.text(.810, y - .028, b, fontsize=10.5, color=INK2, va="top", linespacing=1.35)
    footer(fig, "Hole centred on a heptagon, rim marked uniformly by angle. Lower bounds: "
                "finite-element duality at 11 hole sizes. Nothing is claimed between them.",
           x=.05, y=.024)
    save(fig, "04_cost_by_hole_size")


def price():
    t = table()
    fig = plt.figure(figsize=(14, 8.8))
    heading(fig, "Every handle has a price: the exact bound and three genus-3 surfaces",
            "Cost against the Bergman mass x₁ of the hole, a number between 0 and 1 that measures "
            "how strongly the handles couple to the rim.\nNo filling lies in the grey region. "
            f"A filling cheaper than the hemisphere would need x₁ < {X_MAX:.4f}.",
            x=.05, top=.957, gap=.052)
    ax = fig.add_axes([.06, .125, .88, .66])
    ax.set_yscale("log")
    frame(ax, [1, 1.5, 2, 3, 5, 10], "Bergman mass x₁ of the first mode", "Cost (log scale)")
    x = np.linspace(0, .76, 400)
    y = area_bound(x) / 2 / PI
    ax.fill_between(x, .1, y, color="#efefef", lw=0, zorder=1)
    ax.plot(x, y, color=INK, lw=2, zorder=3)
    hemisphere(ax, .755)
    ax.plot([X_MAX] * 2, [.8, 1], color=INK2, lw=1.4)
    ax.plot(X_MAX, 1, "o", ms=9, color=INK, mec=SURFACE, mew=1.6, zorder=6)
    for k, c, name in ((7, ORANGE, "Wiman's curve,\nWeierstrass point"),
                       (5, BLUE, "Klein quartic"), (3, AQUA, "Wiman's curve,\ngeneric point")):
        lo, up = t[k, "lower"], t.get((k, "upper"))
        q = x1(k, lo[0])
        if up is not None and len(up[0]) == len(lo[0]):
            ax.fill_between(q, lo[1], up[1], color=c, alpha=.35, lw=0, zorder=4)
        ax.plot(q, lo[1], "-o", color=c, lw=2.2, ms=8.5, mec=SURFACE, mew=1.6, zorder=5)
        ax.annotate(name, (q[-1], lo[1][-1]), (13, -4 if k == 3 else 0), textcoords="offset points",
                    ha="left", va="bottom" if k == 3 else "center", linespacing=1.3, fontsize=12.5, fontweight="semibold")
    ax.text(.47, 1.45, "impossible for any orientable filling", fontsize=12.5, color=INK2,
            ha="center")
    ax.annotate("Area ≥ 14ζ(3)/π + (32/π) · x₁/(1 − x₁)", (.47, area_bound(.47) / 2 / PI),
                (14, -14), textcoords="offset points", fontsize=12, ha="left")
    ax.set(xlim=(0, .76), ylim=(.8, 11.5))
    footer(fig, "Bands: certified lower bound to audited example, for a round hole with a uniform "
                "rim at 11 radii from 0.05 to 1.5.", x=.05, y=.024)
    save(fig, "06_price_of_handles")


if __name__ == "__main__":
    sizes()
    price()
