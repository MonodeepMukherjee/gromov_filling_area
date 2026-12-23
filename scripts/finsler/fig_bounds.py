"""Figures: the window for genus-free bounds, and the rational filling numbers."""

from __future__ import annotations

import json
from fractions import Fraction
from math import ceil, floor

import numpy as np

from style import AQUA, AXIS, BLUE, GRID, INK, INK2, ORANGE, RES, SURFACE, footer, heading, plt, save


def fillings():
    """n -> (exact upper bound for f_Q(n), exact lower bound or None)."""
    out = {}
    for f in RES.glob("rational_filling_n*.json"):
        r = json.loads(f.read_text())
        out[r["n"]] = tuple(None if r[k] is None else Fraction(r[k])
                            for k in ("exact_upper", "exact_lower"))
    return dict(sorted(out.items()))


def line(ax, x, y, color, zorder=4, size=8.5, **kw):
    ax.plot(x, y, "-o", color=color, lw=2.2, ms=size, mec=SURFACE, mew=2, zorder=zorder,
            clip_on=False, **kw)


def down(x, d=1):
    """Percentage rounded down: a lower bound stays true when printed."""
    return f"{floor(100 * x * 10**d) / 10**d:.{d}f}%"


def up(x, d=1):
    """Percentage rounded up, for upper bounds."""
    return f"{ceil(100 * x * 10**d) / 10**d:.{d}f}%"


def window():
    const = {r["n"]: float(2 * Fraction(r["certified"]) / r["n"]**2)
             for r in json.loads((RES / "constant_calibrations.json").read_text())}
    whit = {}
    for r in json.loads((RES / "whitney_verified.json").read_text()):
        whit[r["n"]] = max(whit.get(r["n"], 0), r["fraction_of_2pi"])
    fq = fillings()
    top = {n: float(u / Fraction(n * (n - 1), 2)) for n, (u, _) in fq.items() if u}
    N = max(max(top), 10)
    best, cap = max(whit.values()), min(top.values())
    nb, nc = max(whit, key=whit.get), min(top, key=top.get)
    fig = plt.figure(figsize=(14, 8.8))
    heading(fig, f"Any filling, any genus: at least {down(best)} of 2π, and flux methods stop at "
                 f"{up(cap)}",
            "Holmes–Thompson filling area of the circle as a share of the hemisphere's 2π, against "
            "the number n of antipodal pairs used.\nLower bounds hold for every oriented Finsler "
            "filling. The ceiling is what surfaces with a multiple rim achieve, so no calibration can pass it.")
    ax = fig.add_axes([0.075, 0.135, 0.70, 0.675])
    ax.axhspan(best, cap, color="#f5f5f5", lw=0, zorder=0)
    for y in np.arange(0.5, 1.001, 0.1):
        ax.axhline(y, color=GRID, lw=0.8, zorder=1)
    for y in (1.0, 0.75):
        ax.axhline(y, color=INK2, lw=1.5, ls=(0, (6, 4)), zorder=2)
    x = [n for n in const if n <= N]
    line(ax, x, [const[n] for n in x], AQUA, zorder=4)
    x = sorted(whit)
    line(ax, x, [whit[n] for n in x], BLUE, zorder=6)
    x = sorted(top)
    line(ax, x, [top[n] for n in x], ORANGE, zorder=5)
    ax.set_xlim(1.7, N + 0.25), ax.set_ylim(0.47, 1.035)
    ax.set_xticks(range(2, N + 1))
    ax.set_yticks(np.arange(0.5, 1.001, 0.1), [f"{y:.0%}" for y in np.arange(0.5, 1.001, 0.1)])
    ax.spines[["top", "right", "left"]].set_visible(False)
    ax.set_xlabel("n, antipodal pairs of boundary points", fontsize=12, labelpad=8)
    ax.text(3.1, (best + cap) / 2, "open: the filling constant for surfaces\nwith a multiple rim lies here",
            fontsize=12, color=INK2, va="center", linespacing=1.4)
    # names at the right edge
    right = 0.788
    yax = lambda v: 0.135 + 0.675 * (v - 0.47) / (1.035 - 0.47)  # noqa: E731

    def tag(v, color, name, detail, dy=0.0):
        fig.text(right, yax(v) + dy, name, fontsize=12.5, fontweight="semibold", va="center")
        fig.text(right, yax(v) + dy - 0.028, detail, fontsize=11, color=INK2, va="top",
                 linespacing=1.4)
        if color:
            fig.add_artist(plt.Line2D([right - 0.011] * 2, [yax(v) + dy - 0.012, yax(v) + dy + 0.012],
                                      color=color, lw=3.5, solid_capstyle="round"))

    tag(1.0, None, "2π, the round hemisphere", "Gromov's conjecture", dy=0.018)
    tag(cap, ORANGE, f"Ceiling {up(cap, 2)}", f"exact rational chain, n = {nc}")
    tag(best, BLUE, f"Whitney calibrations {down(best, 2)}", f"exact certificate, n = {nb}",
        dy=0.022)
    tag(0.75, AQUA, "Constant calibrations 75%", "equality at n = 4; the bound\n3π/2 is proved in "
        "Lean", dy=-0.032)
    footer(fig, "Each marker is an exact rational certificate checked in integer arithmetic. "
                "Data: results/finsler. Height of the open band: "
                f"{100*(cap-best):.1f} percentage points.")
    save(fig, "01_bounds_window")


def numbers():
    fq = fillings()
    N = max(fq)
    fig = plt.figure(figsize=(14, 8.2))
    heading(fig, "The hemisphere count first fails for rational chains at n = 7",
            "Least number of squares that fill the cycle of length 2n without shortcuts, divided by "
            "the hemisphere's n(n − 1)/2. Whole surfaces still\nneed the full count up to n = 8, in "
            "every genus. Fractional combinations of surfaces get away with less.")
    ax = fig.add_axes([0.075, 0.175, 0.72, 0.62])
    ys = np.arange(0.92, 1.001, 0.02)
    for y in ys:
        ax.axhline(y, color=GRID, lw=0.8, zorder=1)
    x = list(fq)
    y = [float(fq[n][0]) / (n * (n - 1) / 2) for n in x]
    line(ax, x, y, ORANGE, zorder=4)
    xs = [n for n in x if n <= 8]
    ax.plot([2, 8], [1, 1], color=INK, lw=2.2, zorder=5)
    ax.plot(xs, [1] * len(xs), "o", color=INK, ms=8.5, mec=SURFACE, mew=2, zorder=6, clip_on=False)
    ax.plot([9, 9], [35 / 36, 1], color=INK, lw=2.2, zorder=5)
    for v in (35 / 36, 1):
        ax.plot([8.93, 9.07], [v, v], color=INK, lw=2.2, zorder=5)
    ax.text(9.14, (35 / 36 + 1) / 2, "35 or 36:\nundecided", fontsize=11.5, color=INK2, va="center",
            linespacing=1.35)
    for n in x:
        u, lo = fq[n]
        if n >= 7:
            ax.annotate(f"{u.numerator}/{u.denominator}", (n, float(u) / (n * (n - 1) / 2)),
                        xytext=(-12, -7), textcoords="offset points", fontsize=12, ha="right",
                        va="top", zorder=3, bbox=dict(fc=SURFACE, ec="none", pad=1.5))
    ax.set_xlim(1.7, N + 0.25), ax.set_ylim(min(y) - 0.012, 1.006)
    ax.set_xticks(range(2, N + 1))
    ys = [v for v in ys if v >= min(y) - 0.012]
    ax.set_yticks(ys, [f"{v:.0%}" for v in ys])
    ax.spines[["top", "right", "left"]].set_visible(False)
    ax.set_xlabel("n, half the length of the cycle", fontsize=12, labelpad=8)
    lo, hi = ax.get_ylim()
    yax = lambda v: 0.175 + 0.62 * (v - lo) / (hi - lo)  # noqa: E731
    for v, c, name, detail in ((1.0, INK, "Surfaces", "need all n(n − 1)/2\nsquares for n ≤ 8"),
                               (y[-1], ORANGE, "Rational chains", "optimum of a linear program,\nsame count for n ≤ 6")):
        fig.text(0.812, yax(v), name, fontsize=12.5, fontweight="semibold", va="center")
        fig.text(0.812, yax(v) - 0.03, detail, fontsize=11, color=INK2, va="top", linespacing=1.4)
        fig.add_artist(plt.Line2D([0.801] * 2, [yax(v) - 0.013, yax(v) + 0.013], color=c, lw=3.5,
                                  solid_capstyle="round"))
    footer(fig, "Even, oriented, square-celled surfaces. Rational values: exact primal and dual "
                "certificates (equal for n ≤ 9, within 10⁻⁶ from n = 10). Surfaces: proved in\n"
                "Lean for n ≤ 7, exact branch and bound for n = 8, 9. This answers the task in "
                "section 14.1 of Cossarini, arXiv:2009.02415: find the first nontrivial rational values.")
    save(fig, "04_rational_filling_numbers")


if __name__ == "__main__":
    window()
    numbers()
