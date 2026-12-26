#!/usr/bin/env python3
"""Data charts: descent curves, scoreboard, phase diagram, false positive, gimbal lock, SLSQP."""
import sys

import numpy as np
from matplotlib.colors import LogNorm

from core import TWO_PI, load_json
from render import AQUA, BLUE, GRID, INK, INK2, ORANGE, plt, save, style

NAMES = {"disk": "disc (genus 0)", "handle1": "1 handle (genus 1)", "handle2": "2 handles (genus 2)",
         "handle3": "3 handles (genus 3)", "torus1": "# Euler torus (genus 1)",
         "torus2": "# 2 Euler tori (genus 2)", "klein": "Klein handle (non-orientable)",
         "crosscap": "crosscap (non-orientable)"}


def descent():
    res = [r for r in load_json("optimize") if r["metric"] == "round"]
    fig, axs = plt.subplots(1, 2, figsize=(14, 5.4), sharey=True, gridspec_kw=dict(wspace=.08))
    for ax, ks, t in ((axs[0], ("handle1", "handle2", "handle3"), "Handles glued to the hemisphere"),
                      (axs[1], ("torus1", "torus2", "klein"), "Euler tori and a Klein handle")):
        for k, c in zip(ks, (BLUE, ORANGE, AQUA)):
            r = next(x for x in res if x["kind"] == k)
            y = [h[0] / TWO_PI for h in r["history"]] + [r["final"]["area"] / TWO_PI]
            ax.plot(range(len(y)), y, color=c, marker="o", ms=5, label=NAMES[k])
        ax.axhline(1, color=INK, lw=1, ls=(0, (4, 3)))
        ax.set_yscale("log")
        ax.set_yticks([1, 1.5, 2, 3, 4, 6], ["1", "1.5", "2", "3", "4", "6"])
        ax.minorticks_off()
        ax.set_xlabel("outer round (60 L-BFGS steps each)")
        ax.set_title(t)
        ax.legend(loc="upper right")
    axs[0].set_ylabel("area / 2π (log scale)")
    axs[0].text(0, .97, "theorem: no surface in round S³ goes below this line", color=INK2,
                va="top", fontsize=10)
    axs[0].set_ylim(.9, 7)
    save(fig, "07_descent")


def scoreboard():
    res = load_json("optimize")
    mets = ["round", "stretched", "squashed-2", "squashed-23", "mixed", "free-a", "free-b"]
    lab = ["round\n(1, 1, 1)", "stretched\n(1, 1.4, 1.2)", "squashed\n(1, 0.7, 1)",
           "squashed\n(1, .75, .75)", "mixed\n(1, 0.6, 1.5)", "optimised λ\nstart (1, .6, .8)",
           "optimised λ\nstart (1, 1.5, .6)"]
    fig, ax = plt.subplots(figsize=(13.5, 6))
    ax.axhspan(.2, 1, color=ORANGE, alpha=.1, lw=0)
    ax.axhline(1, color=INK, lw=1.2, ls=(0, (4, 3)))
    ax.text(6.45, .985, "a counterexample would be here", ha="right", va="top", color=INK2)
    groups = [("genus 0", ("disk",), BLUE, "o"), ("genus 1", ("handle1", "torus1"), AQUA, "s"),
              ("genus 2 and 3 (open cases)", ("handle2", "handle3", "torus2"), ORANGE, "D")]
    for j, (g, ks, c, mk) in enumerate(groups):
        xs, ys = [], []
        for i, m in enumerate(mets):
            q = [r for r in res if r["metric"] == m and r["kind"] in ks]
            for t, r in enumerate(q):
                xs.append(i + (j - 1) * .24 + (t - (len(q) - 1) / 2) * .08)
                ys.append(r["final"]["rho"])
        ax.scatter(xs, ys, s=75, color=c, marker=mk, edgecolor=ax.get_facecolor(), lw=1.5,
                   label=g, zorder=3)
    ax.set_xticks(range(len(mets)), lab, fontsize=9.5)
    ax.set_xlim(-.55, 6.5)
    ax.set_ylim(.9, None)
    ax.grid(axis="x", visible=False)
    ax.set_ylabel("ρ = area / (2π m²)")
    ax.set_title("Best filling found, by genus and by left-invariant metric (λ₁, λ₂, λ₃)")
    ax.legend(loc="upper left", ncol=3)
    save(fig, "08_scoreboard")


def phase():
    d = load_json("phase_diagram")
    g = np.array(d["grid"])
    n = len(g)
    ix = {round(x, 9): i for i, x in enumerate(g)}
    best = {}
    for r in d["rows"]:
        k = (ix[round(r["l2"], 9)], ix[round(r["l3"], 9)])
        if k not in best or r["rho"] < best[k]["rho"]:
            best[k] = r
    Z = {q: np.array([[best[i, j][q] for i in range(n)] for j in range(n)])
         for q in ("area", "m", "rho")}
    e = np.exp(np.linspace(np.log(g[0]) - np.log(g[1] / g[0]) / 2,
                           np.log(g[-1]) + np.log(g[1] / g[0]) / 2, n + 1))
    fig, ax = plt.subplots(1, 3, figsize=(17, 5.4), gridspec_kw=dict(wspace=.25))
    for a, (q, z, t, cm, nm) in zip(ax, (
            ("area", Z["area"] / TWO_PI, "Area / 2π: cheap when squashed", "viridis",
             LogNorm(.35, 3)),
            ("m", Z["m"], "m: distance kept between rim points", "viridis", None),
            ("rho", Z["rho"], "ρ = area / (2π m²): never below 1", "magma", LogNorm(1, 4)))):
        im = a.pcolormesh(e, e, z, cmap=cm, norm=nm)
        a.set_xscale("log"), a.set_yscale("log")
        a.set_xticks([.5, 1, 2], ["0.5", "1", "2"]), a.set_yticks([.5, 1, 2], ["0.5", "1", "2"])
        a.minorticks_off()
        a.grid(False)
        a.plot([1, 1, e[-1]], [e[-1], 1, 1], color="white", lw=1.6, ls=(0, (4, 3)))
        a.plot(1, 1, "o", ms=9, color="white", mec="#111", mew=1.5)
        a.set_xlabel("λ₂"), a.set_ylabel("λ₃")
        a.set_title(t)
        cb = fig.colorbar(im, ax=a, pad=.02, extend="neither" if q == "m" else "max")
        cb.outline.set_edgecolor(GRID)
        if q != "m":
            tk = [.5, 1, 2] if q == "area" else [1, 1.5, 2, 3, 4]
            cb.set_ticks(tk, labels=[str(v) for v in tk])
            cb.ax.minorticks_off()
    fig.text(.5, -.05, "Best of three great hemispheres for each metric, λ₁ = 1. White dot: round "
             "metric. Inside the dashed corner (λ₂, λ₃ ≥ 1) the distance condition is automatic.",
             ha="center", color=INK2)
    save(fig, "09_phase_diagram")


def false_positive():
    d = load_json("false_positive")
    fig, ax = plt.subplots(figsize=(9.5, 5.4))
    for (name, v), c in zip(d.items(), (ORANGE, BLUE)):
        ks, y = [r["k"] for r in v["rows"]], [r["rho"] for r in v["rows"]]
        ax.plot(ks, y, color=c, marker="o", ms=8, label=name)
    ax.axhline(1, color=INK, lw=1.2, ls=(0, (4, 3)))
    ax.text(16, .97, "genus-1 theorem: ρ ≥ 1", color=INK2, va="top", ha="right")
    ax.set_xscale("log")
    ax.set_xticks([1, 2, 4, 8, 16], ["1", "2", "4", "8", "16"])
    ax.minorticks_off()
    ax.set_ylim(0, None)
    ax.set_xlabel("Steiner points per edge in the shortest-path graph")
    ax.set_ylabel("reported ρ of the same surface")
    ax.set_title("A false counterexample: slivers fool a coarse distance solver")
    ax.legend(loc="lower right", bbox_to_anchor=(1, .08))
    save(fig, "10_false_positive")


def gimbal():
    d = load_json("exact")["chart"]
    fig, ax = plt.subplots(figsize=(9.5, 5.4))
    ref = min(min(v) for k, v in d.items() if "min" not in k) - 1e-4
    for (k, st, c) in (("quaternion", "-", BLUE), ("euler (metric gradient)", (0, (5, 3)), ORANGE),
                       ("euler (raw gradient)", "-", AQUA)):
        ax.plot(np.array(d[k]) - ref, color=c, ls=st, label=k)
    ax.set_yscale("log")
    ax.set_xlabel("gradient step")
    ax.set_ylabel("area above the lowest value reached")
    ax.set_title("Descent beside gimbal lock (closest vertex: sin β = 0.001)")
    ax.legend()
    save(fig, "11_gimbal_descent")


def slsqp():
    runs = [r for s in range(2) for r in load_json(f"slsqp_{s}")]
    fig, ax = plt.subplots(figsize=(9.5, 5.4))
    for i, r in enumerate(runs):
        ax.plot(r["history"], color=BLUE, alpha=.85, lw=1.6,
                label="area / 2π on the solver's coarse mesh" if i == 0 else None)
        ax.plot(len(r["history"]) - 1, r["fine"]["rho"], "o", ms=8, color=ORANGE,
                mec=ax.get_facecolor(), mew=1.5, zorder=4,
                label="ρ of the result on the refined mesh" if i == 0 else None)
    ax.axhline(1, color=INK, lw=1.2, ls=(0, (4, 3)))
    ax.set_xlabel("SLSQP iteration")
    ax.set_ylabel("area / 2π, ρ")
    ax.set_title(f"SLSQP over discs and metrics: {len(runs)} random starts")
    ax.legend(loc="upper right")
    save(fig, "12_slsqp")


ALL = dict(descent=descent, scoreboard=scoreboard, phase=phase, false=false_positive,
           gimbal=gimbal, slsqp=slsqp)
if __name__ == "__main__":
    style()
    for n in sys.argv[1:] or ALL:
        ALL[n]()
