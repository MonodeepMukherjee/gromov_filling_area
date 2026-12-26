"""Charts from results/tate_shafarevich/{sweeps,arithmetic}.json."""
import json
import sys

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.colors import ListedColormap
import numpy as np
from scipy.spatial import ConvexHull

OUT = "visualizations/tate_shafarevich"
BG, PAGE, INK, SUB, GRID = "#191919", "#0b0b0b", "#efefef", "#9c9c9c", "#303030"
BLUE, ORANGE, AQUA, YELLOW = "#338ced", "#e76624", "#00a888", "#d28e05"
PI = np.pi
BASE = PI ** 2 / 2
plt.rcParams.update({"font.size": 11, "text.color": INK, "axes.labelcolor": SUB,
                     "xtick.color": SUB, "ytick.color": SUB, "axes.edgecolor": "#474747",
                     "axes.facecolor": BG, "figure.facecolor": PAGE, "legend.frameon": False,
                     "axes.spines.top": False, "axes.spines.right": False, "axes.titlesize": 13,
                     "axes.titlelocation": "left", "axes.titlepad": 12, "lines.linewidth": 2})


def data(sweep):
    return [r for r in json.load(open("results/tate_shafarevich/sweeps.json"))
            if r["sweep"] == sweep]


def gains(r):
    return np.array([t["gain"] for t in r["twists"]])


def head(fig, title, sub):
    H = fig.get_size_inches()[1]
    fig.text(.045, 1 - .42 / H, title, fontsize=19, weight="bold", va="center")
    fig.text(.045, 1 - .72 / H, sub, fontsize=11.5, color=SUB, va="top", linespacing=1.45)


def save(fig, name):
    fig.savefig(f"{OUT}/{name}", dpi=260, facecolor=PAGE); plt.close(fig)


def dictionary():
    A = json.load(open("results/tate_shafarevich/arithmetic.json"))
    fig = plt.figure(figsize=(15, 7.6))
    head(fig, "Everywhere locally, nowhere globally",
         "Left and middle: the classical example, Selmer's cubic 3x³ + 4y³ + 5z³ = 0. It has real "
         "points and points over every ℚₚ, but no rational point.\nRight: the same pattern for the "
         "boundary loop of a surface with handles. Abelian quotients never see that it is not a "
         "square; one group of order 64 does.")
    ax = fig.add_axes([.045, .12, .28, .60])
    t = np.linspace(-3, 3, 900); X, Y = np.meshgrid(t, t)
    F = 3 * X ** 3 + 4 * Y ** 3 + 5
    m = ax.contourf(X, Y, np.arcsinh(F / 6), 60, cmap="twilight_shifted", vmin=-4, vmax=4)
    m.set_rasterized(True)
    ax.contour(X, Y, F, [0], colors="white", linewidths=2.6)
    ax.set(title="Real points: a whole curve (z = 1)", xlabel="x", ylabel="y")
    ax = fig.add_axes([.385, .12, .27, .60])
    p, c = np.array(A["primes"]), np.array(A["counts"])
    x = np.linspace(2, 200, 400)
    ax.fill_between(x, np.maximum(x + 1 - 2 * np.sqrt(x), 0), x + 1 + 2 * np.sqrt(x),
                    color=BLUE, alpha=.22, lw=0)
    ax.scatter(p, c, s=46, c=ORANGE, edgecolor=BG, linewidth=1.2, zorder=3)
    ax.text(110, 176, "Hasse–Weil range\np + 1 ± 2√p", ha="right", color=INK, fontsize=10.5)
    ax.set(title="Points mod p: never zero", xlabel="prime p", ylabel="points mod p",
           ylim=(0, 235), xlim=(0, 202))
    ax.grid(color=GRID, lw=.7); ax.set_axisbelow(True)
    ax = fig.add_axes([.715, .12, .27, .60])
    n = np.arange(2, 38)
    ok = np.array([A["heisenberg"][str(k)] for k in n])
    for k, s in zip(n, ok):
        i, j = (k - 2) % 6, (k - 2) // 6
        ax.add_patch(plt.Rectangle((i + .04, -j + .04), .92, .92, fc=BLUE if s else ORANGE))
        ax.text(i + .5, -j + .6, f"{k}", ha="center", va="center", fontsize=14, color="white")
        ax.text(i + .5, -j + .25, "square" if s else "no", ha="center", va="center",
                fontsize=8.5, color="white")
    ax.set(xlim=(0, 6), ylim=(-5, 1), aspect="equal",
           title="Is [a, b] a square in Heis(ℤ/n)?"); ax.axis("off")
    ax.text(0, -5.1, "It fails exactly when 4 divides n (checked to n = 64).", color=SUB,
            va="top", fontsize=10.5)
    save(fig, "02_local_global.png")


def bodies():
    R = data("size")
    fig, axs = plt.subplots(1, 4, figsize=(17, 6.3), sharex=True, sharey=True)
    fig.subplots_adjust(left=.05, right=.985, top=.68, bottom=.12, wspace=.07)
    head(fig, "Selmer bodies: which twists fit the rim?",
         "Each point is a pair of periods (a₁, a₂) that a 1-Lipschitz multi-valued function can have, "
         "given its values on the rim. One torus handle, growing from left to right.\nThe two dots "
         "are the best pair found; twice the area of the shaded triangle is their pairing ⟨a, b⟩, "
         "which is added to the area bound.")
    for ax, r in zip(axs, R):
        for key, col, lab in (("K_phi", BLUE, "K(φ), first anchor"),
                              ("K_psi", ORANGE, "K(ψ), a quarter turn away")):
            q = np.array(r[key]); q = q[ConvexHull(q).vertices]
            ax.fill(*q.T, fc=col, alpha=.38, lw=0); ax.fill(*q.T, fc="none", ec=col, lw=2, label=lab)
            for s in (.25, .5, .75):
                ax.fill(*(s * q).T, fc="none", ec=col, lw=.7, alpha=.55)
        t = r["twists"][0]; a, b = np.array(t["a"]), np.array(t["b"])
        ax.fill(*np.array([[0, 0], a, b]).T, fc="#ffffff", alpha=.28, lw=0)
        for v, col in ((a, BLUE), (b, ORANGE)):
            ax.plot([0, v[0]], [0, v[1]], color="white", lw=1.3)
            ax.scatter(*v, s=80, c=col, edgecolor="white", linewidth=1.6, zorder=4)
        ax.set_title(f"torus side {r['side']:.2f}\ngain ⟨a, b⟩ = {t['gain']:.2f}", fontsize=12.5)
        ax.set_aspect("equal"); ax.grid(color=GRID, lw=.7); ax.set_axisbelow(True)
        ax.set_xlabel("period a₁")
    axs[0].set_ylabel("period a₂")
    axs[0].legend(loc="lower left", fontsize=9.5, labelcolor=INK)
    save(fig, "03_selmer_bodies.png")


def bounds():
    fig, axs = plt.subplots(1, 3, figsize=(17, 7.2))
    fig.subplots_adjust(left=.05, right=.985, top=.74, bottom=.11, wspace=.2)
    head(fig, "What the twist adds, and why it cannot settle the conjecture",
         "Every surface is a certified filling: no rim corner has a shortcut. The twisted bound is "
         "larger for thick handles, but the gain is at most 2 × side², so it dies with the mouth.\n"
         "The 6.029 bound is this repository's earlier certificate for all oriented fillings.")
    ax = axs[0]; R = data("mouth"); s = np.array([r["side"] for r in R])
    G = np.array([gains(r) for r in R])
    ax.plot(s, [r["area"] for r in R], "-o", color=AQUA, ms=8, mec=BG)
    ax.plot(s, BASE + G.max(1), "-o", color=ORANGE, ms=8, mec=BG)
    ax.text(s[-2] - .12, R[-2]["area"], "actual area", ha="right")
    ax.text(s[-2] + .1, BASE + G[-2].max() - .75, "twisted bound")
    for y, l in ((BASE, "same bound, no twist: π²/2"), (6.0289, "best bound, every genus: 6.029"),
                 (2 * PI, "conjecture: 2π")):
        ax.axhline(y, color=SUB, lw=1.2, ls=(0, (4, 3)))
        ax.text(s[-1], y + (.14 if y > 6.1 else -.5), l, ha="right", fontsize=9.5, color=INK)
    ax.set(title="Thicker handle, stronger bound", ylim=(4.1, 18.4), xlabel="side of the glued torus", ylabel="area")
    ax = axs[1]
    x = np.linspace(.4, 4.2, 100)
    ax.fill_between(x, 2 * x ** 2, 100, color=ORANGE, alpha=.16, lw=0)
    ax.plot(x, 2 * x ** 2, color=SUB, lw=1.4)
    ax.plot(s, G.max(1), "-o", color=ORANGE, ms=8, mec=BG)
    ax.axhline(2 * PI - BASE, color=BLUE, lw=1.6)
    ax.text(4.1, (2 * PI - BASE) * .92, "2π − π²/2 = 1.348: a filling\nabove this line has area > 2π",
            fontsize=9.5, ha="right", va="top")
    ax.text(.62, 9, "impossible:\ngain ≤ 2 × side²", fontsize=10.5)
    ax.text(1.2, .34, "computed gain", fontsize=10.5)
    ax.set(xscale="log", yscale="log", xlim=(.45, 4.3), ylim=(.08, 40), title="Thin handle, no gain",
           xlabel="side of the glued torus (log)", ylabel="gain ⟨a, b⟩ (log)")
    ax.set_xticks([.5, 1, 2, 4], ["0.5", "1", "2", "4"]); ax.minorticks_off()
    ax.set_yticks([.1, 1, 10], ["0.1", "1", "10"])
    ax = axs[2]
    g1 = [r for r in data("mouth") if r["rho"] == .3]
    R = g1 + data("genus"); gs = [r["g"] for r in R]
    ax.bar(gs, [BASE] * len(R), color=BLUE, width=.62)
    ax.bar(gs, [gains(r).max() - .06 for r in R], bottom=BASE + .06, color=ORANGE, width=.62)
    ax.plot(gs, [r["area"] for r in R], "o", color=AQUA, ms=11, mec=BG, mew=2)
    for r in R:
        ax.text(r["g"], BASE + gains(r).max() + (.45 if r["g"] == 1 else .15), f"+{gains(r).max():.2f}", ha="center")
    ax.axhline(2 * PI, color=SUB, lw=1.2, ls=(0, (4, 3)))
    ax.text(.42, 2 * PI + .15, "2π", fontsize=10)
    h = [plt.Rectangle((0, 0), 1, 1, fc=BLUE), plt.Rectangle((0, 0), 1, 1, fc=ORANGE),
         plt.Line2D([], [], marker="o", ls="", color=AQUA, ms=9)]
    ax.legend(h, ["without twist", "gain from Ш", "actual area"], loc="upper left", labelcolor=INK)
    ax.set(title="More handles of the same size", xlabel="genus", ylabel="area", ylim=(0, 19),
           xticks=gs)
    for a in axs:
        a.grid(color=GRID, lw=.7, axis="y"); a.set_axisbelow(True)
    save(fig, "05_bounds.png")


if __name__ == "__main__":
    for f in sys.argv[1:]:
        globals()[f]()
