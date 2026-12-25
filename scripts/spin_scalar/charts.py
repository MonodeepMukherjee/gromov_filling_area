"""Charts: constant-curvature fillings by genus, and the curvature-systole map."""
import glob
import json

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

OUT = "visualizations/spin_scalar"
BG, PAGE, INK, SUB, GRID = "#191919", "#0b0b0b", "#efefef", "#9c9c9c", "#303030"
BLUE, ORANGE, AQUA = "#338ced", "#e76624", "#00a888"
PI = np.pi
plt.rcParams.update({"font.size": 11, "text.color": INK, "axes.labelcolor": SUB,
                     "xtick.color": SUB, "ytick.color": SUB, "axes.edgecolor": "#474747",
                     "axes.facecolor": BG, "figure.facecolor": PAGE, "legend.frameon": False,
                     "axes.spines.top": False, "axes.spines.right": False, "lines.linewidth": 2})


def rows():
    return [r for f in sorted(glob.glob("results/spin_scalar/constant_curvature_g*.json"))
            for r in json.load(open(f))]


def bound(kappa, s):
    """Half-disc bound pi (1 - cos(sqrt(kappa) R)) / kappa, R = min(pi, pi / sqrt(kappa), s / 2)."""
    kappa, s = np.broadcast_arrays(np.asarray(kappa, float), np.asarray(s, float))
    q = np.sqrt(np.abs(kappa)); R = np.minimum(PI, s / 2)
    with np.errstate(divide="ignore", invalid="ignore"):
        Rp = np.minimum(R, np.where(q > 0, PI / q, np.inf))
        return np.where(np.abs(kappa) < 1e-9, PI * R ** 2 / 2, np.where(
            kappa > 0, PI * (1 - np.cos(q * Rp)) / kappa, PI * (np.cosh(q * R) - 1) / -kappa))


def threshold(kappa):
    q = np.sqrt(np.abs(kappa))
    with np.errstate(divide="ignore", invalid="ignore"):
        return np.where(q < 1e-6, 4., np.where(kappa > 0, 4 * np.arcsin(np.minimum(q, 1)) / q,
                                               4 * np.arcsinh(q) / q))


def head(fig, title, sub):
    H = fig.get_size_inches()[1]
    fig.text(.045, 1 - .42 / H, title, fontsize=19, weight="bold", va="center")
    fig.text(.045, 1 - .72 / H, sub, fontsize=11.5, color=SUB, va="top", linespacing=1.45)


def ladder(R):
    G = sorted({r["genus"] for r in R})
    fig = plt.figure(figsize=(11.5, 7)); ax = fig.add_axes([.085, .1, .87, .69])
    head(fig, "Constant negative curvature: handles help, but not enough",
         "Each dot is one gluing pattern of hexagons, optimised over all its shapes. Every surface is "
         "a filling without shortcuts.\nThe conjecture says no dot can fall below 1.")
    rng = np.random.default_rng(0)
    for g in G:
        y = np.array([r["area"] for r in R if r["genus"] == g]) / 2 / PI
        x = g + (rng.uniform(-.16, .16, len(y)) if len(y) > 1 else 0)
        ax.scatter(x, y, s=34, color=BLUE, alpha=.55, lw=0, zorder=2)
    b = [min(r["area"] for r in R if r["genus"] == g) / 2 / PI for g in G]
    e = [min(r["equal_seams_area"] for r in R if r["genus"] == g) / 2 / PI for g in G]
    ax.plot(G, b, color=BLUE, marker="o", ms=10, mec=BG, mew=2, zorder=4, label="Best found")
    ax.plot(G, e, color=ORANGE, marker="o", ms=9, mec=BG, mew=2, zorder=3,
            label="Best with all seams equal")
    for g, v in zip(G, b):
        ax.annotate(f"{v:.3f}", (g, v), (0, -20), textcoords="offset points", ha="center",
                    weight="bold")
    ax.axhline(1, color=INK, lw=1.5, ls=(0, (5, 4)))
    ax.text(G[-1] + .4, 1.03, "Round hemisphere", ha="right", va="bottom")
    ax.set(xticks=G, xlim=(G[0] - .4, G[-1] + .45), ylim=(.8, max(e) * 1.06), xlabel="Genus",
           ylabel="Area / 2π")
    ax.grid(axis="y", color=GRID, lw=.8); ax.set_axisbelow(True); ax.legend(loc="upper left")
    fig.savefig(f"{OUT}/03_area_by_genus.png", dpi=260); plt.close(fig)


def curvature_map(R):
    fig = plt.figure(figsize=(12.5, 7.8)); ax = fig.add_axes([.075, .095, .8, .7])
    head(fig, "Where a filling cannot beat the hemisphere",
         "Horizontal: largest curvature K on the surface. Vertical: length of the shortest loop that "
         "cannot be shrunk. Colour: area guaranteed by the half disc.\nAbove the white curve the "
         "conjecture holds in every genus. A counterexample has to lie below it, or have K > 1 "
         "somewhere. Diamonds: cheapest constant-curvature fillings found.")
    x = np.linspace(-4, 2, 700); y = np.linspace(0, 7.4, 600); X, Y = np.meshgrid(x, y)
    Z = bound(X, Y) / 2 / PI
    levels = np.concatenate([np.linspace(0, 1, 11), np.geomspace(1.25, 32, 14)])
    from matplotlib.colors import BoundaryNorm, LinearSegmentedColormap
    cmap = LinearSegmentedColormap.from_list("m", ["#161222", "#3b1c6b", "#7a1f8f", "#c42b84",
                                                   "#f0544f", "#ff8c1a", "#ffd23f", "#fff6c2"])
    im = ax.contourf(X, Y, Z, levels=levels, cmap=cmap, norm=BoundaryNorm(levels, 256),
                     extend="max")
    k = np.linspace(-4, 1, 500); ax.plot(k, threshold(k), color="white", lw=3)
    ax.plot([1, 1], [2 * PI, 7.4], color="white", lw=3)
    ax.plot(1, 2 * PI, "o", ms=10, color="white", mec=PAGE, mew=2)
    ax.annotate("K ≤ 1 and loops ≥ 2π", (1, 2 * PI), (12, -4), textcoords="offset points",
                weight="bold")
    ax.annotate("K ≤ 0: loops ≥ 4", (0, 4), (-150, 62), textcoords="offset points",
                color="#0b0b0b", weight="bold", arrowprops=dict(arrowstyle="-", color="#0b0b0b"))
    ax.annotate("K ≤ −1: loops ≥ 3.53", (-1, float(threshold(-1.))), (-215, 34),
                textcoords="offset points", color="#0b0b0b", weight="bold",
                arrowprops=dict(arrowstyle="-", color="#0b0b0b"))
    for g in sorted({r["genus"] for r in R}):
        r = min((r for r in R if r["genus"] == g), key=lambda r: r["area"])
        if r["K"] > -4:
            ax.plot(r["K"], r["systole"], "D", ms=10, color=AQUA, mec="white", mew=1.5)
            ax.annotate(f"genus {g}: true area {r['area'] / 2 / PI:.2f} × 2π", (r["K"], r["systole"]),
                        (12, -4), textcoords="offset points", weight="bold")
    ax.set(xlabel="Largest curvature K", ylabel="Shortest loop that cannot be shrunk",
           xlim=(-4, 2), ylim=(0, 7.4))
    cb = fig.colorbar(im, cax=fig.add_axes([.895, .095, .018, .7]), ticks=[0, .5, 1, 2, 4, 8, 16, 32])
    cb.ax.set_yticklabels(["0", "0.5", "1", "2", "4", "8", "16", "32"])
    cb.set_label("Guaranteed area / 2π"); cb.outline.set_visible(False)
    fig.savefig(f"{OUT}/04_curvature_systole_map.png", dpi=260); plt.close(fig)


if __name__ == "__main__":
    R = rows(); ladder(R); curvature_map(R)
