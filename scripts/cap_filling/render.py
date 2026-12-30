"""Figures for visualizations/cap_filling. Usage: render.py"""
import json
import os

import matplotlib
import numpy as np

matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.cm import ScalarMappable
from matplotlib.colors import LinearSegmentedColormap, LogNorm

HERE = os.path.dirname(os.path.abspath(__file__))
RES, VIS = (os.path.join(HERE, "..", "..", d, "cap_filling") for d in ("results", "visualizations"))
J = json.load(open(os.path.join(RES, "caps.json")))
R = {k: np.array([r[k] for r in J["rows"]]) for k in J["rows"][0]}
BG, INK, DIM, GRID = "#12131a", "#f0f0f2", "#a5a7b4", "#2b2d3a"
BLUE, ORANGE, AQUA = "#338ced", "#e76624", "#00a888"
SEQ = LinearSegmentedColormap.from_list("blue", ["#143a6b", "#1b64be", "#519ced", "#cce3fd"])
plt.rcParams.update({
    "figure.facecolor": BG, "axes.facecolor": BG, "savefig.facecolor": BG, "text.color": INK,
    "axes.labelcolor": INK, "xtick.color": DIM, "ytick.color": DIM, "axes.edgecolor": GRID,
    "font.size": 13, "axes.spines.top": False, "axes.spines.right": False, "legend.frameon": False})


def save(fig, name):
    fig.savefig(os.path.join(VIS, name), dpi=200)
    plt.close(fig)
    print("wrote", name)


def shares():
    fig, ax = plt.subplots(figsize=(13, 8), constrained_layout=True)
    d, cap = R["degrees"], R["cap"]
    ax.fill_between(d, R["share"], 1, color=DIM, alpha=.22, lw=0)
    ax.axhline(1, color=INK, lw=1.5)
    ax.text(2, 1.004, "the cap itself: conjectured minimum for every genus", color=INK)
    for k, c, lab in (("energy", BLUE, "Fourier bound with h = arcsin(s cos t)"),
                      ("lean", AQUA, "π(s + s³/8)², proved in Lean"),
                      ("gluing", ORANGE, "gluing: cap area − 0.2543")):
        ax.plot(d, R[k] / cap, color=c, lw=2.2, label=lab)
    w = J["worst"]
    ax.plot(w["degrees"], w["share"], "o", ms=9, color=INK, mec=BG, mew=2)
    ax.annotate(f"weakest point: {w['share']:.1%} at {w['degrees']:.0f}°", (w["degrees"], w["share"]),
                (72.5, .905), ha="center", arrowprops=dict(arrowstyle="-", color=DIM))
    ax.text(89.5, .9725, "open", color=INK, ha="right")
    ax.set(xlim=(0, 90), ylim=(.8, 1.02), xticks=range(0, 91, 15), yticks=[.8, .85, .9, .95, 1],
           xlabel="radius ρ of the cap (90° = hemisphere, Gromov's problem)",
           ylabel="lower bound / area of the cap")
    ax.xaxis.set_major_formatter(lambda v, _: f"{v:.0f}°")
    ax.yaxis.set_major_formatter(lambda v, _: f"{v:.0%}")
    ax.set_title("Filling the rim of a spherical cap: lower bounds valid for every genus", loc="left",
                 fontsize=17, pad=12)
    ax.grid(color=GRID, lw=.6)
    ax.set_axisbelow(True)
    ax.legend(loc="lower left")
    save(fig, "01_lower_bounds.png")


def savings():
    fig, ax = plt.subplots(figsize=(13, 8), constrained_layout=True)
    d = R["degrees"]
    y = 100 * (R["cap"] - R["best"]) / (2 * np.pi)
    ax.fill_between(np.r_[0, d], np.r_[1e-9, y], 100, color=ORANGE, alpha=.16, lw=0)
    ax.plot(d, y, color=ORANGE, lw=2.4)
    ax.text(9, 1.2, "impossible: a surface that differs from the hemisphere\nonly inside radius ρ cannot save this much",
            fontsize=14)
    for a in (15, 30, 45, 60, 90):
        v = y[np.flatnonzero(d == a)[0]]
        ax.plot(a, v, "o", ms=9, color=ORANGE, mec=BG, mew=2, clip_on=False, zorder=5)
        ax.annotate(f"{v:.2g}%", (a, v), (10, -16) if a < 90 else (-10, 12), textcoords="offset points",
                    ha="left" if a < 90 else "right")
    ax.set(yscale="log", xlim=(0, 90), ylim=(1e-5, 100), xticks=range(0, 91, 15),
           xlabel="radius ρ of the region that is replaced",
           ylabel="largest possible saving, share of 2π")
    ax.xaxis.set_major_formatter(lambda v, _: f"{v:.0f}°")
    ax.yaxis.set_major_formatter(lambda v, _: f"{v:.10f}".rstrip("0").rstrip(".") + "%")
    ax.set_title("How much area can handles save if they sit inside radius ρ?", loc="left", fontsize=17, pad=12)
    ax.grid(color=GRID, lw=.6)
    ax.set_axisbelow(True)
    save(fig, "02_largest_saving.png")


def hemisphere():
    fig = plt.figure(figsize=(12, 9))
    ax = fig.add_axes([-.02, -.02, .9, .98], projection="3d")
    norm = LogNorm(1e-4, 10)
    p, q = np.meshgrid(np.linspace(0, np.pi / 2, 181), np.linspace(0, 2 * np.pi, 361))
    y = 100 * (R["cap"] - R["best"]) / (2 * np.pi)
    c = SEQ(norm(np.interp(np.degrees((p[1:, 1:] + p[:-1, :-1]) / 2), R["degrees"], y)))
    X, Y, Z = np.sin(p) * np.cos(q), np.sin(p) * np.sin(q), np.cos(p)
    ax.plot_surface(X, Y, Z, facecolors=c, rcount=181, ccount=361, shade=False, antialiased=False, lw=0)
    t = np.linspace(0, 2 * np.pi, 400)
    az, el = np.radians(-60), np.radians(38)
    view = np.array([np.cos(el) * np.cos(az), np.cos(el) * np.sin(az), np.sin(el)])
    for a in (30, 45, 60, 75, 90):
        r = np.radians(a)
        P = 1.006 * np.array([np.sin(r) * np.cos(t), np.sin(r) * np.sin(t), np.full_like(t, np.cos(r))])
        P[:, view @ P < 0] = np.nan
        ax.plot(*P, color=BG, lw=1.4, zorder=10)
        i = np.flatnonzero(R["degrees"] == a)[0]
        b = az
        if a == 90:
            continue
        r -= np.radians(3.5 if a >= 60 else 0)
        ax.text(*(1.045 * np.array([np.sin(r) * np.cos(b), np.sin(r) * np.sin(b), np.cos(r)])),
                f"{a}°: {y[i]:.2g}%", color=BG if a > 40 else INK, fontsize=13, ha="center", va="bottom" if a < 60 else "center", zorder=20, clip_on=False)
    fig.text(.44, .055, f"rim, 90°: {y[-1]:.2g}%", color=INK, fontsize=13, ha="center")
    ax.view_init(38, -60)
    ax.set_box_aspect((2, 2, 1), zoom=1.25)
    ax.set_axis_off()
    cb = fig.colorbar(ScalarMappable(norm, SEQ), cax=fig.add_axes([.9, .22, .018, .5]))
    cb.set_label("largest saving inside this circle, % of 2π")
    cb.outline.set_visible(False)
    fig.text(.04, .94, "Where could a counterexample save area?", fontsize=20)
    fig.text(.04, .90, "Replace the part of the hemisphere inside a circle by a surface of any genus, without shortcuts.\n"
             "Colour and labels bound the saving. Only changes near the rim can save much.", color=DIM, va="top")
    save(fig, "00_hemisphere.png")


if __name__ == "__main__":
    hemisphere()
    shares()
    savings()
