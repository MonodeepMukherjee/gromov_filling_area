#!/usr/bin/env python3
"""Figures for visualizations/throats, from results/throats/*.json and closed formulas."""
import json
import pathlib
import sys

import matplotlib
import numpy as np

matplotlib.use("Agg")
import matplotlib.pyplot as plt  # noqa: E402
from matplotlib.colors import LinearSegmentedColormap, TwoSlopeNorm  # noqa: E402

sys.path.insert(0, str(pathlib.Path(__file__).parent))
import t02_concentrated_handles as t02  # noqa: E402

ROOT = pathlib.Path(__file__).resolve().parents[2]
RES, OUT = ROOT / "results/throats", ROOT / "visualizations/throats"
BLUE, ORANGE, AQUA, RED = "#257de0", "#f47230", "#00b894", "#ec4647"
INK, SOFT, GRID = "#191919", "#666666", "#e4e4e4"
TWO_PI = 2 * np.pi
KNOWN = 5.91708 / TWO_PI      # visualizations/directions, every genus
plt.rcParams.update({"font.size": 10, "axes.edgecolor": SOFT, "axes.labelcolor": INK,
                     "xtick.color": SOFT, "ytick.color": SOFT, "axes.spines.top": False,
                     "axes.spines.right": False, "axes.grid": True, "grid.color": GRID,
                     "grid.linewidth": 0.7, "axes.axisbelow": True, "lines.linewidth": 2,
                     "axes.titlelocation": "left", "axes.titlesize": 11})


def load(name):
    return json.loads((RES / name).read_text())


def save(fig, name):
    fig.savefig(OUT / name, dpi=170, facecolor="white", bbox_inches="tight")
    plt.close(fig)


def collar_modulus(ell):
    """Modulus of the standard collar of a closed hyperbolic geodesic of length ell."""
    return 2 / ell * np.arctan(1 / np.sinh(ell / 2))


def fig_bound():
    fig, ax = plt.subplots(1, 2, figsize=(11, 4.2), sharey=True)
    m = np.linspace(0, 2, 400)
    ax[0].plot(m, 100 * -np.expm1(-2 * np.pi * m), color=ORANGE,
               label="cap a throat: $1-e^{-2\\pi m}$")
    ax[0].plot(m, 100 * -np.expm1(-np.pi * m), color=BLUE,
               label="cut a handle: $1-e^{-\\pi m}$")
    ax[0].legend(frameon=False, loc="lower right")
    ax[0].set(xlabel="modulus m of the collars (height / circumference)", xlim=(0, 2),
              ylabel="certified area, % of 2π", ylim=(0, 104),
              title="Longer collars force the area up to 2π")
    ell = np.linspace(0.02, 4, 400)
    y = 100 * -np.expm1(-np.pi * collar_modulus(ell))
    ax[1].plot(ell, y, color=BLUE)
    ax[1].set(xlabel="hyperbolic length ℓ of the g−1 pinched curves", xlim=(0, 4),
              title="The same bound on Teichmüller space")
    ax[1].annotate("ℓ = 1: 99.89%", (1, 99.89), (0.15, 80), color=INK,
                   arrowprops=dict(arrowstyle="-", color=SOFT))
    ax[1].annotate("ℓ = 1.748: passes\nthe general bound", (1.7477, 94.17), (2.35, 80),
                   color=INK, arrowprops=dict(arrowstyle="-", color=SOFT))
    for a in ax:
        a.axhline(100 * KNOWN, color=SOFT, lw=1, ls=(0, (4, 3)))
    ax[1].text(0.08, 18, "dashed: 94.17%, this repository's\nbound for any surface", color=SOFT,
               va="top", fontsize=8.5)
    save(fig, "01_pinching_bound.png")


def fig_profile():
    data = load("collar_profile.json")
    fig, ax = plt.subplots(1, 2, figsize=(11, 4.2))
    m = np.linspace(0.05, 1.05, 200)
    ax[0].semilogy(m, np.expm1(np.pi * m), color=BLUE, label="handle: $e^{\\pi m}-1$")
    ax[0].semilogy(m, np.expm1(2 * np.pi * m), color=ORANGE, label="throat: $e^{2\\pi m}-1$")
    ms = [d["modulus"] for d in data]
    ax[0].semilogy(ms, [d["handle_lp"] for d in data], "o", ms=8, mfc="white", mec=BLUE, mew=2,
                   label="linear program")
    ax[0].semilogy(ms, [d["throat_lp"] for d in data], "o", ms=8, mfc="white", mec=ORANGE,
                   mew=2)
    ax[0].legend(frameon=False)
    ax[0].set(xlabel="modulus m", ylabel="least collar area / cheapest cut",
              title="A collar that resists cutting is exponentially large")
    d = data[3]
    X = np.pi * d["modulus"]
    t = np.linspace(-X, X, len(d["profile"]))
    ax[1].plot(t, np.exp(np.abs(t)) / 2, color=INK, lw=1, label="$\\frac{1}{2}e^{|t|}$ (theory)")
    ax[1].plot(t[::5], d["profile"][::5], "o", ms=6, color=BLUE, label="linear program")
    ax[1].set(xlabel="conformal height t", ylabel="squared length of the level circle",
              ylim=(0, None), title="Worst collar for m = 0.6: two cones of angle π")
    ax[1].legend(frameon=False, loc="upper center")
    save(fig, "02_worst_collar.png")


def whole_surface(s, g, n=200):
    """Mesh of the upper hemisphere with g handles of scale s; Gauss curvature per vertex."""
    feet = [(0.0, 0, 1)] if g == 1 else [
        (np.sin(0.62) * np.cos(a), np.sin(0.62) * np.sin(a), np.cos(0.62))
        for a in 2 * np.pi * np.arange(g) / g + np.pi / 6]
    lim = 1 + 0.35 * s
    ax = np.linspace(-lim, lim, n)
    az = np.linspace(-0.02, 1 + 1.3 * s, n // 2 + 20)
    V, T = t02.mesh((ax, ax, az), feet, s)
    K = t02.gauss(V, feet, s, 1e-3 * s)
    return V, T, K


def fig_surfaces():
    cmap = LinearSegmentedColormap.from_list("div", ["#0f4a96", BLUE, "#efefef", RED, "#8f1d1e"])
    fig = plt.figure(figsize=(12, 4.6))
    table = {r["s"]: r for r in load("concentrated_handles.json")}
    for i, s in enumerate((0.4, 0.2, 0.1)):
        V, T, K = whole_surface(s, 3)
        ax = fig.add_subplot(1, 3, i + 1, projection="3d", computed_zorder=False)
        # Curvature in units of 1/s^2 so the three panels share one scale.
        val = np.clip(K[T].mean(1) * s * s, -8, 8)
        col = cmap(TwoSlopeNorm(0, -8, 8)(val))
        N = np.cross(V[T[:, 1]] - V[T[:, 0]], V[T[:, 2]] - V[T[:, 0]])
        N /= np.linalg.norm(N, axis=1, keepdims=True) + 1e-15
        cen = V[T].mean(1)
        N *= np.sign(np.sum(N * cen, 1, keepdims=True)) if s == 0 else 1
        light = np.array([0.35, -0.5, 0.79])
        shade = 0.72 + 0.28 * np.abs(N @ light)
        col[:, :3] *= shade[:, None]
        p = ax.plot_trisurf(V[:, 0], V[:, 1], V[:, 2], triangles=T, linewidth=0,
                            antialiased=False, shade=False)
        p.set_facecolors(col)
        p.set_edgecolors(col)
        ax.set_box_aspect((1, 1, 0.62), zoom=1.45)
        ax.set(xlim=(-1.1, 1.1), ylim=(-1.1, 1.1), zlim=(0, 1.36))
        ax.view_init(38, -60)
        ax.set_axis_off()
        area = 100 * (1 + 3 * table[s]["extra_area"] / TWO_PI)
        ax.set_title(f"handle radius {s}\narea {area:.1f}% of 2π", loc="center", y=0.98)
    sm = plt.cm.ScalarMappable(TwoSlopeNorm(0, -8, 8), cmap)
    cb = fig.colorbar(sm, ax=fig.axes, orientation="horizontal", fraction=0.045, pad=0.02,
                      aspect=45)
    cb.set_label("Gauss curvature × (handle radius)²", color=INK)
    cb.outline.set_visible(False)
    save(fig, "03_concentrated_curvature.png")


def fig_gauss_bonnet():
    d = load("concentrated_handles.json")
    s = np.array([r["s"] for r in d])
    fig, ax = plt.subplots(1, 2, figsize=(11, 4))
    for g, c in ((1, BLUE), (2, ORANGE), (3, AQUA)):
        ex = 100 * g * np.array([r["extra_area"] for r in d]) / TWO_PI
        ax[0].loglog(s, ex, "o-", color=c, ms=7)
        ax[0].text(s[0] * 1.06, ex[0], f"g = {g}", color=INK, va="center")
        tot = 2 + g * np.array([r["extra_curvature_over_pi"] for r in d])
        ax[1].semilogx(s, tot, "o", color=c, ms=8)
        ax[1].axhline(2 * (1 - 2 * g), color=c, lw=1.2)
        ax[1].text(0.43, 2 * (1 - 2 * g) + 0.3, f"g = {g}: 2π(1−2g) = {2 * (1 - 2 * g)}π",
                   ha="right", color=INK)
    ax[0].set(xlabel="handle radius s", ylabel="area above 2π, %", xlim=(0.02, 0.56),
              title="The extra area vanishes like s²")
    ax[1].set(xlabel="handle radius s", ylabel="total curvature / π", ylim=(-11, 0),
              title="The total curvature does not change")
    for a in ax:
        a.set_xticks([0.025, 0.05, 0.1, 0.2, 0.4], ["0.025", "0.05", "0.1", "0.2", "0.4"])
        a.minorticks_off()
    ax[0].set_yticks([0.1, 1, 10], ["0.1", "1", "10"])
    save(fig, "04_gauss_bonnet.png")


def fig_search():
    d = load("shortcut_search.json")
    sl = d["slice"]
    fig, ax = plt.subplots(1, 2, figsize=(11.5, 4.3))
    Z = 100 * (np.array(sl["area"]) / TWO_PI - 1)
    seq = LinearSegmentedColormap.from_list("seq", ["#cce3fd", "#6aabf1", BLUE, "#0e3d7e"])
    im = ax[0].pcolormesh(sl["sep"], sl["h"], Z, cmap=seq, vmin=0, shading="nearest")
    ax[0].contour(sl["sep"], sl["h"], np.array(sl["delta"]), levels=[1e-3], colors="white",
                  linewidths=2)
    ax[0].text(0.62, 1.55, "no shortcut\nabove this line", color="white", ha="center",
               fontweight="bold")
    ax[0].grid(False)
    ax[0].set(xlabel="distance between the two mouths", ylabel="neck length h",
              title=f"One neck of radius {sl['eps']}: repaired area above 2π, %")
    fig.colorbar(im, ax=ax[0]).outline.set_visible(False)
    runs = [r for r in d["runs"] if r["feasible"]]
    for g, c, mk in ((1, BLUE, "o"), (2, ORANGE, "s"), (3, AQUA, "D")):
        eps = sorted({r["eps"] for r in runs if r["genus"] == g})
        best = [min(r["area"] for r in runs if r["genus"] == g and r["eps"] == e) for e in eps]
        ax[1].plot(eps, 100 * (np.array(best) / TWO_PI - 1), mk + "-", color=c, ms=8,
                   label=f"genus {g}, best found")
        low = [100 * (-g * (TWO_PI * np.sin(e)) ** 2 / np.pi) / TWO_PI for e in eps]
        ax[1].plot(eps, low, mk + "--", color=c, ms=5, lw=1.2, mfc="white")
    ax[1].plot([], [], "--", color=SOFT, lw=1.2, label="proved floor, same genus")
    ax[1].axhline(0, color=INK, lw=1)
    ax[1].text(0.302, 1.2, "hemisphere", ha="right", color=INK)
    ax[1].set(xlabel="mouth radius ε", ylabel="area relative to 2π, %",
              title="Best repaired filling found by the search")
    ax[1].legend(frameon=False, loc="best")
    save(fig, "05_shortcut_search.png")


def main():
    OUT.mkdir(parents=True, exist_ok=True)
    names = sys.argv[1:] or ["bound", "profile", "surfaces", "gauss_bonnet", "search"]
    for n in names:
        globals()[f"fig_{n}"]()
        print("rendered", n)


if __name__ == "__main__":
    main()
