"""Figures and the 3D model for visualizations/bounded_collapse. Run after scan.py."""
import json
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
import trimesh
from matplotlib.colors import LinearSegmentedColormap, LogNorm
from mpl_toolkits.mplot3d.art3d import Poly3DCollection
from PIL import Image

from neck import cost, neck

ROOT = Path(__file__).resolve().parents[2]
OUT = ROOT / "visualizations/bounded_collapse"
SURF, INK, INK2, GRID = "#ffffff", "#191919", "#666666", "#e7e7e7"
C = ["#257de0", "#f47230", "#00b894"]
# Single hue, light to dark; dark marks the short circles.
SEQ = LinearSegmentedColormap.from_list("b", ["#0e3d7e", "#2370cd", "#84b9f3", "#cce3fd"])
plt.rcParams.update({
    "figure.facecolor": SURF, "axes.facecolor": SURF, "savefig.facecolor": SURF,
    "font.size": 10, "text.color": INK, "axes.labelcolor": INK2, "xtick.color": INK2,
    "ytick.color": INK2, "axes.edgecolor": GRID, "axes.grid": True, "grid.color": GRID,
    "grid.linewidth": 0.7, "axes.spines.top": False, "axes.spines.right": False,
    "axes.axisbelow": True, "lines.linewidth": 2, "axes.titlelocation": "left"})
RHO = 0.3


def sph(p, t):
    return np.array([np.sin(p) * np.cos(t), np.sin(p) * np.sin(t), np.cos(p)])


HANDLES = [(sph(0.8, 0.95), sph(0.8, -0.95)),
           (sph(0.8, np.pi - 0.95), sph(0.8, np.pi + 0.95))]


def dome(n=150):
    """Hemisphere triangles outside the four mouths, coloured by nothing (radius nan)."""
    p = np.linspace(0, np.pi / 2, n)
    t = np.linspace(0, 2 * np.pi, 4 * n + 1)
    P, T = np.meshgrid(p, t, indexing="ij")
    X = np.stack([np.sin(P) * np.cos(T), np.sin(P) * np.sin(T), np.cos(P)], -1)
    a, b, c, d = X[:-1, :-1], X[1:, :-1], X[1:, 1:], X[:-1, 1:]
    tri = np.concatenate([np.stack([a, b, c], 2).reshape(-1, 3, 3),
                          np.stack([a, c, d], 2).reshape(-1, 3, 3)])
    m = tri.mean(1)
    m /= np.linalg.norm(m, axis=1, keepdims=True)
    keep = np.all([m @ c < np.cos(RHO) for pair in HANDLES for c in pair], axis=0)
    return tri[keep]


def tube(c1, c2, a, n=90, k=48):
    """Handle as a tube round an arch. Circle lengths are exact, the axis length is not."""
    kappa, T = neck(RHO, a)
    s = np.linspace(-1, 1, n)
    r = a * np.cosh(kappa * T * s)
    foot = np.cos(RHO)
    u = (s + 1) / 2
    p0, p3 = foot * c1, foot * c2
    p1, p2 = p0 + 1.0 * c1, p3 + 1.0 * c2
    B = [(1 - u) ** 3, 3 * u * (1 - u) ** 2, 3 * u ** 2 * (1 - u), u ** 3]
    axis = sum(b[:, None] * q for b, q in zip(B, (p0, p1, p2, p3)))
    tan = np.gradient(axis, axis=0)
    tan /= np.linalg.norm(tan, axis=1, keepdims=True)
    e2 = np.cross(c1, c2)
    e2 /= np.linalg.norm(e2)
    e1 = np.cross(tan, e2)
    th = np.linspace(0, 2 * np.pi, k + 1)
    X = axis[:, None] + r[:, None, None] * (
        np.cos(th)[None, :, None] * e1[:, None] + np.sin(th)[None, :, None] * e2)
    A, B_, C_, D = X[:-1, :-1], X[1:, :-1], X[1:, 1:], X[:-1, 1:]
    tri = np.concatenate([np.stack([A, B_, C_], 2).reshape(-1, 3, 3),
                          np.stack([A, C_, D], 2).reshape(-1, 3, 3)])
    rr = np.repeat((r[:-1] + r[1:]) / 2, k)
    return tri, np.concatenate([rr, rr])


def surface(a):
    d = dome()
    parts, rad = [d], [np.full(len(d), np.nan)]
    for c1, c2 in HANDLES:
        t, r = tube(c1, c2, a)
        parts.append(t)
        rad.append(r)
    return np.concatenate(parts), np.concatenate(rad)


NORM = LogNorm(2 * np.pi * 0.01, 2 * np.pi * np.sin(RHO))


def colours(rad):
    col = np.tile(np.array([0.90, 0.89, 0.86, 1.0]), (len(rad), 1))
    on = ~np.isnan(rad)
    col[on] = SEQ(NORM(2 * np.pi * rad[on]))
    return col


def draw(ax, a, azim=-60):
    tri, rad = surface(a)
    n = np.cross(tri[:, 1] - tri[:, 0], tri[:, 2] - tri[:, 0])
    n /= np.maximum(np.linalg.norm(n, axis=1, keepdims=True), 1e-12)
    az = np.radians(azim + 25)
    light = np.array([np.cos(az), np.sin(az), 1.1])
    shade = 0.62 + 0.38 * np.abs(n @ (light / np.linalg.norm(light)))
    col = colours(rad)
    col[:, :3] *= shade[:, None]
    ax.add_collection3d(Poly3DCollection(tri, facecolors=col, edgecolors=col, linewidths=0.2))
    t = np.linspace(0, 2 * np.pi, 200)
    ax.plot(np.cos(t), np.sin(t), 0 * t, color=INK, lw=1.6)
    ax.set(xlim=(-0.95, 0.95), ylim=(-0.95, 0.95), zlim=(0.05, 1.45))
    ax.set_box_aspect((1.9, 1.9, 1.4), zoom=1.25)
    ax.view_init(28, azim)
    ax.set_axis_off()


def save(fig, name):
    fig.savefig(OUT / name, dpi=170)
    plt.close(fig)


def fig_collapse():
    fig = plt.figure(figsize=(13, 5.2))
    for i, q in enumerate([0.8, 0.35, 0.06]):
        a = q * np.sin(RHO)
        k, T = neck(RHO, a)
        ax = fig.add_axes([0.01 + 0.31 * i, 0.17, 0.31, 0.68], projection="3d")
        draw(ax, a)
        A = 2 * np.pi + 2 * cost(RHO, a)
        fig.text(0.165 + 0.31 * i, 0.03, "waist %.3f   handle length %.2f\n"
                 "curvature −%.1f   area %.4f × 2π%s" % (2 * np.pi * a, 2 * T, k * k,
                                                      A / (2 * np.pi),
                                                      "\n(has shortcuts)" if A < 2 * np.pi
                                                      else "\n"), ha="center", color=INK2)
    cax = fig.add_axes([0.95, 0.25, 0.012, 0.42])
    fig.colorbar(plt.cm.ScalarMappable(NORM, SEQ), cax=cax)
    cax.set_title("circle\nlength", fontsize=9, color=INK2, loc="center")
    fig.text(0.02, 0.93, "Handles collapse while their curvature stays bounded",
             fontsize=15, weight="bold")
    fig.text(0.02, 0.875, "Genus 2, mouth radius 0.3. As the circles shrink to points the area "
             "rises. Circle lengths are exact; the arches are drawn shorter than they are.",
             color=INK2)
    save(fig, "01_collapse.png")


def fig_cost():
    fig, ax = plt.subplots(figsize=(8.6, 5.2))
    q = np.linspace(0.001, 0.999, 500)
    for rho, c in zip((0.35, 0.5, 0.65), C):
        ax.plot(q, cost(rho, q * np.sin(rho)), color=c, label="mouth radius %.2f" % rho)
        ax.plot(q, -4 * np.pi * (q * np.sin(rho)) ** 2, color=c, lw=1.3, ls=(0, (4, 3)))
        b = np.sqrt(1 - np.cos(rho)) / np.sin(rho)
        ax.plot([b], [0], "o", color=c, ms=8, mec=SURF, mew=2, zorder=5)
    ax.plot([], [], color=INK2, lw=1.3, ls=(0, (4, 3)), label="surgery floor −ℓ²/π")
    ax.axhline(0, color=INK2, lw=1)
    ax.annotate("break-even, just above 1/√2", (0.735, 0), (0.80, 1.5), color=INK2,
                arrowprops=dict(arrowstyle="-", color=INK2, lw=0.8))
    ax.set(xlim=(0, 1), xlabel="waist radius / mouth circle radius",
           ylabel="area change per handle")
    ax.set_title("Thin handles always cost area", fontsize=14, weight="bold", pad=12)
    ax.legend(frameon=False, loc="lower left", labelcolor=INK)
    fig.tight_layout()
    save(fig, "02_handle_cost.png")


def fig_scan():
    rows = json.loads((ROOT / "results/bounded_collapse/scan.json").read_text())
    best = {}
    for w in rows:
        key = (w["rho"], w["q"])
        if key not in best or w["shortcut"] < best[key]["shortcut"]:
            best[key] = w
    fig, ax = plt.subplots(figsize=(8.6, 5.4))
    ax.fill_between([-6, 0], -5, 0, color=C[1], alpha=0.12, lw=0)
    ax.text(-5.8, -4.8, "would beat the hemisphere:\nsaves area, no shortcut found\n(empty)",
            color=INK, va="bottom")
    for rho, c in zip((0.35, 0.5, 0.65), C):
        w = sorted((v for v in best.values() if v["rho"] == rho), key=lambda v: v["q"])
        ax.plot([v["cost"] / rho ** 2 for v in w], [v["shortcut"] / rho for v in w], "o-",
                color=c, ms=8, mec=SURF, mew=1.5, label="mouth radius %.2f" % rho)
    ax.axhline(0, color=INK2, lw=1)
    ax.axvline(0, color=INK2, lw=1)
    ax.set(xlim=(-6, 8), ylim=(-5, 3.2), xlabel="area change / mouth radius²",
           ylabel="worst shortcut found / mouth radius")
    ax.set_title("Every handle that saves area opens a shortcut", fontsize=14, weight="bold",
                 pad=12)
    ax.legend(frameon=False, loc="upper right", labelcolor=INK)
    fig.tight_layout()
    save(fig, "03_shortcuts.png")


def fig_price():
    fig, ax = plt.subplots(figsize=(8.6, 5.2))
    lam = np.geomspace(0.5, 60, 400)
    for g, c in zip((1, 2, 3), C):
        ax.plot(lam, (2 * g - 1) / lam, color=c, label="genus %d" % g)
        ax.plot([2 * g - 1], [1], "o", color=c, ms=8, mec=SURF, mew=2, zorder=5)
    ax.axhline(1, color=INK2, lw=1)
    ax.text(58, 1.04, "hemisphere", color=INK2, ha="right")
    ax.axhline(np.pi / 4, color=INK2, lw=1, ls=(0, (4, 3)))
    ax.text(58, np.pi / 4 - 0.02, "π²/2, true for every filling", color=INK2, ha="right", va="top")
    ax.set(xscale="log", xlim=(0.5, 60), ylim=(0, 3),
           xlabel="λ, where curvature ≥ −λ (log scale)", ylabel="area bound / 2π")
    ax.set_xticks([0.5, 1, 3, 5, 10, 30, 60], ["0.5", "1", "3", "5", "10", "30", "60"])
    ax.minorticks_off()
    ax.set_title("Genus needs negative curvature, and mild curvature needs area", fontsize=14,
                 weight="bold", pad=12)
    ax.legend(frameon=False, title="geodesic boundary", labelcolor=INK)
    fig.tight_layout()
    save(fig, "04_curvature_price.png")


def fig_loops():
    fig, ax = plt.subplots(figsize=(8.6, 5.2))
    lam = np.geomspace(1, 1000, 500)
    for share, c in zip((0.05, 0.01, 0.001), C):
        d = 2 * np.pi * share
        ax.plot(lam, np.sqrt(np.minimum(3 * np.pi ** 2 / lam, np.pi * d)), color=c,
                label="%g%% below the least area of lower genus" % (100 * share))
    ax.set(xscale="log", yscale="log", xlim=(1, 1000), ylim=(0.02, 2),
           xlabel="Λ, where curvature ≤ Λ (log scale)", ylabel="least loop length (log scale)")
    ax.set_yticks([0.02, 0.05, 0.1, 0.2, 0.5, 1, 2], ["0.02", "0.05", "0.1", "0.2", "0.5", "1", "2"])
    ax.minorticks_off()
    ax.set_title("A near-minimal counterexample has no short geodesic loops", fontsize=14,
                 weight="bold", pad=12)
    ax.legend(frameon=False, loc="lower left", labelcolor=INK, title="area")
    fig.tight_layout()
    save(fig, "05_loop_floor.png")


def film_and_model():
    frames = []
    qs = np.geomspace(0.9, 0.05, 18)
    for i, q in enumerate(np.concatenate([qs, qs[::-1]])):
        a = q * np.sin(RHO)
        fig = plt.figure(figsize=(5.6, 4.4), dpi=100)
        draw(fig.add_axes([0, 0, 1, 0.92], projection="3d"), a, azim=-60 + 5 * i)
        fig.text(0.04, 0.92, "waist %.3f    area %.3f × 2π" % (
            2 * np.pi * a, 1 + cost(RHO, a) / np.pi), fontsize=12)
        fig.canvas.draw()
        frames.append(Image.fromarray(np.asarray(fig.canvas.buffer_rgba())[..., :3]))
        plt.close(fig)
    frames[0].save(OUT / "06_collapse.webp", save_all=True, append_images=frames[1:],
                   duration=110, loop=0, quality=70)
    tri, rad = surface(0.2 * np.sin(RHO))
    m = trimesh.Trimesh(tri.reshape(-1, 3), np.arange(3 * len(tri)).reshape(-1, 3), process=False)
    m.visual.vertex_colors = np.repeat((colours(rad) * 255).astype(np.uint8), 3, axis=0)
    m.merge_vertices()
    m.export(OUT / "genus2_collapsing.glb")


if __name__ == "__main__":
    import sys
    jobs = dict(collapse=fig_collapse, cost=fig_cost, scan=fig_scan, price=fig_price,
                loops=fig_loops, film=film_and_model)
    for name in sys.argv[1:] or jobs:
        jobs[name]()
