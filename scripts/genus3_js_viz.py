#!/usr/bin/env python3
"""High-resolution figures for scripts/genus3_js_conformal.py results."""
import json
import math
import sys

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
from matplotlib.patches import FancyArrowPatch

D = sys.argv[1] if len(sys.argv) > 1 else "results/genus3_js_conformal"
S = json.load(open(f"{D}/summary.json"))
TWO_PI = 2 * math.pi
DPI = 400
plt.rcParams.update({"font.size": 11, "axes.spines.top": False,
                     "axes.spines.right": False})
runs = S["runs"]
disk = S["disk_area"]
g3 = [r for r in runs if r["tag"] != "disk"]


def load(tag):
    z = np.load(f"{D}/{tag}.npz")
    meta = [json.loads(m) for m in z["meta"]]
    return z, meta


# 1. area ratios ------------------------------------------------------------
fig, ax = plt.subplots(figsize=(11, 5.5))
g3s = sorted(g3, key=lambda r: r["area"])
x = np.arange(len(g3s))
VCOL = {1: "#1d4ed8", 2: "#059669", 3: "#7c3aed"}
cols = ["#c2410c" if (r["symmetries"] or 0) > 1 else VCOL[r.get("V", 1)] for r in g3s]
ax.bar(x, [r["area"] / disk for r in g3s], color=cols)
ax.axhline(1, color="k", lw=1.2, ls="--")
ax.text(len(g3s) - 0.5, 1.01, "disk (hemisphere) on same mesh", ha="right", va="bottom")
ax.set_xticks(x, [r["tag"].replace("g3_", "") for r in g3s], rotation=60, ha="right")
ax.set_ylabel("Area(genus 3) / Area(disk)")
ax.set_title("Genus-3 one-boundary fillings: optimal conformal area vs. disk\n"
             "orange = symmetric; blue/green/purple = random, 1/2/3 vertices")
fig.tight_layout()
fig.savefig(f"{D}/fig1_area_ratios.png", dpi=DPI)

# 2. convergence ------------------------------------------------------------
fig, (a1, a2) = plt.subplots(1, 2, figsize=(13, 5))
for r in runs:
    h = r["hist"]
    c = "k" if r["tag"] == "disk" else (
        "#c2410c" if (r["symmetries"] or 0) > 1 else VCOL[r.get("V", 1)])
    a1.plot([q["area"] / TWO_PI for q in h], color=c, lw=1.6 if c == "k" else 0.8)
    a2.semilogy([max(q["worst_rel_violation"], 1e-5) for q in h], color=c, lw=0.8)
a1.set_xlabel("cutting-plane iteration")
a1.set_ylabel("area / 2π (lower bound from relaxation)")
a2.set_xlabel("cutting-plane iteration")
a2.set_ylabel("worst violation / 2π")
a1.set_title("Relaxation area climbs to the filling optimum (black = disk)")
a2.set_title("Distance-constraint violation")
fig.tight_layout()
fig.savefig(f"{D}/fig2_convergence.png", dpi=DPI)


# 3. chord diagram + conformal factor maps for the best run -------------------
def chord(ax, sigma, lengths, title, verts=None):
    m = len(sigma)
    vof = {h: v for v, cyc in enumerate(verts or [range(m)]) for h in cyc}
    th = [math.pi / 2 - 2 * math.pi * (h + 0.5) / m for h in range(m)]
    ax.add_patch(plt.Circle((0, 0), 1, fill=False, lw=1.5))
    es = sorted(h for h in range(m) if h < sigma[h])
    cm = plt.cm.viridis
    for e, a in enumerate(es):
        b = sigma[a]
        p, q = np.array([math.cos(th[a]), math.sin(th[a])]), \
            np.array([math.cos(th[b]), math.sin(th[b])])
        ax.add_patch(FancyArrowPatch(p, q, connectionstyle="arc3,rad=0.25",
                                     arrowstyle="-", lw=1 + 0.35 * lengths[e],
                                     color=cm(e / 6), alpha=0.85))
        mid = (p + q) / 2 * 0.6
        ax.text(*mid, f"L={lengths[e]}", fontsize=8, ha="center")
    for h in range(m):
        ax.text(1.12 * math.cos(th[h]), 1.12 * math.sin(th[h]), str(h), ha="center",
                va="center", fontsize=9, color=["k", "#059669", "#7c3aed"][vof[h] % 3])
    ax.set_xlim(-1.3, 1.3)
    ax.set_ylim(-1.3, 1.3)
    ax.set_aspect("equal")
    ax.axis("off")
    ax.set_title(title)


def panels(tag, fname):
    r = next(q for q in runs if q["tag"] == tag)
    z, meta = load(tag)
    rho = z["rho"]
    dens = rho ** 2  # conformal factor e^{2u}
    fig = plt.figure(figsize=(18, 11))
    gs = fig.add_gridspec(2, 4)
    # vertex disk, polar
    axd = fig.add_subplot(gs[0, 0], projection="polar")
    pts = [(m[1], m[2], dens[i]) for i, m in enumerate(meta) if m and m[0] == "disk" and m[3:4] in ([], [0])]
    K = max(p[0] for p in pts) + 1
    Nt = max(p[1] for p in pts) + 1
    grid = np.zeros((K, Nt))
    for k, t, v in pts:
        grid[k, t] = v
    rr = np.exp(-(2 * math.pi / Nt) * (K - 1 - np.arange(K + 1) + 0.5))
    tt = np.linspace(0, 2 * math.pi, Nt + 1) - math.pi / Nt
    pc = axd.pcolormesh(tt, rr, grid, cmap="magma", shading="flat")
    axd.set_yticks([])
    axd.set_xticks([])
    axd.set_title("vertex disk 0: e^{2u}")
    fig.colorbar(pc, ax=axd, shrink=0.7)
    if r["sigma"]:
        chord(fig.add_subplot(gs[0, 1]), r["sigma"], r["lengths"],
              f"ribbon graph, V={r.get('V', 1)} (labels coloured by vertex)",
              r.get("verts"))
        # strips
        axs = fig.add_subplot(gs[1, :2])
        off = 0
        vmax = dens.max()
        for e in range(len(r["lengths"])):
            pts = [(m[2], m[3], dens[i]) for i, m in enumerate(meta)
                   if m and m[0] == "strip" and m[1] == e]
            if not pts:
                continue
            L = max(p[0] for p in pts) + 1
            Wd = max(p[1] for p in pts) + 1
            g = np.full((Wd, L), np.nan)
            for i, j, v in pts:
                g[j, i] = v
            axs.imshow(g, extent=(0, L, off, off + Wd), origin="lower", cmap="magma",
                       vmin=0, vmax=vmax, aspect="auto", interpolation="nearest")
            axs.text(-0.5, off + Wd / 2, f"edge {e}", ha="right", va="center")
            off += Wd + 1.5
        axs.set_ylim(0, off)
        axs.set_xlim(-4, max(r["lengths"]) + 1)
        axs.set_yticks([])
        axs.set_xlabel("strip coordinate (Jenkins–Strebel horizontal)")
        axs.set_title("strips (cylinders) of the quadratic differential: e^{2u}")
    # distance comparison
    D_ = z["D"]
    src = z["src"]
    nb = D_.shape[1]
    seg = TWO_PI / nb
    ds1 = np.array([[seg * min(abs(i - j), nb - abs(i - j)) for j in range(nb)]
                    for i in src])
    ax3 = fig.add_subplot(gs[0, 2])
    im = ax3.imshow(D_, cmap="viridis", aspect="auto")
    ax3.set_title("d_M(p_i, p_j) on boundary")
    ax3.set_xlabel("boundary index j")
    ax3.set_ylabel("source i")
    fig.colorbar(im, ax=ax3, shrink=0.7)
    ax4 = fig.add_subplot(gs[0, 3])
    im = ax4.imshow((D_ - ds1) / TWO_PI, cmap="RdBu", vmin=-0.05, vmax=0.05,
                    aspect="auto")
    ax4.set_title("(d_M − d_S¹)/2π  (red<0 = violation)")
    fig.colorbar(im, ax=ax4, shrink=0.7)
    ax5 = fig.add_subplot(gs[1, 2:])
    ax5.scatter(ds1.ravel(), D_.ravel(), s=2, alpha=0.3, color="#1d4ed8")
    ax5.plot([0, math.pi], [0, math.pi], "k--", lw=1)
    ax5.set_xlabel("d_S¹ (boundary circle)")
    ax5.set_ylabel("d_M (filling)")
    ax5.set_title("isometric-filling check: points must lie on/above diagonal "
                  "(on = tight constraint)")
    fig.suptitle(f"{tag}: area = {r['area']:.4f} = {r['area'] / TWO_PI:.4f}·2π, "
                 f"ratio to disk = {r['area'] / disk:.4f}", fontsize=15)
    fig.tight_layout()
    fig.savefig(f"{D}/{fname}", dpi=DPI)


panels(S["best"], "fig3_best_genus3.png")
panels("g3_symmetric_eq", "fig4_symmetric_genus3.png")
for V in (2, 3):
    vs = [q for q in g3 if q.get("V") == V]
    if vs:
        panels(min(vs, key=lambda q: q["area"])["tag"], f"fig6_best_V{V}.png")
panels("disk", "fig5_disk_calibration.png")
print("figures written")
