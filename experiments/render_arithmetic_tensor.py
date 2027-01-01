#!/usr/bin/env python3
"""Figures for experiments/arithmetic_tensor_attack.py (reads benchmarks/arithmetic_tensor_*)."""
import json, math
from pathlib import Path
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.colors import LinearSegmentedColormap
from arithmetic_tensor_attack import Forms

ROOT = Path(__file__).resolve().parents[1]
B, OUT = ROOT / "benchmarks", ROOT / "visualizations" / "arithmetic_tensor"
INK, MUTE, GRID, BG = "#0b0b0b", "#52514e", "#e1e0d9", "#fcfcfb"
C = ["#2a78d6", "#1baf7a", "#eda100"]
plt.rcParams.update({"font.size": 11, "text.color": INK, "axes.labelcolor": MUTE,
                     "xtick.color": MUTE, "ytick.color": MUTE, "axes.edgecolor": GRID,
                     "figure.facecolor": BG, "axes.facecolor": BG, "axes.spines.top": False,
                     "axes.spines.right": False, "axes.axisbelow": True})
load = lambda s: json.loads((B / f"arithmetic_tensor_{s}.json").read_text())
cyc = load("cyclotomic")
ZETA = cyc["limit"]


def bounds():
    fig, ax = plt.subplots(figsize=(10, 6.2), dpi=180)
    r = [x for x in cyc["rows"] if x["n"] <= 12]
    ax.plot([x["n"] for x in r], [x["bound"] for x in r], "-o", color=C[0], lw=2, ms=6,
            label="degree 1 (exact, cyclotomic)")
    for D, col in ((3, C[1]), (5, C[2])):
        d = [load(f"schur_n{n}_d{D}") for n in ((3, 4, 5, 6) if D == 3 else (3, 4))]
        ax.plot([x["n"] for x in d], [x["rate"] for x in d], ":", color=col, lw=2)
        ax.plot([x["n"] for x in d], [x["rate"] for x in d], "o", mfc=BG, mec=col, mew=2, ms=8,
                label=f"degree {D}, numerical only")
        v = [x for x in d if "verified" in x]
        ax.plot([x["n"] for x in v], [x["verified"] for x in v], "D", color=col, ms=9, mec=BG,
                label=f"degree {D}, comass bounded by branch and bound")
    for y, t in ((2 * math.pi, "2π, conjectured"), (6.0289, "6.0289, best bound here (n = 21)"),
                 (ZETA, "14ζ(3)/π, ceiling of degree 1 for every n")):
        ax.axhline(y, color=MUTE, lw=1, ls="--")
        ax.text(12.1, y + .015, t, ha="right", va="bottom", color=MUTE, fontsize=10)
    ax.set(xlabel="number of anchor pairs n", ylabel="lower bound for the filling area",
           ylim=(4.85, 6.42), xticks=range(2, 13))
    ax.grid(axis="y", color=GRID, lw=.8)
    ax.legend(frameon=False, loc="center right", bbox_to_anchor=(1, .645), fontsize=9.5)
    ax.set_title("Polynomial tensors pass the constant-coefficient ceiling with four anchors",
                 loc="left", color=INK, fontsize=13)
    fig.tight_layout(); fig.savefig(OUT / "01_bounds.png"); plt.close(fig)


def galois():
    fig, ax = plt.subplots(figsize=(10, 6), dpi=180)
    for x in cyc["rows"]:
        c = x["conjugates"]
        ax.plot([x["n"]] * len(c), c, "o", color="#a9a79f", ms=5, mec=BG, mew=.6,
                label="other Galois conjugates" if x["n"] == 3 else None)
    ax.plot([x["n"] for x in cyc["rows"]], [x["bound"] for x in cyc["rows"]], "o", color=C[0],
            ms=8, mec=BG, label="the bound: the largest conjugate")
    for x in cyc["rows"]:
        ax.text(x["n"], 5.75, x["degree"], ha="center", color=MUTE, fontsize=9)
    ax.text(1.2, 6.25, "degree over Q", color=MUTE, fontsize=9)
    ax.annotate("29π²/54", (6, 5.3), (6, 4.45), ha="center", color=INK, fontsize=10)
    ax.annotate("π²/2", (2, 4.93), (2, 4.2), ha="center", color=INK, fontsize=10)
    ax.set(xlabel="number of anchor pairs n", ylabel="π² × conjugate", ylim=(-6, 6.7),
           xticks=range(2, 25, 2))
    ax.grid(axis="y", color=GRID, lw=.8)
    ax.legend(frameon=False, loc="center", ncols=2, fontsize=10)
    ax.set_title("Degree 1 bounds are π² × algebraic numbers; for n ≤ 24, only n = 2 and 6 are rational",
                 loc="left", color=INK, fontsize=12.5)
    fig.tight_layout(); fig.savefig(OUT / "02_galois_conjugates.png"); plt.close(fig)


def density():
    cmap = LinearSegmentedColormap.from_list("b", ["#f3f7fd", "#9ec5f4", "#2a78d6", "#0d366b"])
    fig, axs = plt.subplots(1, 4, figsize=(15, 4.6), dpi=180, layout="constrained")
    t = np.linspace(0, 2 * np.pi, 721)
    r = np.linspace(.002, np.pi / 2 - .002, 300)
    R, T = np.meshgrid(r, t, indexing="ij")
    for ax, (n, D) in zip(axs, ((3, 1), (3, 3), (3, 5), (4, 3))):
        d = load(f"schur_n{n}_d{D}")
        F = Forms(n, D)
        c = np.array(d["coefficients"])
        com = (F.V @ c) / d["rate"]
        q = T[..., None] - np.pi * np.arange(n) / n
        z = np.sin(R)[..., None] * np.cos(q)
        g = 1 / np.sqrt(1 - z * z)
        fr = np.cos(R)[..., None] * np.cos(q) * g
        ft = -np.sin(q) * g                     # unit-speed angular derivative
        w = F.W(c, np.arcsin(z) * 2 / np.pi)
        den = sum(w[..., p] * (fr[..., i] * ft[..., j] - fr[..., j] * ft[..., i])
                  for p, (i, j) in enumerate(F.pairs)) / com
        print(n, D, "density range", den.min(), den.max())
        im = ax.pcolormesh(R * np.cos(T), R * np.sin(T), den, cmap=cmap, vmin=0, vmax=1,
                           rasterized=True, shading="gouraud")
        ax.set_aspect("equal"); ax.axis("off")
        ax.set_title(f"n = {n}, degree {D}\nfound {d['rate']:.3f} = {d['rate']/2/math.pi:.1%} of 2π",
                     fontsize=11)
    fig.colorbar(im, ax=axs, shrink=.8, label="form / area on the round hemisphere")
    fig.suptitle("Where each form loses area on the hemisphere (dark = no loss)", fontsize=13)
    fig.savefig(OUT / "03_hemisphere_density.png"); plt.close(fig)


if __name__ == "__main__":
    OUT.mkdir(parents=True, exist_ok=True)
    bounds(); galois(); density()
