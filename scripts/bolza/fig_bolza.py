"""Figures for the Bolza attack: bound ladder, cost over hole positions, and the octagon gluing.

    python3 fig_bolza.py     reads results/bolza/bolza_attack.json, writes visualizations/bolza/*.png
"""
import json
import math
import sys
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt  # noqa: E402
import numpy as np  # noqa: E402
from matplotlib.patches import Polygon  # noqa: E402

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import octagon as oc  # noqa: E402

PI = math.pi
DATA = json.loads((oc.ROOT / "results/bolza/bolza_attack.json").read_text())
FIG = oc.ROOT / "visualizations" / "bolza"
INK, PAPER = "#1d1b2f", "#fbf8f1"
PAIR = ["#e63946", "#f4a261", "#2a9d8f", "#7b2cbf"]     # one hue per pair of glued sides
BG = {"lower": "#e76f51", "upper": "#2b6cb0", "hemi": "#2a9d8f"}


def ladder():
    rows = [r for r in DATA["scan"] if r["lower"] is not None]
    r = np.array([x["r"] for x in rows])
    lo = np.array([x["lower"] for x in rows]) / (2 * PI)
    up = np.array([x["upper"] for x in DATA["scan"]])
    ru = np.array([x["r"] for x in DATA["scan"]])
    fig, ax = plt.subplots(figsize=(10, 6), facecolor=PAPER)
    ax.set_facecolor(PAPER)
    rs = DATA["r_star_excluded_from_centre"]
    ax.axvspan(rs, 1.6, color=BG["lower"], alpha=.10, lw=0)
    ax.text(rs + .02, .22, "handle bound: holes with r ≥ %.3f\ncannot carry a filling below 2π" % rs,
            color="#9c3d22", fontsize=11, va="bottom")
    ax.fill_between(r, 0, lo, color=BG["lower"], alpha=.18, lw=0)
    ax.plot(r, lo, color=BG["lower"], lw=3, label="lower bound: first-mode handle inequality")
    m = np.isfinite(up) & (up < 60)
    ax.plot(ru[m], up[m], color=BG["upper"], lw=3, marker="o", ms=5,
            label="upper bound: exact cost of the scaled round-hole metric")
    ax.axhline(1, color=BG["hemi"], lw=2.6, ls="--")
    ax.text(1.58, 1.08, "hemisphere = 1", color=BG["hemi"], ha="right", fontsize=11,
            fontweight="bold")
    ax.axvline(rs, color="#9c3d22", lw=1.2, ls=":")
    ax.set(xlim=(.05, 1.6), ylim=(0, 9.5), xlabel="hyperbolic radius r of the round hole",
           ylabel="area ÷ 2π  (cost, hemisphere = 1)",
           title="Genus 2 Bolza filling: round hole at the Weierstrass centre")
    ax.grid(color=INK, alpha=.07)
    ax.legend(loc="upper left", frameon=False, fontsize=10.5)
    for s in ("top", "right"):
        ax.spines[s].set_visible(False)
    fig.tight_layout()
    fig.savefig(FIG / "01_bound_ladder.png", dpi=160, facecolor=PAPER)
    plt.close(fig)


def positions():
    g = DATA["grid"]
    x, y, c = np.array(g["pts_re"]), np.array(g["pts_im"]), np.array(g["cost"])
    fig, ax = plt.subplots(figsize=(9.2, 8), facecolor=PAPER)
    ax.set_facecolor(PAPER)
    t = np.linspace(0, 2 * PI, 400)
    rc = math.tanh(oc.RC / 2)
    ax.plot(rc * np.cos(t), rc * np.sin(t), color=INK, lw=.8, alpha=.3)
    sc = ax.scatter(x, y, c=c, cmap="plasma", vmin=c.min(), vmax=c.max(), s=70,
                    edgecolor=INK, lw=.2)
    b = int(np.argmin(c))
    ax.scatter(x[b], y[b], s=260, facecolor="none", edgecolor="#00b4d8", lw=2.4)
    ax.scatter([0], [0], marker="*", s=240, color="#ffd166", edgecolor=INK, zorder=5)
    cb = fig.colorbar(sc, ax=ax, shrink=.78, pad=.02)
    cb.set_label("cost of the best round hole here (hemisphere = 1)")
    ax.set(aspect="equal", xlim=(-.02, .92), ylim=(-.02, .92), xticks=[], yticks=[],
           title="Best round hole at each point of one eighth of the Bolza octagon")
    ax.text(.02, .90, f"min cost {c.min():.2f} at r = {DATA['positions']['hole_radius']:.2f} (cyan ring)\n"
            f"star: the centre, cost {c[-1]:.2f}", color=INK, fontsize=11, va="top")
    fig.tight_layout()
    fig.savefig(FIG / "02_cost_over_positions.png", dpi=160, facecolor=PAPER)
    plt.close(fig)


def gluing():
    fig, ax = plt.subplots(figsize=(8.6, 8.6), facecolor=PAPER)
    ax.set_facecolor(PAPER)
    v = [np.exp(1j * (k * PI / 4 + PI / 8)) for k in range(8)]
    p = oc.GLUE["bolza"]
    for s in range(8):
        a, b = v[s], v[(s + 1) % 8]
        ax.plot([a.real, b.real], [a.imag, b.imag], color=PAIR[(min(s, p[s]) // 1) % 4],
                lw=11, solid_capstyle="round", zorder=3)
        mid = (a + b) / 2 * 1.14
        ax.text(mid.real, mid.imag, str(s), ha="center", va="center", fontsize=13,
                fontweight="bold", color=INK, zorder=5)
    ax.add_patch(Polygon(np.c_[np.real(v), np.imag(v)], closed=True, fc="#ffffff", alpha=.5,
                         ec="none", zorder=1))
    ax.scatter([0], [0], marker="*", s=300, color="#ffd166", edgecolor=INK, zorder=6)
    ax.text(0, -.2, "centre: a Weierstrass point", ha="center", color=INK, fontsize=11)
    for k in range(4):
        ax.plot([], [], color=PAIR[k], lw=8, label=f"sides {k} ↔ {k + 4}")
    ax.set(aspect="equal", xlim=(-1.25, 1.25), ylim=(-1.3, 1.25), xticks=[], yticks=[])
    ax.set_title("Bolza surface: regular octagon, side s glued to side s + 4",
                 fontsize=13, color=INK)
    ax.legend(loc="lower center", ncol=2, frameon=False, bbox_to_anchor=(.5, -.08))
    for s in ("top", "right", "left", "bottom"):
        ax.spines[s].set_visible(False)
    fig.tight_layout()
    fig.savefig(FIG / "03_bolza_octagon.png", dpi=160, facecolor=PAPER)
    plt.close(fig)


if __name__ == "__main__":
    FIG.mkdir(parents=True, exist_ok=True)
    ladder()
    positions()
    gluing()
    print("wrote", sorted(p.name for p in FIG.glob("*.png")))
