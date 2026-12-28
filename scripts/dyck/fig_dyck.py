"""Figure for the Dyck attack: exact round-hole cost at the order-8 centre, and a position map.

    python3 fig_dyck.py     reads results/dyck/dyck_attack.json
"""
import json
import math
import sys
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt  # noqa: E402
import numpy as np  # noqa: E402

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
DATA = json.loads((ROOT / "results/dyck/dyck_attack.json").read_text())
FIG = ROOT / "visualizations" / "dyck"
INK, PAPER = "#1d1b2f", "#fbf8f1"


def main():
    FIG.mkdir(parents=True, exist_ok=True)
    r = np.array([x["r"] for x in DATA["scan"]])
    c = np.array([x["cost"] for x in DATA["scan"]])
    ok = np.isfinite(c)
    fig, ax = plt.subplots(figsize=(10, 6), facecolor=PAPER)
    ax.set_facecolor(PAPER)
    ax.fill_between(r[ok], 0, c[ok], color="#e76f51", alpha=.14, lw=0)
    ax.plot(r[ok], c[ok], color="#2b6cb0", lw=3.2, marker="o", ms=5,
            label="exact cost of the round hole at the order-8 point")
    ax.axhline(1, color="#2a9d8f", lw=2.6, ls="--")
    ax.text(1.75, 1.1, "hemisphere = 1", color="#2a9d8f", ha="right", fontsize=11, fontweight="bold")
    ax.set(xlim=(.05, 1.85), ylim=(0, 12), xlabel="hyperbolic radius r of the round hole",
           ylabel="area ÷ 2π (hemisphere = 1)",
           title="Dyck's genus 3 surface (Fermat quartic): round holes at the Z/8 point cost ≥ 3.5")
    ax.grid(color=INK, alpha=.07)
    ax.legend(loc="upper right", frameon=False, fontsize=11)
    for s in ("top", "right"):
        ax.spines[s].set_visible(False)
    fig.tight_layout()
    fig.savefig(FIG / "01_dyck_cost_by_radius.png", dpi=160, facecolor=PAPER)
    plt.close(fig)
    print("wrote", FIG / "01_dyck_cost_by_radius.png")


if __name__ == "__main__":
    main()
