#!/usr/bin/env python3
"""Figure: deficit vs area for thickened ribbon graphs (results/.../thickened.json)."""
import json
import math
import os

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt  # noqa: E402

OUT = "visualizations/ribbon_graph"
GCOL = {0: "#2a6fdb", 1: "#e07b00", 2: "#c2185b", 3: "#2e7d32"}
plt.rcParams.update({"font.size": 11, "axes.spines.top": False,
                     "axes.spines.right": False})


def main():
    recs = json.load(open("results/ribbon_graph/thickened.json"))
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(13, 5), layout="constrained")
    for (g, var) in sorted({(r["genus"], r["variant"]) for r in recs}):
        rr = sorted([r for r in recs if r["genus"] == g and r["variant"] == var],
                    key=lambda r: r["width"])
        ls, mk = ("-", "o") if var == "free" else ("--", "s")
        lab = f"genus {g}" + ("" if var == "free" else " (handles kept)")
        ax1.plot([r["area"] for r in rr], [r["deficit"] / math.pi for r in rr], ls,
                 marker=mk, color=GCOL[g], lw=2, ms=6, label=lab)
        ax2.plot([r["width"] for r in rr], [r["deficit"] / math.pi for r in rr], ls,
                 marker=mk, color=GCOL[g], lw=2, ms=6, label=lab)
    for ax in (ax1, ax2):
        ax.axhline(2 / 3, color="k", ls=":", lw=1)
        ax.set_ylabel("isometry deficit δ / π")
        ax.set_ylim(bottom=0)
    ax1.text(0.02, 2 / 3 + 0.015, "2π/3 (proved at zero width)", fontsize=9)
    ax1.plot([2 * math.pi], [0], "*", color="k", ms=14, label="hemisphere (δ = 0)")
    ax1.set_xlabel("area of thickened surface (boundary length 2π)")
    ax1.set_title("Deficit–area trade-off")
    ax1.legend(frameon=False, fontsize=9)
    ax2.set_xlabel("strip width w (before rescaling)")
    ax2.set_title("Deficit vs width")
    for ext in ("png", "pdf", "svg"):
        fig.savefig(os.path.join(OUT, f"thickened_deficit_area.{ext}"), dpi=600,
                    bbox_inches="tight")


if __name__ == "__main__":
    main()
