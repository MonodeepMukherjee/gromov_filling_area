"""8K landscape of 2026 lower bounds for Gromov's filling area conjecture.

Sources (all as stated in their abstracts):
  * Briggs & Wells, "A discrete view of Gromov's filling area conjecture",
    arXiv:2602.17859 (2026): every isometric filling of the Riemannian circle of
    length 2*pi has area >= 1.36*pi. Conjectured optimum (hemisphere): 2*pi.
  * This repository's main theorem (REPORT.md): reaches 0.617 of the conjectured
    value in consistent units (conjectured value = 1.0).

Output: visuals/gromov_2026_bounds_8k.png (7680 x 4320 px).
"""

from pathlib import Path

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt  # noqa: E402
import numpy as np  # noqa: E402
from matplotlib.patches import FancyBboxPatch  # noqa: E402

OUT = Path(__file__).resolve().parent.parent / "visuals" / "gromov_2026_bounds_8k.png"

W_PX, H_PX, DPI = 7680, 4320, 100
BG = "#0b0f2a"
HEMI = 1.0  # conjectured optimum, normalised to 1
BOUNDS = [
    ("Briggs–Wells 2026\n(arXiv:2602.17859)", 1.36 / 2.0, "#ff3d7f"),
    ("This repo: main theorem\n(REPORT.md)", 0.617, "#ffb000"),
]


def main() -> None:
    fig = plt.figure(figsize=(W_PX / DPI, H_PX / DPI), dpi=DPI, facecolor=BG)
    ax = fig.add_axes([0.20, 0.12, 0.74, 0.72], facecolor=BG)

    grad = np.linspace(0, 1, 1024)[None, :]
    cmap = plt.get_cmap("plasma")
    ax.imshow(grad, extent=[0, 1.12, -0.6, len(BOUNDS) - 0.4], aspect="auto",
              cmap=cmap, alpha=0.18, origin="lower")

    for i, (label, frac, color) in enumerate(BOUNDS):
        ax.add_patch(FancyBboxPatch((0, i - 0.32), frac, 0.64,
                                    boxstyle="round,pad=0.0,rounding_size=0.06",
                                    facecolor=color, edgecolor="white", lw=6))
        ax.text(frac + 0.015, i, f"{frac:.3f}  ×  2π", va="center", ha="left",
                color="white", fontsize=110, weight="bold")
        ax.text(-0.03, i, label, va="center", ha="right", color="white", fontsize=56, transform=ax.get_yaxis_transform())

    ax.axvline(HEMI, color="#00f5d4", lw=14, ls="--")
    ax.text(HEMI - 0.01, len(BOUNDS) - 0.45, "conjectured optimum: hemisphere = 2π",
            color="#00f5d4", fontsize=72, ha="right", va="bottom", weight="bold")

    ax.set_xlim(0, 1.12)
    ax.set_ylim(-0.6, len(BOUNDS) - 0.4)
    ax.set_yticks([])
    ax.set_xticks(np.arange(0, 1.13, 0.1))
    ax.tick_params(colors="white", labelsize=52, length=18, width=4)
    for spine in ax.spines.values():
        spine.set_visible(False)
    ax.set_xlabel("area of filling as a fraction of the conjectured 2π",
                  color="white", fontsize=64, labelpad=30)

    fig.text(0.06, 0.93, "Gromov's Filling Area Conjecture — 2026 lower bounds",
             color="white", fontsize=120, weight="bold")
    fig.text(0.06, 0.875, "Circle of length 2π · any isometric filling · "
             "gap to the hemisphere",
             color="#ffd6e7", fontsize=66)
    fig.text(0.06, 0.04, "Lower bounds only: the conjecture is open. "
             "Values as stated in the cited sources.",
             color="#9fb3ff", fontsize=50)

    fig.savefig(OUT, dpi=DPI, facecolor=BG)
    print(f"wrote {OUT}")


if __name__ == "__main__":
    main()
