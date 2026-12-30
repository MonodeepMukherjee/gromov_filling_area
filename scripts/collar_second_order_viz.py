#!/usr/bin/env python3
"""Figure for results/collar_area (run scripts/collar_second_order.py first)."""
import json
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt  # noqa: E402
import numpy as np  # noqa: E402

from collar_second_order import OUT as RES, forms  # noqa: E402

VIS = Path(__file__).resolve().parents[1] / "visualizations" / "collar_area"
BLUE, ORANGE, GREY = "#257de0", "#f47230", "#666666"
plt.rcParams.update({"font.size": 11, "axes.spines.top": False, "axes.spines.right": False,
                     "axes.edgecolor": "#b0b0b0", "axes.labelcolor": GREY, "xtick.color": GREY,
                     "ytick.color": GREY, "axes.titlesize": 12, "axes.titlelocation": "left",
                     "axes.grid": True, "grid.color": "#ececec", "axes.axisbelow": True})


def main():
    rows = json.loads((RES / "second_order.json").read_text())["rows"]
    fig, ax = plt.subplots(1, 2, figsize=(12, 4.6))
    b = np.geomspace(0.03, 1.2, 30)
    v = np.array([[q[0, 0] for q in forms(x, 4)[1:]] for x in b])
    ax[0].loglog(b, v[:, 1], color=BLUE, lw=2)
    ax[0].loglog(b, v[:, 0], color=ORANGE, lw=2)
    ax[0].text(0.045, 1.6e-2, "gain from bending the path", rotation=0, fontsize=10, ha="left")
    ax[0].text(0.27, 1.2e-6, "loss from averaging\nover rotations", fontsize=10)
    ax[0].set(xlabel=r"depth $\beta$ reached by the path", ylabel=r"change of mean length / $\epsilon^2$",
              title="Bump with 4 waves: bending wins near the rim", ylim=(1e-8, 3))
    ms = (4, 6, 8, 12, 16, 20)
    for m, c in zip(ms, plt.cm.Blues(np.linspace(0.45, 1, len(ms)))):
        q = [(w["r"], w["lowest"] * w["r"] ** 2) for w in rows if w["m"] == m]
        ax[1].semilogy(*zip(*q), "-o", color=c, lw=2, ms=6, mec="white")
        ax[1].text(1.48, q[-1][1], f"{m} waves", va="center", fontsize=10)
    ax[1].set(xlabel="collar depth r", ylabel=r"least extra area $\times\, r^2$ (relative)", xlim=(0, 1.7),
              title="Second-order cost is positive in every case tested")
    fig.tight_layout()
    VIS.mkdir(parents=True, exist_ok=True)
    fig.savefig(VIS / "01_second_order.png", dpi=200, bbox_inches="tight", facecolor="white")


if __name__ == "__main__":
    main()
