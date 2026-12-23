"""Shared look of the Finsler figures: one light surface, Inter, a validated palette."""

from __future__ import annotations

from pathlib import Path

import matplotlib

matplotlib.use("Agg")
import matplotlib.font_manager as fm  # noqa: E402
import matplotlib.pyplot as plt  # noqa: E402
from matplotlib.colors import LinearSegmentedColormap  # noqa: E402

ROOT = Path(__file__).resolve().parents[2]
RES = ROOT / "results" / "finsler"
FIG = ROOT / "visualizations" / "finsler"

SURFACE, INK, INK2 = "#ffffff", "#191919", "#666666"
GRID, AXIS = "#e7e7e7", "#c2c2c2"
BLUE, ORANGE, AQUA, YELLOW = "#257de0", "#f47230", "#00b894", "#f2a600"
RAMP = ["#ffffff", "#cce3fd", "#b6d5f8", "#9dc8f7", "#84b9f3", "#6aabf1", "#519ced", "#338ced",
        "#257de0", "#2370cd", "#1b64be", "#1757ac", "#0f4a96", "#0e3d7e"]
SEQ = LinearSegmentedColormap.from_list("blues", RAMP[1:])
DPI = 300

for f in Path("/usr/share/fonts/opentype/inter").glob("Inter-*.otf"):
    fm.fontManager.addfont(str(f))
plt.rcParams.update({
    "font.family": ["Inter", "DejaVu Sans"], "font.size": 12, "text.color": INK,
    "axes.edgecolor": AXIS, "axes.labelcolor": INK2, "xtick.color": INK2, "ytick.color": INK2,
    "axes.linewidth": 0.8, "xtick.major.width": 0.8, "ytick.major.width": 0.8,
    "xtick.major.size": 0, "ytick.major.size": 0, "axes.grid": False,
    "figure.facecolor": SURFACE, "axes.facecolor": SURFACE, "savefig.facecolor": SURFACE,
    "mathtext.fontset": "custom", "mathtext.rm": "Inter", "mathtext.it": "Inter:italic",
    "mathtext.bf": "Inter:bold", "mathtext.fallback": "stix", "lines.solid_capstyle": "round",
    "lines.solid_joinstyle": "round", "svg.fonttype": "path",
})


def heading(fig, title, subtitle, x=0.05, top=0.955, gap=0.052):
    fig.text(x, top, title, fontsize=19, fontweight="semibold", va="top", ha="left")
    fig.text(x, top - gap, subtitle, fontsize=12.5, color=INK2, va="top", ha="left",
             linespacing=1.45)


def footer(fig, text, x=0.05, y=0.028):
    fig.text(x, y, text, fontsize=9.5, color=INK2, va="bottom", ha="left", linespacing=1.4)


def save(fig, name, dpi=DPI):
    FIG.mkdir(parents=True, exist_ok=True)
    fig.savefig(FIG / f"{name}.png", dpi=dpi)
    plt.close(fig)
    print("wrote", (FIG / f"{name}.png").relative_to(ROOT), flush=True)
