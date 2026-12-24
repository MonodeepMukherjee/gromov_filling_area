"""Shared look of the Finsler-area figures: a night surface, Inter, vivid colours.

The four series colours pass the lightness, chroma, contrast and colour-blindness checks against
this surface, for all pairs (worst simulated difference 8.7, worst normal-vision one 19.6).
Colour follows the entity: every figure uses the same colour for the same notion of area.
"""

from __future__ import annotations

from pathlib import Path

import matplotlib

matplotlib.use("Agg")
import matplotlib.font_manager as fm  # noqa: E402
import matplotlib.patheffects as pe  # noqa: E402
import matplotlib.pyplot as plt  # noqa: E402
import numpy as np  # noqa: E402
from matplotlib.colors import LinearSegmentedColormap  # noqa: E402

ROOT = Path(__file__).resolve().parents[2]
RES = ROOT / "results" / "finsler_areas"
FIG = ROOT / "visualizations" / "finsler_areas"

SURFACE, PANEL = "#0b1020", "#131a30"
INK, INK2 = "#f2f5ff", "#a3aec8"
GRID, AXIS = "#1f2944", "#3a4668"
HOLMES, BUSEMANN, MASS, RIEMANN = "#3b9cff", "#fb6414", "#00b593", "#e64bd2"
# semantic heat for "how expensive is it here"; always drawn with its scale
HEAT = LinearSegmentedColormap.from_list(
    "heat", ["#0f1530", "#2a1a5e", "#6a1b8a", "#b8257f", "#ee4b52", "#ff8a2a", "#ffd04a", "#fff8c9"])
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
    "lines.solid_joinstyle": "round",
})


def heading(fig, title, subtitle, x=0.05, top=0.955, gap=0.058, size=21):
    fig.text(x, top, title, fontsize=size, fontweight="semibold", va="top", ha="left")
    fig.text(x, top - gap, subtitle, fontsize=13, color=INK2, va="top", ha="left",
             linespacing=1.5)


def footer(fig, text, x=0.05, y=0.028):
    fig.text(x, y, text, fontsize=9.5, color=INK2, va="bottom", ha="left", linespacing=1.45)


def ring(width=3.0, color=SURFACE):
    """A halo in the surface colour, for text or lines that cross other marks."""
    return [pe.withStroke(linewidth=width, foreground=color)]


def oklch(L, C, h):
    """OKLCH (hue in turns, arrays allowed) to clipped sRGB."""
    h = 2 * np.pi * np.asarray(h, float)
    L, a, b = np.broadcast_arrays(np.asarray(L, float), C * np.cos(h), C * np.sin(h))
    l_ = (L + 0.3963377774 * a + 0.2158037573 * b) ** 3
    m_ = (L - 0.1055613458 * a - 0.0638541728 * b) ** 3
    s_ = (L - 0.0894841775 * a - 1.2914855480 * b) ** 3
    rgb = np.stack([4.0767416621 * l_ - 3.3077115913 * m_ + 0.2309699292 * s_,
                    -1.2684380046 * l_ + 2.6097574011 * m_ - 0.3413193965 * s_,
                    -0.0041960863 * l_ - 0.7034186147 * m_ + 1.7076147010 * s_], -1)
    rgb = np.clip(rgb, 0, 1)
    return np.where(rgb <= 0.0031308, 12.92 * rgb, 1.055 * rgb ** (1 / 2.4) - 0.055)


def save(fig, name, dpi=DPI):
    FIG.mkdir(parents=True, exist_ok=True)
    out = FIG / f"{name}.png"
    fig.savefig(out, dpi=dpi, pil_kwargs={"optimize": True})
    plt.close(fig)
    print("wrote", out.relative_to(ROOT), f"{out.stat().st_size / 1e6:.1f} MB", flush=True)
