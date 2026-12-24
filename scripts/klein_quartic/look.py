"""Shared look of the Klein quartic figures: the style of ../finsler plus an eight-hue palette."""
import importlib.util
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
_spec = importlib.util.spec_from_file_location("finsler_style", ROOT / "scripts/finsler/style.py")
_style = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(_style)

SURFACE, INK, INK2, GRID, AXIS = (getattr(_style, n) for n in
                                  ("SURFACE", "INK", "INK2", "GRID", "AXIS"))
BLUE, ORANGE, AQUA, YELLOW = (getattr(_style, n) for n in ("BLUE", "ORANGE", "AQUA", "YELLOW"))
MAGENTA, GREEN, VIOLET, RED = "#ee7fac", "#008a17", "#6a4ce2", "#ec4647"
HUES = [BLUE, ORANGE, AQUA, YELLOW, MAGENTA, GREEN, VIOLET, RED]
SEQ, RAMP, plt = _style.SEQ, _style.RAMP, _style.plt
heading, footer = _style.heading, _style.footer
RES = ROOT / "results" / "klein_quartic"
FIG = ROOT / "visualizations" / "klein_quartic"
DPI = 300


def rgb(h):
    return tuple(int(h[i:i + 2], 16) / 255 for i in (1, 3, 5))


def save(fig, name, dpi=DPI):
    FIG.mkdir(parents=True, exist_ok=True)
    fig.savefig(FIG / f"{name}.png", dpi=dpi)
    plt.close(fig)
    print("wrote", (FIG / f"{name}.png").relative_to(ROOT), flush=True)
