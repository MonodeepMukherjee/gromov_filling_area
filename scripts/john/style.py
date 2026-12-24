"""Look of the John figures: the shared repository style plus the contact colours."""
from __future__ import annotations

import sys
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "finsler"))
import importlib.util as _u  # noqa: E402

_spec = _u.spec_from_file_location(
    "finsler_style", Path(__file__).resolve().parents[1] / "finsler" / "style.py")
_m = _u.module_from_spec(_spec)
_spec.loader.exec_module(_m)
plt, heading, footer = _m.plt, _m.heading, _m.footer
INK, INK2, GRID, AXIS, SURFACE = _m.INK, _m.INK2, _m.GRID, _m.AXIS, _m.SURFACE
BLUE, ORANGE, AQUA, YELLOW = _m.BLUE, _m.ORANGE, _m.AQUA, _m.YELLOW
MAGENTA, VIOLET = "#e0368c", "#6a4ce2"
ROOT = _m.ROOT
RES, FIG = ROOT / "results" / "john", ROOT / "visualizations" / "john"


def save(fig, name, dpi=300):
    FIG.mkdir(parents=True, exist_ok=True)
    fig.savefig(FIG / f"{name}.png", dpi=dpi)
    plt.close(fig)
    print("wrote", (FIG / f"{name}.png").relative_to(ROOT), flush=True)


def rgb(h):
    return np.array([int(h[i:i + 2], 16) / 255 for i in (1, 3, 5)])


# contacts {2,3}, {3,1}, {1,2} of three anchors, and all three
PAIR = np.array([rgb(BLUE), rgb(ORANGE), rgb(AQUA)])
CORE = rgb("#f22f8f")


def contact_colour(c):
    """Colour of John weights c (..., 3), sum 2: pure where only two anchors touch, magenta
    where all three carry the same weight."""
    c = np.clip(np.asarray(c, float), 0, 1)
    m = 1 - c                                          # sums to 1; m_k = 1 when k has no contact
    base = (m[..., None] ** 1.5 * PAIR).sum(-2) / (m ** 1.5).sum(-1)[..., None]
    t = np.clip(1.5 * c.min(-1), 0, 1)[..., None] ** 0.8
    return base * (1 - t) + CORE * t
