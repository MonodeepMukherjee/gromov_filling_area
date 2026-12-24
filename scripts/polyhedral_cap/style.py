"""Look of the pyramid figures: the shared repository style plus small 3D helpers."""
from __future__ import annotations

import importlib.util as _u
from pathlib import Path

import numpy as np

_spec = _u.spec_from_file_location(
    "finsler_style", Path(__file__).resolve().parents[1] / "finsler" / "style.py")
_m = _u.module_from_spec(_spec)
_spec.loader.exec_module(_m)
plt, heading, footer = _m.plt, _m.heading, _m.footer
INK, INK2, GRID, AXIS, SURFACE = _m.INK, _m.INK2, _m.GRID, _m.AXIS, _m.SURFACE
BLUE, ORANGE, AQUA, RAMP = _m.BLUE, _m.ORANGE, _m.AQUA, _m.RAMP
FIG = _m.ROOT / "visualizations" / "polyhedral_cap"


def save(fig, name, dpi=300):
    FIG.mkdir(parents=True, exist_ok=True)
    fig.savefig(FIG / f"{name}.png", dpi=dpi)
    plt.close(fig)
    print("wrote", (FIG / f"{name}.png").relative_to(_m.ROOT), flush=True)


def camera(azim=-62, elev=24):
    """Orthographic projection: returns f(points) -> (screen x, screen y, depth)."""
    a, e = np.radians([azim, elev])
    view = np.array([np.cos(e) * np.cos(a), np.cos(e) * np.sin(a), np.sin(e)])
    right = np.array([-np.sin(a), np.cos(a), 0])
    up = np.cross(view, right)
    M = np.stack([right, up, view], 1)
    return lambda P: np.asarray(P, float) @ M


def plain(ax, grid="y"):
    for k in ("top", "right", "left"):
        ax.spines[k].set_visible(False)
    ax.grid(axis=grid, color=GRID, lw=0.8)
    ax.set_axisbelow(True)
