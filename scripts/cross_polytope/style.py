"""Look of the cross-polytope figures: the shared repository style, one ramp and a small
z-buffer renderer."""
from __future__ import annotations

import importlib.util as _u
from math import pi
from pathlib import Path

import numba as nb
import numpy as np
from matplotlib.colors import LinearSegmentedColormap, hsv_to_rgb  # noqa: F401

_spec = _u.spec_from_file_location(
    "finsler_style", Path(__file__).resolve().parents[1] / "finsler" / "style.py")
_m = _u.module_from_spec(_spec)
_spec.loader.exec_module(_m)
plt, heading, footer = _m.plt, _m.heading, _m.footer
INK, INK2, GRID, AXIS, SURFACE = _m.INK, _m.INK2, _m.GRID, _m.AXIS, _m.SURFACE
BLUE, ORANGE, AQUA, YELLOW = _m.BLUE, _m.ORANGE, _m.AQUA, _m.YELLOW
MAGENTA, VIOLET = "#e0368c", "#6a4ce2"
ROOT = _m.ROOT
FIG = ROOT / "visualizations" / "cross_polytope"

# "How far from round": BH/HT density of a tangent plane, 1 (ellipse) to pi^2/8 (parallelogram).
# Lightness falls monotonically from yellow to indigo.
HEAT = LinearSegmentedColormap.from_list(
    "heat", ["#ffd84a", "#ffa62b", "#ff6f4e", "#ee3f7f", "#b52bb0", "#6d28c9", "#33179b"])
RMAX = pi ** 2 / 8


def ratio_colour(r):
    return HEAT(np.clip((np.asarray(r) - 1) / (RMAX - 1), 0, 1))[..., :3]


# Direction in the circle of coordinates: a cyclic palette, the same for every n.
_K = np.array([[37, 125, 224], [106, 76, 226], [224, 54, 140], [244, 114, 48], [242, 166, 0],
               [0, 184, 148], [37, 125, 224]]) / 255.0


def cyclic(t):
    """Colour of t in [0, 1), periodic."""
    t = np.mod(np.asarray(t, float), 1) * 6
    i = np.floor(t).astype(int) % 6
    f = (t - np.floor(t))[..., None]
    return (1 - f) * _K[i] + f * _K[i + 1]


def save(fig, name, dpi=200):
    """Save with an adaptive palette where that is visually lossless, to keep the repository small."""
    from PIL import Image
    FIG.mkdir(parents=True, exist_ok=True)
    path = FIG / f"{name}.png"
    fig.savefig(path, dpi=dpi)
    plt.close(fig)
    Image.open(path).convert("RGB").save(path, optimize=True)
    print("wrote", path.relative_to(ROOT), path.stat().st_size // 1024, "kB", flush=True)


# ---------------------------------------------------------------- renderer
def camera(az, el):
    """Rows: right, up, towards the viewer (orthographic)."""
    a, e = np.radians(az), np.radians(el)
    d = np.array([np.cos(e) * np.cos(a), np.cos(e) * np.sin(a), np.sin(e)])
    r = np.array([-np.sin(a), np.cos(a), 0])
    return np.stack([r, np.cross(d, r), d])


@nb.njit(cache=True)
def _raster(P, T, C, N, W, H, Z, I, M):
    for f in range(len(T)):
        a, b, c = T[f]
        x0, y0, x1, y1, x2, y2 = P[a, 0], P[a, 1], P[b, 0], P[b, 1], P[c, 0], P[c, 1]
        det = (x1 - x0) * (y2 - y0) - (x2 - x0) * (y1 - y0)
        if abs(det) < 1e-12:
            continue
        for y in range(max(0, int(min(y0, y1, y2))), min(H, int(max(y0, y1, y2)) + 2)):
            for x in range(max(0, int(min(x0, x1, x2))), min(W, int(max(x0, x1, x2)) + 2)):
                u = ((x - x0) * (y2 - y0) - (x2 - x0) * (y - y0)) / det
                v = ((x1 - x0) * (y - y0) - (x - x0) * (y1 - y0)) / det
                if u < -1e-9 or v < -1e-9 or u + v > 1 + 1e-9:
                    continue
                z = (1 - u - v) * P[a, 2] + u * P[b, 2] + v * P[c, 2]
                if z > Z[y, x]:
                    Z[y, x], M[y, x] = z, True
                    for k in range(3):
                        I[y, x, k] = (1 - u - v) * C[f, 0, k] + u * C[f, 1, k] + v * C[f, 2, k]
                        N[y, x, k] = (1 - u - v) * C[f, 0, k + 3] + u * C[f, 1, k + 3] \
                            + v * C[f, 2, k + 3]


def render(V, T, colour, cam, box, px=900, ss=3, normals=None, gloss=0.35, raw=False):
    """RGBA image of a triangle mesh.  colour: per vertex (n, 3) or per corner (faces, 3, 3).
    box = (xmin, xmax, ymin, ymax) in camera coordinates.  raw: unlit values and mask, before
    downsampling."""
    V, T = np.asarray(V, float), np.asarray(T, np.int64)
    W = px * ss
    s = W / (box[1] - box[0])
    H = int(round((box[3] - box[2]) * s / ss)) * ss
    Q = V @ cam.T
    P = np.stack([(Q[:, 0] - box[0]) * s, (box[3] - Q[:, 1]) * s, Q[:, 2]], 1)
    fn = np.cross(V[T[:, 1]] - V[T[:, 0]], V[T[:, 2]] - V[T[:, 0]])
    if normals is None:
        normals = np.repeat(fn[:, None], 3, 1)
    elif normals.shape == V.shape:
        normals = normals[T]
    normals = normals / np.maximum(np.linalg.norm(normals, axis=-1, keepdims=True), 1e-15)
    colour = colour[T] if colour.shape == V.shape else colour
    C = np.concatenate([colour, normals @ cam.T], -1)
    Z, I = np.full((H, W), -1e9), np.zeros((H, W, 3))
    N, M = np.zeros((H, W, 3)), np.zeros((H, W), bool)
    _raster(P, T, C, N, W, H, Z, I, M)
    if raw:
        return I, M
    N /= np.maximum(np.linalg.norm(N, axis=-1, keepdims=True), 1e-12)
    N *= np.where(N[..., 2:] < 0, -1, 1)                      # two-sided
    L = np.array([-0.45, 0.65, 0.75]) / np.linalg.norm([-0.45, 0.65, 0.75])
    h = (L + [0, 0, 1]) / np.linalg.norm(L + [0, 0, 1])
    dif = 0.74 + 0.34 * np.clip(N @ L, 0, 1)
    spec = gloss * np.clip(N @ h, 0, 1) ** 50
    I = np.clip(I * dif[..., None] + spec[..., None], 0, 1)
    A = M[..., None].astype(float)
    out = np.concatenate([I * A, A], -1).reshape(H // ss, ss, W // ss, ss, 4).mean((1, 3))
    out[..., :3] /= np.maximum(out[..., 3:], 1e-9)
    return np.clip(out, 0, 1)


def project(p, cam):
    return np.asarray(p) @ cam[:2].T
