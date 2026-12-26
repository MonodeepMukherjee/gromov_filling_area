"""3D rendering helpers: stereographic projection of S^3 and lit, smooth-shaded meshes."""
import os

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
import pyvista as pv

from core import E2, E3, L0, L1, VIS, normalize, refine

BG, PANEL, INK, INK2, GRID = "#0d1024", "#0d1024", "#f2f3fb", "#a9aecb", "#2b3052"
BLUE, ORANGE, AQUA = "#338ced", "#e76624", "#00a888"
GOLD, PINK, CYAN = "#ffd166", "#ff4f9a", "#38e1ff"
B = np.stack([L0, L1, E2, E3])


def style():
    plt.rcParams.update({
        "figure.facecolor": BG, "axes.facecolor": PANEL, "savefig.facecolor": BG,
        "text.color": INK, "axes.labelcolor": INK2, "xtick.color": INK2, "ytick.color": INK2,
        "axes.edgecolor": GRID, "grid.color": GRID, "grid.linewidth": .7, "axes.grid": True,
        "axes.spines.top": False, "axes.spines.right": False, "font.size": 11,
        "axes.titlesize": 12.5, "axes.titleweight": "bold", "axes.titlecolor": INK,
        "axes.titlelocation": "left", "legend.frameon": False, "lines.linewidth": 2,
        "axes.axisbelow": True, "font.family": "DejaVu Sans"})


def stereo(q, turn=0.):
    """S^3 -> R^3 with the loop on the unit circle and page phi = turn on the round dome."""
    x = np.asarray(q) @ B.T
    c, s = np.cos(turn), np.sin(turn)
    h, w = c * x[..., 2] + s * x[..., 3], c * x[..., 3] - s * x[..., 2]
    return np.stack([x[..., 0], x[..., 1], h], -1) / (1 - w)[..., None]


def poly(P, F):
    return pv.PolyData(np.asarray(P, float), np.c_[np.full(len(F), 3), F].ravel())


def tubeline(P, r=.018, closed=True):
    if closed:
        P = np.r_[P, P[:1]]
    return pv.lines_from_points(np.asarray(P, float)).tube(radius=r, n_sides=20)


def plotter(size=(900, 800), cam=((3.1, -3.3, 2.3), (0, 0, .25), (0, 0, 1)), zoom=1.25, bg=BG):
    p = pv.Plotter(off_screen=True, window_size=size, lighting="none")
    p.set_background(bg)
    p.camera_position = cam
    p.camera.zoom(zoom)
    for pos, i, col in (((4, -4, 6), .75, "white"), ((-6, -2, 2), .38, "#b9c8ff"),
                        ((1, 6, 2), .3, "#ffd0e6"), ((0, -1, -6), .25, "#c7fff2")):
        p.add_light(pv.Light(position=pos, intensity=i, color=col))
    return p


MAT = dict(smooth_shading=True, ambient=.22, diffuse=.85, specular=.45, specular_power=28)


def shot(p):
    p.enable_anti_aliasing("ssaa")
    im = p.screenshot(return_img=True)
    p.close()
    return im


def smooth(V, F, rim, times=2):
    return refine(normalize(np.asarray(V, float)), F, rim, times)


def show(ax, im, title="", sub=""):
    ax.imshow(im)
    ax.axis("off")
    ax.set_title(title, loc="center")
    if sub:
        ax.text(.5, -.02, sub, transform=ax.transAxes, ha="center", va="top", color=INK2,
                fontsize=10)


def save(fig, name):
    os.makedirs(VIS, exist_ok=True)
    fig.savefig(os.path.join(VIS, name + ".png"), dpi=170, bbox_inches="tight", pad_inches=.25)
    plt.close(fig)
    print("wrote", name, flush=True)
