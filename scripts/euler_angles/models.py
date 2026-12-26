#!/usr/bin/env python3
"""3D models (PLY with colours, STL for GitHub's viewer), handle-pinch animation, HTML viewer."""
import json
import os
import sys

import numpy as np
import trimesh
from PIL import Image

from core import TWO_PI, VIS, areas, euler, loop, surface
from figures_geometry import S, draw, load_mesh
from optimize import solve
from render import GOLD, plt, smooth, stereo, style, tubeline

OUT = os.path.join(VIS, "models")
RIM = tubeline(stereo(loop(S)), .022)


def tri(m):
    m = m.triangulate()
    return np.asarray(m.points), m.faces.reshape(-1, 4)[:, 1:]


def items():
    """name -> (label, [(vertices, faces, colours or hex)])"""
    out = {}

    def add(name, label, V, F, rim, times=2):
        V, F, rim = smooth(V, F, rim, times)
        out[name] = (label, stereo(V), F, euler(V)[1])

    for k, lab in (("disk", "Hemisphere, area 2π"), ("handle1", "One handle"),
                   ("handle2", "Two handles"), ("handle3", "Three handles"),
                   ("torus1", "Hemisphere # Euler torus"), ("crosscap", "Hemisphere with crosscap")):
        add(k + "_start", lab + " (start)", *surface(k, 12))
        if k in ("handle1", "handle2", "torus1"):
            V, F, rim, _ = load_mesh(k + "_round")
            add(k + "_minimised", lab + " (after descent)", V, F, rim)
    return out


def export():
    os.makedirs(OUT, exist_ok=True)
    rv, rf = tri(RIM)
    cm = plt.get_cmap("plasma")
    data = []
    for name, (lab, P, F, b) in items().items():
        col = (cm(b / np.pi)[:, :3] * 255).astype(np.uint8)
        V = np.r_[P, rv]
        G = np.r_[F, rf + len(P)]
        C = np.r_[col, np.tile([255, 209, 102], (len(rv), 1)).astype(np.uint8)]
        m = trimesh.Trimesh(V, G, vertex_colors=C, process=False)
        m.export(os.path.join(OUT, name + ".ply"))
        if name in ("handle2_start", "torus1_start", "handle2_minimised"):
            m.export(os.path.join(OUT, name + ".stl"))
        data.append(dict(name=lab, v=np.round(P, 3).ravel().tolist(), f=F.ravel().tolist(),
                         c=np.round(b, 2).tolist()))
    print("models", len(data))
    viewer(data)


def viewer(data):
    """One self-contained page: WebGL without any library, so it opens offline."""
    here = os.path.dirname(os.path.abspath(__file__))
    with open(os.path.join(here, "viewer_template.html")) as f:
        t = f.read()
    cm = (plt.get_cmap("plasma")(np.linspace(0, 1, 32))[:, :3]).round(3).ravel().tolist()
    rim = [np.round(x, 3).ravel().tolist() for x in tri(tubeline(stereo(loop(S[::3])), .022))]
    t = t.replace("/*DATA*/[]", json.dumps(dict(m=data, cm=cm, rim=rim), separators=(",", ":")))
    with open(os.path.join(VIS, "viewer.html"), "w") as f:
        f.write(t)
    print("viewer", round(len(t) / 1e6, 1), "MB")


def animation():
    V, F, rim = surface("handle2", 12)
    frames, snaps = [], [(V, 0)]
    for it in range(46):                      # short descents, one frame each
        inner, first = (1, 6) if it < 30 else (4 * (it - 29), 14)
        V, _, _ = solve(V, F, rim, np.ones(3), rounds=1, inner=inner, first=first)
        snaps.append((V, it))
    from PIL import ImageDraw, ImageFont
    font = ImageFont.truetype(os.path.join(os.path.dirname(plt.matplotlib.__file__),
                              "mpl-data/fonts/ttf/DejaVuSans-Bold.ttf"), 22)
    for V, it in snaps:
        W, G, _ = smooth(V, F, rim, 2)
        a = areas(W, G, np.ones(3)).sum() / TWO_PI
        im = Image.fromarray(draw(V, F, rim, size=(720, 620), zoom=.98))
        ImageDraw.Draw(im).text((22, 18), f"genus 2    area = {a:.4f} × 2π", fill="#f2f3fb",
                                font=font)
        frames.append(im)
    seq = [frames[0]] * 8 + frames + [frames[-1]] * 14
    seq[0].save(os.path.join(VIS, "handles_pinching.webp"), save_all=True, append_images=seq[1:],
                duration=90, loop=0, quality=82, method=4)
    print("animation", len(seq))


if __name__ == "__main__":
    style()
    for n in sys.argv[1:] or ("export", "animation"):
        dict(export=export, animation=animation)[n]()
