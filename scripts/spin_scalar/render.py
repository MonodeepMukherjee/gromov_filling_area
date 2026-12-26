"""Renders, rotating animation and GLB files of the 3D models."""
import json
import sys

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.colors import hsv_to_rgb
import numpy as np
import pyvista as pv
import trimesh
from PIL import Image

from cover import INK, OUT, PAGE, PI, SUB, best, classify, frames
from hexagons import positions


def load(g, div=2):
    """Mesh with corner colours (hue = position along the rim, bands = distance to the rim)."""
    z = np.load(f"results/spin_scalar/model_g{g}.npz"); X = z["X"]
    X = X - X.mean(0); X = X @ np.linalg.svd(X, full_matrices=False)[2].T
    X *= np.array([1, 1, np.linalg.det(np.linalg.svd(X, full_matrices=False)[2])])
    base = pv.PolyData(X, np.c_[np.full(len(z["T"]), 3), z["T"]].ravel())
    base = base.compute_normals(split_vertices=False, consistent_normals=False,
                                auto_orient_normals=False)
    N = base.point_data["Normals"]; T, R = z["T"], z["Traw"]; Y = z["P"]
    P, Q, H, F = [], [], [], []; b = div * 2
    bary = np.array([(b - i, i - j, j) for i in range(b + 1) for j in range(i + 1)]) / b
    idx = lambda i, j: i * (i + 1) // 2 + j
    loc = [(idx(i, j), idx(i + 1, j), idx(i + 1, j + 1)) for i in range(b) for j in range(i + 1)]
    loc += [(idx(i, j), idx(i + 1, j + 1), idx(i, j + 1)) for i in range(b) for j in range(i)]
    loc = np.array(loc)
    for t, r in zip(T, R):
        F.append(loc + len(P) * len(bary))
        P.append(bary @ X[t]); Q.append(bary @ N[t])
        H.append(bary @ Y[r])               # the same point in the hyperboloid model
    P, Q, F, H = map(np.concatenate, (P, Q, F, H))
    H /= np.sqrt(H[:, 0] ** 2 - (H[:, 1:] ** 2).sum(1))[:, None]
    _, mate, d = best(g); a, A, Sm, Xc = frames(mate, d); s, L = positions(mate, a)
    hx = np.repeat(z["hexid"][R[:, 0]], len(bary)); C = np.zeros((len(H), 2))
    for h in np.unique(hx):
        c = classify(H[hx == h], mate, a, s, A, Sm, Xc, h)
        C[hx == h] = np.c_[c[:, 1] / L, c[:, 2] * 2 * PI / L]
    H, D = C.T
    val = .74 + .26 * np.cos(2 * PI * D / .25)
    rgb = hsv_to_rgb(np.stack([H % 1, np.full_like(H, .85), val], -1))
    m = pv.PolyData(P, np.c_[np.full(len(F), 3), F].ravel())
    m["rgb"] = (rgb * 255).astype(np.uint8); m["n"] = Q; m.point_data.active_normals = Q
    rim = pv.PolyData(X, lines=np.c_[np.full(len(z["rim"]), 2), z["rim"]].ravel())
    return m, rim, z, F


def shot(m, rim, az, el=40, size=(1500, 1300), ss=True):
    p = pv.Plotter(off_screen=True, window_size=size, lighting="three lights")
    p.set_background(PAGE)
    p.add_mesh(m, scalars="rgb", rgb=True, smooth_shading=True, specular=.4, specular_power=30,
               ambient=.3)
    p.add_mesh(rim.tube(radius=.02), color="white", ambient=.7)
    r = 2.8 * m.length / 2; a, e = np.radians(az), np.radians(el)
    p.camera_position = [(r * np.cos(e) * np.cos(a), r * np.cos(e) * np.sin(a), r * np.sin(e)),
                         (0, 0, 0), (0, 0, 1)]
    p.camera.view_angle = 30
    if ss:
        p.enable_anti_aliasing("ssaa")
    im = p.screenshot(return_img=True); p.close()
    return im


if __name__ == "__main__":
    data = {}
    for g in (1, 2):
        m, rim, z, F = load(g); data[g] = (m, rim, json.load(open(
            f"results/spin_scalar/model_g{g}.json")))
        t = trimesh.Trimesh(m.points, F, vertex_colors=np.c_[m["rgb"], np.full(len(m.points), 255)],
                            process=False, vertex_normals=m["n"])
        t.export(f"{OUT}/models/genus{g}.glb")
    fig = plt.figure(figsize=(15, 13.6), facecolor=PAGE)
    fig.text(.03, .968, "Constant negative curvature, built in space", color=INK, fontsize=20,
             weight="bold", va="center")
    fig.text(.03, .950, "Models of the cheapest constant-curvature fillings of genus 1 and 2. White: "
             "the rim, length 2π. Hue: position along the rim. Bands: distance to the rim, one per "
             "0.25.\nEvery triangle aims at its true hyperbolic shape. The models may pass "
             "through themselves in space, which does not affect distances on them.", color=SUB,
             fontsize=11.5, va="top", linespacing=1.45)
    for i, g in enumerate((1, 2)):
        m, rim, j = data[g]
        for q, az in enumerate((-60, 60)):
            ax = fig.add_axes([.01 + .495 * q, .475 - .44 * i, .485, .42])
            ax.imshow(shot(m, rim, az)); ax.axis("off")
        fig.text(.5, .47 - .44 * i, f"Genus {g}   area {j['true_area'] / 2 / PI:.3f} × 2π   rms "
                 f"stretch error {100 * j['strain_rms']:.2f}%", color=INK, fontsize=13, ha="center")
    fig.savefig(f"{OUT}/06_models.png", dpi=200, facecolor=PAGE); plt.close(fig)
    fr = []
    for az in range(0, 360, 6):
        fr.append(Image.fromarray(np.hstack([shot(data[g][0], data[g][1], az, size=(620, 560),
                                                  ss=False) for g in (1, 2)])))
    fr[0].save(f"{OUT}/07_rotation.webp", save_all=True, append_images=fr[1:], duration=70, loop=0,
               quality=80)
