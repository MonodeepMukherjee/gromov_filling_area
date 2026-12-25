"""3D renders, rotating animation and GLB models from results/tate_shafarevich/model_g*.npz."""
import sys

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
import pyvista as pv
import trimesh
from PIL import Image

OUT = "visualizations/tate_shafarevich"
BG = "#0b0b0b"
INK, SUB = "#efefef", "#9c9c9c"


def load(g):
    d = np.load(f"results/tate_shafarevich/model_g{g}.npz")
    n = len(d["X"])
    X = d["X"].copy(); X[:, 2] = np.where(d["part"] == 0, np.maximum(X[:, 2], 0), X[:, 2])
    mesh = pv.PolyData(X, np.c_[np.full(n // 3, 3), np.arange(n).reshape(-1, 3)].ravel())
    mesh["f"], mesh["h"], mesh["density"] = d["V"].T
    return d, mesh


def with_normals(mesh):
    """Smooth normals; seams keep their two different function values."""
    n = mesh.clean(tolerance=1e-6).compute_normals(split_vertices=False, consistent_normals=True,
                                                   auto_orient_normals=False)
    from scipy.spatial import cKDTree
    near = cKDTree(n.points).query(mesh.points)[1]
    mesh.point_data.active_normals = n.point_data["Normals"][near]
    return mesh


CAM = {1: ((4.6, -4.4, 2.6), (0, 0, 1.0)), 3: ((3.6, -4.6, 3.4), (0, 0, .72))}


def shot(g, key, cmap, clim, size=(1500, 1500), az=0., bands=None):
    d, mesh = load(g)
    with_normals(mesh)
    p = pv.Plotter(off_screen=True, window_size=size, lighting="three lights")
    p.set_background(BG)
    p.add_mesh(mesh, scalars=key, cmap=cmap, clim=clim, smooth_shading=False if key == "density"
               else True, specular=.3, specular_power=25, ambient=.22, show_scalar_bar=False,
               n_colors=256)
    if bands is not None:
        c = mesh.contour(bands, scalars=key)
        if c.n_points:
            p.add_mesh(c, color="white", line_width=1.6, opacity=.55)
    t = np.linspace(0, 2 * np.pi, 400)
    p.add_mesh(pv.Spline(np.c_[np.cos(t), np.sin(t), 0 * t], 800).tube(radius=.014),
               color="#ffffff", ambient=.7)
    pos, foc = CAM[g]
    a = np.radians(az); c, s = np.cos(a), np.sin(a)
    p.camera_position = [(c * pos[0] - s * pos[1], s * pos[0] + c * pos[1], pos[2]), foc, (0, 0, 1)]
    p.camera.view_angle = 33 if g == 1 else 33
    p.enable_anti_aliasing("ssaa")
    im = p.screenshot(return_img=True)
    p.close()
    return im


def bar(fig, rect, cmap, lo, hi, label):
    ax = fig.add_axes(rect)
    cb = fig.colorbar(plt.cm.ScalarMappable(plt.Normalize(lo, hi), cmap), cax=ax,
                      orientation="horizontal")
    cb.set_label(label, color=SUB, fontsize=10)
    cb.ax.tick_params(colors=SUB, labelsize=9); cb.outline.set_visible(False)


def pair_figure(name, items, title, sub, cb):
    fig = plt.figure(figsize=(15, 9.4), facecolor=BG)
    fig.text(.04, .95, title, color=INK, fontsize=21, weight="bold")
    fig.text(.04, .925, sub, color=SUB, fontsize=12.5, va="top")
    for i, (im, cap) in enumerate(items):
        ax = fig.add_axes([.01 + .495 * i, .13, .485, .76]); ax.imshow(im); ax.axis("off")
        fig.text(.255 + .49 * i, .125, cap, color=INK, fontsize=12.5, ha="center", va="top")
    bar(fig, [.33, .055, .34, .016], *cb)
    fig.savefig(f"{OUT}/{name}", dpi=220, facecolor=BG); plt.close(fig)


def hero():
    items = []
    lo, hi = min(load(g)[1]["f"].min() for g in (1, 3)), max(load(g)[1]["f"].max() for g in (1, 3))
    for g in (1, 3):
        d, m = load(g)
        items.append((shot(g, "f", "turbo", (lo, hi), bands=np.linspace(lo, hi, 26)),
                      f"genus {g}:  Ш has {2 * g} dimensions,  certified area ≥ {float(d['cert']):.3f}"))
    pair_figure("01_multivalued_functions.png", items, "Locally a function, globally not",
                "Colour is the value of a computed 1-Lipschitz function. On a handle it returns with "
                "a different value: the colour breaks along the seams.\nThose jumps are the "
                "periods, a nonzero class in Ш. Shapes show topology; the metric used is flat.",
                ("turbo", lo, hi, "value of the multi-valued function f"))


def density():
    items = []
    for g in (1, 3):
        d, m = load(g)
        share = float(d["cert"] / d["area"])
        items.append((shot(g, "density", "RdBu", (-1, 1)),
                      f"genus {g}:  the form certifies {100 * share:.0f}% of the area"))
    pair_figure("04_where_area_is_certified.png", items, "Where the twisted form sees area",
                "Density of df ∧ dh on every face. Deep blue faces are counted in full, pale ones "
                "are missed, red ones count against the bound.",
                ("RdBu", -1, 1, "density of df ∧ dh"))


def spin():
    frames = []
    for i in range(36):
        im = shot(3, "f", "turbo", None, size=(720, 720), az=10 * i)
        frames.append(Image.fromarray(im))
    frames[0].save(f"{OUT}/06_rotation.webp", save_all=True, append_images=frames[1:],
                   duration=90, loop=0, quality=88)


def models():
    for g in (1, 3):
        d, m = load(g)
        for key, cmap, lo, hi in (("f", "turbo", m["f"].min(), m["f"].max()),
                                  ("density", "RdBu", -1, 1)):
            col = (plt.get_cmap(cmap)((m[key] - lo) / (hi - lo)) * 255).astype(np.uint8)
            t = trimesh.Trimesh(m.points[:, [0, 2, 1]] * [1, 1, -1],
                                np.arange(len(m.points)).reshape(-1, 3),
                                vertex_colors=col, process=False)
            t.merge_vertices()
            scene = trimesh.Scene(t)

            def double_sided(tree):
                tree["materials"] = [{"doubleSided": True, "pbrMetallicRoughness":
                                      {"metallicFactor": .1, "roughnessFactor": .45}}]
                for me in tree["meshes"]:
                    for pr in me["primitives"]:
                        pr["material"] = 0
            open(f"{OUT}/models/genus{g}_{key}.glb", "wb").write(
                trimesh.exchange.gltf.export_glb(scene, tree_postprocessor=double_sided))


if __name__ == "__main__":
    globals()[sys.argv[1]]()
