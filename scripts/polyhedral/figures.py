#!/usr/bin/env python3
"""Figures and 3D models of the polyhedral study.

    python3 scripts/polyhedral/figures.py [cube coxeter bounds loss solids domes excess skew nets shadows models spin]
"""
from __future__ import annotations

import json
import math
import sys
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
import pyvista as pv
from matplotlib.collections import LineCollection, PolyCollection
from matplotlib.colors import LinearSegmentedColormap

import geometry as g
from domes import OUT, area, hull_faces, mesh, solids

VIS = Path(__file__).resolve().parents[2] / "visualizations" / "polyhedral"
MODELS = VIS / "models"
BG, INK, SOFT = "#0f1020", "#f2f2f5", "#a9abc0"
LIGHT = dict(ink="#191919", soft="#666666", grid="#e4e4e4")
BLUE, ORANGE, AQUA = "#257de0", "#f47230", "#00b894"
GLOW = LinearSegmentedColormap.from_list(  # one ramp, dark to light
    "glow", ["#17123f", "#4b1d8f", "#a42a8c", "#ee5a4e", "#ffb13d", "#fff6c2"])
FACES = ["#ff5d73", "#ff9f45", "#ffd84d", "#4fd1a1", "#38b6ff", "#7c7cff", "#d16bff", "#ff7ac8"]
pv.global_theme.allow_empty_mesh = True


def scene(size, **kw):
    p = pv.Plotter(off_screen=True, window_size=size, lighting="none", border=False, **kw)
    return p


def lights(p):
    for pos, s in (((4, -6, 8), 0.75), ((-7, -3, 3), 0.35), ((2, 7, 4), 0.3)):
        p.add_light(pv.Light(position=pos, focal_point=(0, 0, 0), intensity=s))


def polys(points, cells, colors=None):
    f = np.concatenate([np.r_[len(c), c] for c in cells])
    m = pv.PolyData(np.asarray(points, float), f)
    if colors is not None:
        m.cell_data["rgb"] = (np.clip(colors, 0, 1) * 255).astype(np.uint8)
    return m


def tube(points, r, closed=True):
    P = np.asarray(points, float)
    if closed:
        P = np.vstack([P, P[:1]])
    return pv.lines_from_points(P).tube(radius=r, n_sides=16)


def shot(p, size, pos, zoom=1.0, up=(0, 0, 1)):
    lights(p)
    p.set_background(BG)
    p.enable_anti_aliasing("ssaa")
    p.camera_position = [pos, (0, 0, 0), up]
    p.reset_camera()
    p.camera.zoom(zoom)
    im = p.screenshot(return_img=True)
    p.close()
    return im


def save(fig, name, dpi=300, **kw):
    VIS.mkdir(parents=True, exist_ok=True)
    fig.savefig(VIS / name, dpi=dpi, facecolor=fig.get_facecolor(), bbox_inches="tight",
                pad_inches=0.15, **kw)
    plt.close(fig)
    from PIL import Image
    im = Image.open(VIS / name).convert("RGB")
    if im.width > 4200:
        im = im.resize((4200, round(im.height * 4200 / im.width)), Image.LANCZOS)
    im.save(VIS / name, optimize=True)
    print(name, im.size, f"{(VIS / name).stat().st_size / 1e6:.1f} MB", flush=True)


def panel(ax, im, title=None, sub=None):
    ax.imshow(im)
    ax.axis("off")
    if title:
        ax.set_title(title, color=INK, fontsize=12, pad=6)
    if sub:
        ax.text(0.5, -0.02, sub, color=SOFT, fontsize=9, ha="center", va="top",
                transform=ax.transAxes)


# ---------------------------------------------------------------- 1. the cube
def hemi_mesh(n, walls, W, k=350, cube=False):
    x, u = g.hemisphere(n, k)
    pts = g.rim_to_cube(n, u) if cube else x
    m = pv.StructuredGrid(pts[..., 0], pts[..., 1], pts[..., 2])
    m["d"] = g.density(n, walls, W, x.reshape(-1, 3)).reshape(x.shape[:2]).ravel(order="F")
    return m


def add_frame(p, r=0.012):
    c = np.array([[(i >> k & 1) * 2 - 1 for k in range(3)] for i in range(8)], float)
    for a in range(8):
        for k in range(3):
            if not a >> k & 1:
                p.add_mesh(tube([c[a], c[a | 1 << k]], r, False), color="#8a8db5")


def cube():
    n, walls, W = g.load_weights(OUT / "cube_n3_full.json")
    size, cam = (1500, 1500), (4.6, -5.6, 3.4)
    rim = g.petrie(3)
    ims = []
    p = scene(size)
    add_frame(p)
    p.add_mesh(tube(rim, 0.05), color="#ffd84d", ambient=0.5)
    for q in rim:
        p.add_mesh(pv.Sphere(radius=0.1, center=q), color="#ff5d73", ambient=0.3)
    ims.append(shot(p, size, cam))
    p = scene(size)
    add_frame(p)
    p.add_mesh(hemi_mesh(n, walls, W, cube=True), scalars="d", cmap=GLOW, clim=(0, 1),
               show_scalar_bar=False, ambient=0.5, diffuse=0.35, smooth_shading=True)
    p.add_mesh(tube(rim, 0.04), color="#ffd84d", ambient=0.5)
    ims.append(shot(p, size, cam))
    p = scene(size)
    cells = g.cube_cells(3)
    for i, (w, P) in enumerate(sorted(cells.items())):
        c = P.mean(0)
        far = np.sort(np.abs(P).max(1))[-1]
        hull = pv.PolyData(P + 0.55 * c).delaunay_3d().extract_surface(algorithm="dataset_surface")
        p.add_mesh(hull, color=FACES[(3 * i + i // 8) % 8], ambient=0.25, specular=0.3)
        for e in [hull.extract_feature_edges(20)]:
            p.add_mesh(e.tube(radius=0.012), color="#14152b")
    ims.append(shot(p, size, cam))
    fig, ax = plt.subplots(1, 3, figsize=(15, 5.6), facecolor=BG)
    panel(ax[0], ims[0], "The rim is a Petrie polygon", "six points of the circle at the corners "
          "of a zigzag on the cube")
    panel(ax[1], ims[1], "The hemisphere inside the cube", "brightness: share of the area counted "
          "by the certificate")
    panel(ax[2], ims[2], "Cells of the certificate", "14 pieces, one for each corner and each face "
          "of the cube")
    save(fig, "01_petrie_cube.png")


# ---------------------------------------------------------------- 2. Coxeter projections
def coxeter():
    fig, axs = plt.subplots(2, 3, figsize=(15, 10.4), facecolor=BG)
    for ax, n in zip(axs.flat, (3, 4, 5, 6, 7, 9)):
        t = np.arange(n) * math.pi / n
        e = np.stack([np.cos(t), np.sin(t)], 1)  # flipping coordinates in order turns by pi/n
        V = np.array(np.meshgrid(*[[-1, 1]] * n, indexing="ij")).reshape(n, -1).T
        P = V @ e
        seg, col = [], []
        cm = plt.get_cmap("hsv")
        for i in range(n):
            lo = V[:, i] < 0
            a = P[lo]
            r = np.linalg.norm(a + e[i], axis=1)
            seg.append(np.stack([a, a + 2 * e[i]], 1))
            c = np.tile(cm(i / n), (len(a), 1))
            c[:, :3] = 0.25 + 0.75 * c[:, :3]
            col.append(c)
        seg, col = np.concatenate(seg), np.concatenate(col)
        ax.add_collection(LineCollection(seg, colors=col, linewidths=min(1.6, 60 / len(seg) ** .5 / 1.6),
                                         alpha=float(np.clip(16 / len(seg) ** 0.5, 0.05, 0.95)),
                                         rasterized=True))
        q = g.petrie(n) @ e
        q = np.vstack([q, q[:1]])
        ax.plot(*q.T, color="#fff3b0", lw=2.4)
        ax.plot(*q.T, "o", color="#fff3b0", ms=4.5)
        ax.set_aspect("equal")
        ax.autoscale_view()
        ax.axis("off")
        ax.set_title(f"{n}-cube: {2 ** n:,} corners, rim of {2 * n}", color=INK, fontsize=13)
    fig.text(0.5, 0.055, "Cubes seen along their Coxeter plane. One colour per edge direction; the "
             "bright outline is the Petrie polygon, the image of the circle.", color=SOFT,
             ha="center", fontsize=12)
    save(fig, "02_coxeter.png")


# ---------------------------------------------------------------- 3. bounds
def style(ax):
    for s in ("top", "right"):
        ax.spines[s].set_visible(False)
    for s in ("left", "bottom"):
        ax.spines[s].set_color("#b5b5b5")
    ax.grid(axis="y", color=LIGHT["grid"], lw=0.8)
    ax.tick_params(colors=LIGHT["soft"], labelsize=10)
    ax.set_axisbelow(True)


def bounds():
    B = json.loads((OUT / "bounds.json").read_text())
    fig, ax = plt.subplots(figsize=(11, 6.6), facecolor="white")
    style(ax)
    for key, c, lab, m in (("aligned", ORANGE, "earlier grid (this repository, Lean at n = 12)", "s"),
                           ("full", AQUA, "one cell per face of the cube", "D"),
                           ("merged", BLUE, "same cells, centre merged", "o")):
        d = B[key]
        ax.plot([q[0] for q in d], [q[1] for q in d], color=c, lw=2, marker=m, ms=8, mec="white",
                mew=1.5, label=lab)
    C = B["certified"]
    ax.plot([q["n"] for q in C], [q["bound"] for q in C], "o", ms=17, mfc="none", mec=LIGHT["ink"],
            mew=1.6, label="independently verified certificate")
    off = {17: (6, -26), 19: (10, -22), 21: (14, -4)}
    for q in C:
        ax.annotate(f"{math.floor(q['bound'] * 1e4) / 1e4:.4f}", (q["n"], q["bound"]), xytext=off[q["n"]],
                    textcoords="offset points", fontsize=11, color=LIGHT["ink"])
    for y, s in ((2 * math.pi, "hemisphere 2π = 6.2832, the conjecture"),
                 (11 * math.pi ** 2 / 20, "Züst 5.4283")):
        ax.axhline(y, color=LIGHT["soft"], lw=1.2, ls=(0, (5, 4)))
        ax.text(22.9, y + 0.012, s, ha="right", fontsize=10.5, color=LIGHT["ink"])
    ax.axhline(6, color="#c9c9c9", lw=1)
    ax.set_xlim(2.5, 23)
    ax.set_ylim(5.2, 6.35)
    ax.set_xticks(range(3, 23, 2))
    ax.set_xlabel("anchor pairs n (dimension of the cube)", color=LIGHT["soft"], fontsize=11)
    ax.set_ylabel("lower bound for the area", color=LIGHT["soft"], fontsize=11)
    ax.set_title("Lower bounds for the area of oriented fillings of every genus", loc="left",
                 fontsize=14, color=LIGHT["ink"])
    ax.legend(frameon=False, loc="lower right", fontsize=10.5, bbox_to_anchor=(1, 0.25))
    save(fig, "03_bounds.png")


# ---------------------------------------------------------------- 4. loss
def loss():
    files = [OUT / "cube_n5_full.json", OUT / "cube_n17_b6.npz", OUT / "cube_n21_b8.json"]
    fig, axs = plt.subplots(1, 3, figsize=(15, 5.9), facecolor=BG)
    for ax, f in zip(axs, files):
        n, walls, W = g.load_weights(f)
        m = hemi_mesh(n, walls, W, 700)
        p = scene((1600, 1600))
        p.add_mesh(m, scalars="d", cmap=GLOW, clim=(0, 1), show_scalar_bar=False, ambient=0.75,
                   diffuse=0.3)
        im = shot(p, None, (0, -3.2, 3.4), 1.25)
        x, _ = g.hemisphere(n, 700)
        tot = np.average(m["d"].reshape(x.shape[:2], order="F")[:, :-1],
                         weights=np.sin(np.linspace(0, math.pi / 2, 700))[:, None]
                         * np.ones((1, 1400)))
        panel(ax, im, f"n = {n}", f"counts {tot:.1%} of the hemisphere")
    sm = plt.cm.ScalarMappable(cmap=GLOW)
    cb = fig.colorbar(sm, ax=axs, orientation="horizontal", fraction=0.035, pad=0.09, aspect=50)
    cb.set_label("share of the area counted at each point (1 = no loss)", color=INK, fontsize=11)
    cb.ax.tick_params(colors=SOFT)
    cb.outline.set_visible(False)
    save(fig, "04_loss_on_hemisphere.png")


# ---------------------------------------------------------------- 5, 6. domes
def face_colors(d):
    """Congruent faces alike if there are 2 to 5 shapes, else neighbours in different colours."""
    X, F = d["points"], d["faces"]
    kind = []
    for f in F:
        a = 0.5 * np.linalg.norm(sum(np.cross(X[p], X[q]) for p, q in zip(f, f[1:] + f[:1])))
        kind.append((len(f), round(float(a) / d["D"] ** 2, 3)))
    order = sorted(set(kind))
    if 2 <= len(order) <= 5:
        return [g.rgb(FACES[(0, 4, 2, 6, 3)[order.index(k)]]) for k in kind]
    at, col = {}, []
    for i, f in enumerate(F):
        for e in zip(f, f[1:] + f[:1]):
            at.setdefault(frozenset(e), []).append(i)
    used = np.zeros(8)
    for i, f in enumerate(F):
        near = {col[j] for e in zip(f, f[1:] + f[:1]) for j in at[frozenset(e)] if j < i}
        c = min((c for c in range(8) if c not in near), key=lambda c: (used[c], (3 * c + i) % 8))
        used[c] += 1
        col.append(c)
    return [g.rgb(FACES[c]) for c in col]


def dome_meshes(X):
    d = g.dome(X)
    R = g.upright(d)
    P = d["points"] @ R.T / d["D"]
    col = face_colors(d)
    top = polys(P, [q for q, _ in d["half"]], [col[f] for _, f in d["half"]])
    low = polys(P, [q for q, _ in d["other"]], [col[f] for _, f in d["other"]])
    edges = {frozenset(e) for f in d["faces"] for e in zip(f, f[1:] + f[:1])}
    E = [tuple(e) for e in edges]
    return d, P, top, low, E


def draw_dome(X, size=(900, 900), ghost=True):
    d, P, top, low, E = dome_meshes(X)
    p = scene(size)
    p.add_mesh(top, scalars="rgb", rgb=True, ambient=0.35, diffuse=0.75, specular=0.25)
    if ghost:
        p.add_mesh(low, scalars="rgb", rgb=True, opacity=0.13, ambient=0.6)
    used = {frozenset(e) for q, _ in d["half"] for e in zip(q, q[1:] + q[:1])}
    r = 0.0045
    faces = d["faces"]
    segs = []
    where = {}
    for q, f in d["half"]:
        for e in zip(q, q[1:] + q[:1]):
            where.setdefault(frozenset(e), set()).add(f)
    rim = {frozenset(e) for e in zip(d["rim"], d["rim"][1:] + d["rim"][:1])}
    for e, f in where.items():
        if len(f) == 2 and e not in rim:
            segs.append(tuple(e))
    if segs:
        q = np.array([[2, a, b] for a, b in segs]).ravel()
        p.add_mesh(pv.PolyData(P, lines=q).tube(radius=r), color="#101225")
    p.add_mesh(tube(P[d["rim"]], 0.011), color="#fff3b0", ambient=0.7)
    return shot(p, size, (1.6, -4.6, 2.5), 1.35)


def gallery(items, cols, name, note):
    rows = math.ceil(len(items) / cols)
    fig, axs = plt.subplots(rows, cols, figsize=(3.0 * cols, 3.45 * rows), facecolor=BG)
    for ax in axs.flat:
        ax.axis("off")
    for ax, (X, t, s) in zip(axs.flat, items):
        panel(ax, draw_dome(X), t, s)
    fig.text(0.5, 0.075, note, color=SOFT, ha="center", fontsize=12)
    save(fig, name)


def solids_fig():
    T = json.loads((OUT / "solids.json").read_text())
    S = solids()
    gallery([(S[r["solid"]], r["solid"], f"{100 * (r['rho'] - 1):.2f}% above the hemisphere")
             for r in T], 6, "05_solids.png",
            "Classical solids cut along a shortest antipodal loop (bright). Every half is a filling "
            "of its rim; the pale half is its mirror image.")


def domes_fig():
    B = json.loads((OUT / "best_domes.json").read_text())
    pick = [6, 8, 10, 12, 14, 16, 18, 20, 24, 30, 32, 36, 40, 50, 62]
    gallery([(g.best_dome(v), f"{v} corners", f"{100 * (B[str(v)]['rho'] - 1):.2f}% above") for v in
             pick], 5, "06_best_domes.png",
            "Cheapest domes found for each number of corners of the closed polyhedron.")


def excess():
    B = json.loads((OUT / "best_domes.json").read_text())
    T = json.loads((OUT / "solids.json").read_text())
    V = np.array(sorted(map(int, B)))
    y = np.array([B[str(v)]["rho"] - 1 for v in V])
    use = V >= 12
    b, a = np.polyfit(np.log(V[use]), np.log(y[use]), 1)
    fig, ax = plt.subplots(figsize=(11, 6.6), facecolor="white")
    style(ax)
    ax.grid(axis="x", color=LIGHT["grid"], lw=0.8)
    v = np.geomspace(10, 75, 50)
    ax.plot(v, 100 * np.exp(a) * v ** b, color=LIGHT["soft"], lw=1.2, ls=(0, (5, 4)))
    ax.text(44, 100 * np.exp(a) * 44 ** b * 0.72, f"fit from 12 corners on: V^({b:.2f})",
            fontsize=10.5, color=LIGHT["ink"], ha="right", va="top")
    ax.plot([r["vertices"] for r in T], [100 * (r["rho"] - 1) for r in T], "D", color=ORANGE, ms=9,
            mec="white", mew=1.5, label="classical solids")
    ax.plot(V, 100 * y, "o-", color=BLUE, ms=9, lw=2, mec="white", mew=1.5, label="best found")
    for r in T:
        o = {"icosahedron": (8, 4), "dodecahedron": (8, 4), "cube": (8, 4), "octahedron": (10, 4),
             "cuboctahedron": (-86, -14), "deltoidal hexecontahedron": (8, 6),
             "icosidodecahedron": (-108, -12)}.get(r["solid"])
        if o:
            ax.annotate(r["solid"], (r["vertices"], 100 * (r["rho"] - 1)), xytext=o,
                        textcoords="offset points", fontsize=10, color=LIGHT["ink"])
    ax.set_xscale("log")
    ax.set_yscale("log")
    ax.set_xticks([6, 8, 12, 20, 30, 40, 62, 120], [6, 8, 12, 20, 30, 40, 62, 120])
    ax.minorticks_off()
    ax.set_yticks([0.7, 1, 2, 5, 10, 20], ["0.7%", "1%", "2%", "5%", "10%", "20%"])
    ax.set_xlabel("corners of the closed polyhedron", color=LIGHT["soft"], fontsize=11)
    ax.set_ylabel("area above the hemisphere", color=LIGHT["soft"], fontsize=11)
    ax.set_title("How fast polyhedral domes approach the hemisphere", loc="left", fontsize=14,
                 color=LIGHT["ink"])
    ax.legend(frameon=False, fontsize=11)
    save(fig, "07_excess.png")


# ---------------------------------------------------------------- 7. skew polyhedra
def skew_data(which):
    import handles as h
    X, F = h.skew_46() if which == 0 else h.skew_64()
    S = h.Surface(X, F)
    _, _, short = S.antipodal()
    cut = next(t for t in h.by_class(S, 10.0).values() if S.separates(t[1])[0])
    return S, short[0], cut[1], S.separates(cut[1])[2]


def rot4(a, b, c):
    R = np.eye(4)
    for i, j, t in ((0, 3, a), (1, 2, b), (1, 3, c)):
        Q = np.eye(4)
        Q[i, i] = Q[j, j] = math.cos(t)
        Q[i, j], Q[j, i] = -math.sin(t), math.sin(t)
        R = Q @ R
    return R


def stereo(x, far=2.6):
    """Perspective view of the three-sphere from a point outside it."""
    return x[..., :3] * (far / (far - x[..., 3]))[..., None]


def face_patch(X, f, R, k=14):
    P = X[f]
    c = P.mean(0)
    pts, tri = [], []
    for a, b in zip(P, np.roll(P, -1, 0)):
        s = len(pts)
        for i in range(k + 1):
            for j in range(i + 1):
                pts.append(c + (i / k) * ((a - c) + (j / i if i else 0) * (b - a)))
        at = lambda i, j: s + i * (i + 1) // 2 + j
        for i in range(k):
            for j in range(i + 1):
                tri.append((at(i, j), at(i + 1, j), at(i + 1, j + 1)))
                if j < i:
                    tri.append((at(i, j), at(i + 1, j + 1), at(i, j + 1)))
    return np.array(pts), tri


def skew_scene(p, which, R, colors, data, curves=True):
    S = data[0]
    X = S.X / np.linalg.norm(S.X[0])
    Y = X @ R.T
    for i, f in enumerate(S.F):
        P, T = face_patch(Y, f, R)
        P = P.mean(0) + 0.8 * (P - P.mean(0))  # gaps show the inside
        m = polys(stereo(P), T)
        p.add_mesh(m, color=colors[i], ambient=0.35, diffuse=0.7, specular=0.35)
        b = np.vstack([Y[f], Y[f][:1]])
        L = np.concatenate([np.linspace(u, v, 12) for u, v in zip(b, b[1:])])
        p.add_mesh(tube(stereo(L), 0.012, False), color="#c9cbe8")
    if curves:
        for path, c in ((data[1], "#ffffff"), (data[2], "#fff06a")):
            v = [path[0]] + [s[1] for _, s in path[1]]
            for s in (1, -1):
                Q = s * Y[v]
                L = np.concatenate([np.linspace(u, w, 12) for u, w in zip(Q, Q[1:])])
                p.add_mesh(tube(stereo(L), 0.03, False), color=c, ambient=0.6)


def skew():
    J = json.loads((OUT / "handles.json").read_text())
    ims = []
    for w in (0, 1):
        data = skew_data(w)
        S = data[0]
        p = scene((1700, 1700))
        skew_scene(p, w, rot4(0.5, 0.35, 0.3), [FACES[i // 2 * 3 % 8] for i in range(len(S.F))],
                   data, curves=False)
        ims.append((shot(p, None, (3, -5, 2.6), 1.35), J[w]))
    fig, ax = plt.subplots(1, 2, figsize=(15, 8.2), facecolor=BG)
    for a, (im, j) in zip(ax, ims):
        kind = "squares, six" if j["faces"] == 30 else "hexagons, four"
        panel(a, im, f"{j['name']}: {j['faces']} {kind} at each corner, genus {j['genus']}",
              f"Half of it has {j['half_over_hemisphere']:.0%} of the hemisphere's area for its rim, "
              f"but some opposite\npoints are only {j['D']:.2f} apart instead of {j['half_rim']:.0f}: "
              "it is not a filling")
    save(fig, "08_skew_polyhedra.png")


def spin():
    from PIL import Image
    data = skew_data(0)
    col = [FACES[i // 2 * 3 % 8] for i in range(len(data[0].F))]
    fr, N = [], 60
    for k in range(N):
        t = 2 * math.pi * k / N
        p = scene((720, 720))
        skew_scene(p, 0, rot4(t, 0.35, 0.3), col, data, False)
        lights(p)
        p.set_background(BG)
        p.camera_position = [(3.9, -6.5, 3.4), (0, 0, 0), (0, 0, 1)]
        p.camera.view_angle = 32
        fr.append(Image.fromarray(p.screenshot(return_img=True)))
        p.close()
    fr[0].save(VIS / "11_skew_rotation.webp", save_all=True, append_images=fr[1:], duration=70,
               loop=0, quality=82, method=4)
    print("11_skew_rotation.webp", (VIS / "11_skew_rotation.webp").stat().st_size / 1e6)


# ---------------------------------------------------------------- 8. nets
def net(X):
    """Unfold the half dome without overlap (search over breadth/depth-first trees)."""
    from shapely.geometry import Polygon
    d = g.dome(X)
    P = d["points"] / d["D"]
    # glue the triangle pieces of one face together again: unfold pieces, faces stay flat
    pcs = [q for q, _ in d["half"]]
    fid = [f for _, f in d["half"]]
    col = face_colors(d)
    nb = {}
    for i, q in enumerate(pcs):
        for a, b in zip(q, q[1:] + q[:1]):
            nb.setdefault(frozenset((a, b)), []).append(i)

    def place(q, a, b, A, B):
        """Planar copy of the piece q with its edge a -> b at A -> B."""
        n = np.zeros(3)
        for u, v in zip(q, q[1:] + q[:1]):
            n += np.cross(P[u] - P[q[0]], P[v] - P[q[0]])
        n /= np.linalg.norm(n)
        e = (P[b] - P[a]) / np.linalg.norm(P[b] - P[a])
        f = np.cross(n, e)
        E = (B - A) / np.linalg.norm(B - A)
        F = np.array([-E[1], E[0]])
        return {v: A + ((P[v] - P[a]) @ e) * E + ((P[v] - P[a]) @ f) * F for v in q}
    rng = np.random.default_rng(0)
    for trial in range(4000):
        r = int(rng.integers(len(pcs)))
        q = pcs[r]
        pos = {r: place(q, q[0], q[1], np.zeros(2),
                        np.array([np.linalg.norm(P[q[1]] - P[q[0]]), 0]))}
        shapes = [Polygon([pos[r][v] for v in q]).buffer(-1e-6)]
        front = [r]
        ok = True
        while front and ok:
            i = front.pop(0)
            q = pcs[i]
            es = list(zip(q, q[1:] + q[:1]))
            es.sort(key=lambda e: (len({fid[j] for j in nb[frozenset(e)]}) > 1, rng.random()))
            for a, b in es:
                for j in nb[frozenset((a, b))]:
                    if j in pos:
                        continue
                    t = place(pcs[j], b, a, pos[i][b], pos[i][a])
                    s = Polygon([t[v] for v in pcs[j]]).buffer(-1e-6)
                    if any(s.intersects(o) for o in shapes):
                        if fid[i] == fid[j]:
                            ok = False
                        continue
                    pos[j] = t
                    shapes.append(s)
                    (front.insert(0, j) if fid[i] == fid[j] else front.append(j))
        if ok and len(pos) == len(pcs):
            break
    else:
        raise RuntimeError("no net found")
    rim = {frozenset(e) for e in zip(d["rim"], d["rim"][1:] + d["rim"][:1])}
    polysxy = [np.array([pos[i][v] for v in pcs[i]]) for i in range(len(pcs))]
    lines, edge = [], []
    for i, q in enumerate(pcs):
        for a, b in zip(q, q[1:] + q[:1]):
            js = nb[frozenset((a, b))]
            s = [pos[i][a], pos[i][b]]
            if frozenset((a, b)) in rim:
                edge.append(s)
            elif len({fid[j] for j in js}) > 1:
                lines.append(s)
    return polysxy, [col[f] for f in fid], lines, edge


def nets():
    B = json.loads((OUT / "best_domes.json").read_text())
    fig, axs = plt.subplots(2, 3, figsize=(15, 10.6), facecolor="white")
    for ax, v in zip(axs.flat, (6, 8, 12, 14, 20, 32)):
        P, c, fold, rim = net(g.best_dome(v))
        ax.add_collection(PolyCollection(P, facecolors=[0.25 + 0.75 * np.array(q) for q in c],
                                         edgecolors=[0.25 + 0.75 * np.array(q) for q in c], lw=0.6))
        ax.add_collection(LineCollection(fold, colors="#33344d", linewidths=1.1))
        ax.add_collection(LineCollection(rim, colors="#101225", linewidths=3.6, capstyle="round"))
        ax.set_aspect("equal")
        ax.autoscale_view()
        ax.axis("off")
        ax.set_title(f"{v} corners, {100 * (B[str(v)]['rho'] - 1):.1f}% above the hemisphere",
                     fontsize=12, color=LIGHT["ink"])
    fig.text(0.5, 0.06, "Paper nets of the best domes, each with its own scale. Fold along the "
             "thin lines and join the pieces; the thick edges form the rim.", ha="center",
             fontsize=12, color=LIGHT["soft"])
    save(fig, "09_nets.png")


# ---------------------------------------------------------------- 9. shadows
def shadow_mesh(n, seed=0):
    ax = g.spread_axes(n, seed)
    Z = g.zonohedron(ax)
    pts, cells, col = [], [], []
    cm = plt.get_cmap("hsv")
    for q, (i, j), t in Z:
        s = 1 if np.cross(q[1] - q[0], q[2] - q[1]) @ q.mean(0) > 0 else -1
        cells.append(list(range(len(pts), len(pts) + 4)))
        pts += list(q[::s])
        c = np.array(cm(i / n)[:3]) + np.array(cm(j / n)[:3])
        col.append(0.18 + 0.82 * c / max(c.max(), 1))
    P = np.array(pts)
    r = np.linalg.norm(P, axis=1).max()
    return polys(P / r, cells, col), ax / r


def shadows():
    fig, axs = plt.subplots(2, 3, figsize=(15, 11), facecolor=BG)
    for a, n in zip(axs.flat, (3, 4, 6, 10, 15, 21)):
        m, ax = shadow_mesh(n)
        p = scene((1300, 1300))
        p.add_mesh(m, scalars="rgb", rgb=True, ambient=0.4, diffuse=0.7, specular=0.2)
        E = m.extract_all_edges()
        p.add_mesh(E.tube(radius=0.006 if n < 15 else 0.004), color="#14152b")
        # the rim: order the axes by angle about a view direction, flip them one by one
        d = np.array([0.35, -0.75, 0.56])
        d /= np.linalg.norm(d)
        e = np.cross(d, [0, 0, 1])
        e /= np.linalg.norm(e)
        f = np.cross(d, e)
        t = np.arctan2(ax @ f, ax @ e)
        s = np.where(t < 0, -1, 1)
        gs = (ax * s[:, None])[np.argsort(np.where(t < 0, t + math.pi, t))]
        q = [-gs.sum(0)]
        for u in np.vstack([gs, -gs])[:-1]:
            q.append(q[-1] + 2 * u)
        p.add_mesh(tube(np.array(q), 0.017), color="#fff3b0", ambient=0.7)
        view = d + 0.75 * f * (1 if f[2] > 0 else -1)
        panel(a, shot(p, None, tuple(5 * view), 1.3), f"{n}-cube",
              f"{n * (n - 1)} rhombi, {n * (n - 1) // 2} on each side of the rim")
    save(fig, "10_cube_shadows.png")


# ---------------------------------------------------------------- 10. models
def models():
    import trimesh
    MODELS.mkdir(parents=True, exist_ok=True)

    def add(sc, pts, cells, cols, name):
        V, F, C = [], [], []
        for q, c in zip(cells, cols):
            for i in range(1, len(q) - 1):
                F.append((len(V), len(V) + 1, len(V) + 2))
                V += [pts[q[0]], pts[q[i]], pts[q[i + 1]]]
                C += [np.r_[np.clip(c, 0, 1) * 255, 255].astype(np.uint8)] * 3
        sc.add_geometry(trimesh.Trimesh(V, F, vertex_colors=np.array(C), process=False),
                        node_name=name)

    def add_tube(sc, P, r, c, name, closed=True):
        t = tube(P, r, closed).triangulate()
        sc.add_geometry(trimesh.Trimesh(t.points, t.faces.reshape(-1, 4)[:, 1:], vertex_colors=np.tile(
            np.r_[g.rgb(c) * 255, 255].astype(np.uint8), (t.n_points, 1)), process=False),
            node_name=name)
    for v in (6, 8, 12, 20, 32, 62):
        X = g.best_dome(v)
        d, P, *_ = dome_meshes(X)
        col = face_colors(d)
        sc = trimesh.Scene()
        add(sc, P, [q for q, _ in d["half"]], [col[f] for _, f in d["half"]], "dome")
        add_tube(sc, P[d["rim"]], 0.012, "#fff3b0", "rim")
        sc.export(MODELS / f"dome_{v}.glb")
        R = g.upright(d)
        q = X @ R.T / d["D"] * 50  # half rim 50 mm
        T = np.array([(f[0], f[i], f[i + 1]) for f in d["faces"] for i in range(1, len(f) - 1)])
        trimesh.Trimesh(q, T).export(MODELS / f"polyhedron_{v}.stl")
    for w, name in ((0, "skew_4_6_3"), (1, "skew_6_4_3")):
        data = skew_data(w)
        S, sc = data[0], trimesh.Scene()
        Y = S.X / np.linalg.norm(S.X[0]) @ rot4(0.5, 0.35, 0.3).T
        for i, f in enumerate(S.F):
            P, T = face_patch(Y, f, None, 8)
            add(sc, stereo(P), T, [g.rgb(FACES[i // 2 * 3 % 8])] * len(T), f"face{i}")
        sc.export(MODELS / f"{name}.glb")
    for n in (6, 15):
        m, _ = shadow_mesh(n)
        sc = trimesh.Scene()
        F = m.faces.reshape(-1, 5)[:, 1:]
        add(sc, m.points, F, m.cell_data["rgb"] / 255, "shadow")
        sc.export(MODELS / f"cube_shadow_{n}.glb")
    n, walls, W = g.load_weights(OUT / "cube_n3_full.json")
    k = 90
    x, u = g.hemisphere(3, k)
    P = g.rim_to_cube(3, u)
    d = g.density(n, walls, W, x.reshape(-1, 3))
    at = np.arange(k * (2 * k + 1)).reshape(k, -1)
    q = np.stack([at[:-1, :-1], at[1:, :-1], at[1:, 1:], at[:-1, 1:]], -1).reshape(-1, 4)
    sc = trimesh.Scene()
    add(sc, P.reshape(-1, 3), q, GLOW(d[q].mean(1))[:, :3], "hemisphere")
    add_tube(sc, g.petrie(3), 0.035, "#ffd84d", "petrie")
    c = np.array([[(i >> b & 1) * 2 - 1 for b in range(3)] for i in range(8)], float)
    for a in range(8):
        for b in range(3):
            if not a >> b & 1:
                add_tube(sc, c[[a, a | 1 << b]], 0.012, "#8a8db5", f"edge{a}{b}", False)
    sc.export(MODELS / "petrie_cube.glb")
    for f in sorted(MODELS.iterdir()):
        print(f.name, f"{f.stat().st_size / 1e3:.0f} kB")


ALL = dict(cube=cube, coxeter=coxeter, bounds=bounds, loss=loss, solids=solids_fig, domes=domes_fig,
           excess=excess, skew=skew, nets=nets, shadows=shadows, models=models, spin=spin)
if __name__ == "__main__":
    for name in sys.argv[1:] or ALL:
        ALL[name]()
