"""3D renders, an animation and models for the Calabi-Yau study.

    .venv/bin/python3 scripts/calabi_yau/render.py [slice_gallery|curvature|filling|eh|...]

The genus-3 curve C = K3 cap {z3 = 0} is drawn as Hanson draws Calabi-Yau slices: in the chart
z0 = 1 with X, Y = e^(i pi/4) (z1, z2), so that X^4 + Y^4 = 1, the point goes to
(Re X, Re Y, cos a Im X + sin a Im Y). The part with |X| or |Y| above 1.35 (round the four
points at infinity) is cut off. Needs pyvista (off-screen), pillow, trimesh.
"""
from __future__ import annotations

import colorsys
import json
import math
import os
import sys
from pathlib import Path

os.environ.setdefault("OMP_NUM_THREADS", "2")
import numpy as np
import pyvista as pv
from PIL import Image, ImageDraw, ImageFont

sys.path.insert(0, str(Path(__file__).parent))
import curve  # noqa: E402
import fillings as fl  # noqa: E402
from run_fillings import disk_function  # noqa: E402

ROOT = Path(__file__).resolve().parents[2]
VIS = ROOT / "visualizations" / "calabi_yau"
RES = ROOT / "results" / "calabi_yau"
BG = (13, 14, 26)
DIV = np.array([[40, 90, 235], [60, 170, 255], [235, 235, 240], [255, 140, 60],
                [230, 40, 90]], float)
HEAT = np.array([[60, 30, 160], [30, 110, 245], [10, 200, 215], [70, 225, 110],
                 [255, 215, 40], [255, 115, 40], [245, 40, 110]], float)
CUT = 1.35


def ramp(stops, t):
    t = np.clip(t, 0, 1) * (len(stops) - 1)
    return np.stack([np.interp(t, np.arange(len(stops)), stops[:, k]) for k in range(3)],
                    -1).astype(np.uint8)


def font_path(bold=False):
    import matplotlib
    name = "DejaVuSans-Bold.ttf" if bold else "DejaVuSans.ttf"
    return str(Path(matplotlib.get_data_path()) / "fonts/ttf" / name)


def font(size, bold=False):
    return ImageFont.truetype(font_path(bold), size)


def poly(P, F):
    return pv.PolyData(P, np.hstack([np.full((len(F), 1), 3), F]).ravel())


def shot(items, size, cam, zoom=1.0, scale=2, up=(0, 0, 1), labels=()):
    p = pv.Plotter(off_screen=True, window_size=(size[0] * scale, size[1] * scale),
                   lighting="none")
    p.set_background(tuple(c / 255 for c in BG))
    for pos, inten, col in (((4, -5, 7), 0.8, "white"), ((-6, -2, 3), 0.45, "#bcd0ff"),
                            ((1, 6, -4), 0.35, "#ffd0e8")):
        p.add_light(pv.Light(position=pos, focal_point=(0, 0, 0), intensity=inten, color=col))
    p.add_light(pv.Light(light_type="headlight", intensity=0.3))
    for m, o in items:
        o = dict(smooth_shading=True, specular=0.5, specular_power=30, ambient=0.2,
                 diffuse=0.85) | o
        p.add_mesh(m, **o)
    for xyz, text, color in labels:
        p.add_point_labels(np.array([xyz], float), [text], font_size=15 * scale,
                           font_file=font_path(True), text_color=color, shape=None,
                           show_points=False, always_visible=True)
    p.camera_position = [cam, (0, 0, 0), up]
    p.reset_camera()
    p.camera.zoom(zoom)
    im = Image.fromarray(p.screenshot(None, return_img=True))
    p.close()
    return im.resize(size, Image.LANCZOS)


def sheet(ims, cols, title, sub, labels, pad=16, head=150, foot=92):
    w, h = ims[0].size
    rows = -(-len(ims) // cols)
    W, Ht = cols * w + (cols + 1) * pad, head + rows * (h + foot + pad)
    im = Image.new("RGB", (W, Ht), BG)
    d = ImageDraw.Draw(im)
    d.text((pad * 2, 28), title, font=font(44, True), fill=(255, 255, 255))
    d.text((pad * 2, 92), sub, font=font(25), fill=(185, 190, 215))
    for k, t in enumerate(ims):
        x, y = pad + (k % cols) * (w + pad), head + (k // cols) * (h + foot + pad)
        im.paste(t, (x, y))
        a, b = labels[k]
        d.text((x + w / 2, y + h + 8), a, font=font(29, True), fill=(255, 255, 255), anchor="ma")
        d.text((x + w / 2, y + h + 48), b, font=font(23), fill=(185, 190, 215), anchor="ma")
    return im


def legend_bar(im, stops, lo, hi, label, x, y, w=520, h=22):
    d = ImageDraw.Draw(im)
    bar = ramp(stops, np.linspace(0, 1, w))[None].repeat(h, 0)
    im.paste(Image.fromarray(bar), (x, y))
    d.text((x, y + h + 6), lo, font=font(21), fill=(185, 190, 215))
    d.text((x + w, y + h + 6), hi, font=font(21), fill=(185, 190, 215), anchor="ra")
    d.text((x + w / 2, y - 8), label, font=font(22, True), fill=(255, 255, 255), anchor="md")


# ------------------------------------------------------------------ geometry
_MESH = {}


def mesh(n=40):
    if n not in _MESH:
        _MESH[n] = curve.Mesh(n)
    return _MESH[n]


def hanson(m, a=math.pi / 4):
    P = m.P
    w = np.exp(1j * math.pi / 4)
    with np.errstate(divide="ignore", invalid="ignore"):
        X, Y = w * (P[:, 1] / P[:, 0]), w * (P[:, 2] / P[:, 0])
    pts = np.stack([X.real, Y.real, math.cos(a) * X.imag + math.sin(a) * Y.imag], 1)
    big = np.fmax(np.abs(X), np.abs(Y))
    big = np.where(np.isfinite(pts).all(1) & np.isfinite(big), big, 1e3)
    return np.nan_to_num(pts, posinf=0, neginf=0), big


def clipped(m, a=math.pi / 4, faces=None, cell=None, point=None, extra=None):
    """The part max(|X|, |Y|) < CUT of the slice, cut along a smooth curve, with colours."""
    pts, big = hanson(m, a)
    fk = (big[m.F] < 1e2).all(1) & (big[m.F].min(1) < CUT)
    if faces is not None:
        fk &= faces
    pd = poly(pts, m.F[fk])
    pd.point_data["big"] = big
    if cell is not None:
        pd.cell_data["c"] = cell[fk]
    if point is not None:
        pd.point_data["c"] = point
    if extra is not None:
        pd.point_data["f"] = extra
    return pd.clip_scalar(scalars="big", value=CUT, invert=True)


def patch_colors(m):
    """32 patches: hue from the (Z/4)^2 lift, lighter on the conjugate half."""
    c = np.zeros((len(m.F), 3), np.uint8)
    for p in range(32):
        h = (p % 16) / 16
        s, v = (0.9, 1.0) if p < 16 else (0.75, 0.78)
        c[m.patch == p] = (np.array(colorsys.hsv_to_rgb(h, s, v)) * 255).astype(np.uint8)
    return c


def cy_lengths(m):
    sys.path.insert(0, str(Path(__file__).parent))
    import k3
    from run_fillings import best_cy_metric
    k, G, key, s = best_cy_metric()
    return m.edge_lengths(G, k3.monomials(k), k), (k, key, s)


def vertex_curvature(m, el):
    K = m.angle_defects(el)
    A = m.face_areas(el)
    vA = np.zeros(len(m.P))
    np.add.at(vA, m.F.ravel(), np.repeat(A / 3, 3))
    Kv = K / vA
    # one round of smoothing over faces (angle defects are noisy at mesh scale)
    Kf = Kv[m.F].mean(1)
    acc = np.zeros(len(m.P))
    cnt = np.zeros(len(m.P))
    np.add.at(acc, m.F.ravel(), np.repeat(Kf, 3))
    np.add.at(cnt, m.F.ravel(), 1)
    return acc / cnt


# ------------------------------------------------------------------ figures
def slice_gallery():
    m = mesh(40)
    col = patch_colors(m)
    ims, labs = [], []
    for k, a in enumerate((0, math.pi / 4, math.pi / 2, 3 * math.pi / 4)):
        pd = clipped(m, a, cell=col)
        ims.append(shot([(pd, dict(scalars="c", rgb=True, smooth_shading=False))], (760, 760),
                        (3.2, -4.2, 2.6), zoom=1.25))
        labs.append((f"a = {['0', 'π/4', 'π/2', '3π/4'][k]}",
                     "projection angle of Im X, Im Y"))
    im = sheet(ims, 4, "A slice of the Fermat quartic K3: a genus-3 complex curve",
               "C = { z0⁴ + z1⁴ + z2⁴ = 0, z3 = 0 }.  32 coloured patches = 16 lifts of the "
               "upper half u-plane (bright) and their conjugates (dim), u = (z1/z0)⁴.", labs)
    im.save(VIS / "01_k3_slice.png", optimize=True)


def curvature():
    m = mesh(40)
    el_fs = m.edge_lengths()
    el_cy, info = cy_lengths(m)
    ims, labs = [], []
    Ks = [vertex_curvature(m, el_fs), vertex_curvature(m, el_cy)]
    lim = 2.5
    for K, name in zip(Ks, ("Fubini–Study of CP³", f"Ricci-flat K3 (k = {info[0]}, "
                                                    f"σ = {info[2]:.4f})")):
        pd = clipped(m, point=ramp(DIV, (K + lim) / (2 * lim)))
        ims.append(shot([(pd, dict(scalars="c", rgb=True))], (900, 900), (3.2, -4.2, 2.6),
                        zoom=1.25))
        labs.append((name, f"K from {K.min():.2f} to {K.max():.2f};  ∫K = −8π"))
    A_fs, A_cy = m.face_areas(el_fs), m.face_areas(el_cy)
    ratio = np.log(A_cy / A_fs)
    rv = np.zeros(len(m.P))
    cnt = np.zeros(len(m.P))
    np.add.at(rv, m.F.ravel(), np.repeat(ratio, 3))
    np.add.at(cnt, m.F.ravel(), 1)
    rv /= cnt
    q = float(np.abs(rv).max())
    pd = clipped(m, point=ramp(HEAT, (rv + q) / (2 * q)))
    ims.append(shot([(pd, dict(scalars="c", rgb=True))], (900, 900), (3.2, -4.2, 2.6),
                    zoom=1.25))
    labs.append(("Where the Ricci-flat metric moves area",
                 f"log(dA_CY / dA_FS) in [{rv.min():.2f}, {rv.max():.2f}], total equal"))
    im = sheet(ims, 3, "Gaussian curvature of the genus-3 curve in two Kähler metrics",
               "Blue K < 0, white K = 0, red K > 0 (clipped at ±2.5). Gauss–Bonnet fixes "
               "∫K = 2πχ = −8π; calibration fixes the area at 8π.", labs, foot=200)
    legend_bar(im, DIV, "−2.5", "+2.5", "Gaussian curvature K (left, middle)",
               60, im.size[1] - 62)
    legend_bar(im, HEAT, f"{-q:.2f}", f"+{q:.2f}", "log(dA_CY / dA_FS) (right)",
               im.size[0] - 580, im.size[1] - 62)
    im.save(VIS / "05_curvature_compare.png", optimize=True)


def tube(points, r, closed=True):
    pts = np.r_[points, points[:1]] if closed else points
    sp = pv.Spline(pts, max(len(pts) * 3, 50))
    return sp.tube(radius=r, n_sides=16)


def filling():
    B = np.load(RES / "fillings_best.npz")
    m = mesh(int(B["n_mesh"]))
    ims, labs = [], []
    for met, name in (("FS", "Fubini–Study"), ("CY", "Ricci-flat K3")):
        S = fl.Surface(m, B[f"{met}_el"])
        f = disk_function(S.dist_from, B[f"{met}_disk"], float(B[f"{met}_disk_c"]))
        r = S.filling(f, 0.0, want_geometry=True, n_src=400)
        pts, big = hanson(m)
        # smooth cut along f = 0: clip the already clipped slice once more
        full = clipped(m, point=ramp(HEAT, f / 1.8), extra=f)
        body = full.clip_scalar(scalars="f", value=0.0, invert=False)
        hole = full.clip_scalar(scalars="f", value=0.0, invert=True)
        ev = f[m.E]
        cut = np.flatnonzero((ev[:, 0] >= 0) != (ev[:, 1] >= 0))
        t = (-ev[cut, 0] / (ev[cut, 1] - ev[cut, 0]))[:, None]
        xyz = pts[m.E[cut, 0]] * (1 - t) + pts[m.E[cut, 1]] * t
        bmax = big[m.E[cut]].max(1)
        loop = r["_geom"]["loop"] - S.nv                 # iso nodes in boundary order
        items = [(body, dict(scalars="c", rgb=True)),
                 (hole, dict(color="#4a4f78", opacity=0.35, smooth_shading=False))]
        # draw the boundary circle in the pieces that lie inside the drawn region
        vis = np.r_[bmax[loop], bmax[loop[:1]]] < CUT
        lp = np.r_[xyz[loop], xyz[loop[:1]]]
        start = None
        for q in range(len(lp) + 1):
            on = q < len(lp) and vis[q]
            if on and start is None:
                start = q
            if not on and start is not None:
                if q - start > 2:
                    items.append((tube(lp[start:q], 0.016, closed=False),
                                  dict(color="#ffffff", specular=0.8)))
                start = None
        ims.append(shot(items, (980, 980), (3.2, -4.2, 2.6), zoom=1.25))
        labs.append((f"{name}: best filling found",
                     f"R = {r['R']:.3f},  boundary L = {r['L']:.2f},  Area(Ω) = "
                     f"{r['area']:.2f}"))
    im = sheet(ims, 2, "The cheapest genus-3 fillings found inside the K3 slice",
               "Ω = C minus an annealed disk (grey, see-through). Colour = distance from the disk. "
               "White = the boundary circle. The conjecture asks R ≥ 1.", labs, foot=200)
    legend_bar(im, HEAT, "0", "1.8+", "distance from the removed disk", 60, im.size[1] - 62)
    im.save(VIS / "07_best_filling.png", optimize=True)


def eh():
    """Eguchi-Hanson: exceptional sphere, calibrated caps and the hemisphere."""
    ims, labs = [], []
    for th0, lab in ((math.pi / 3, "cap past the midpoint"), (math.pi / 2, "hemisphere"),
                     (2 * math.pi / 3, "small cap")):
        sph = pv.Sphere(radius=1, theta_resolution=180, phi_resolution=120)
        P = np.asarray(sph.points)
        polar = np.arccos(np.clip(P[:, 2], -1, 1))      # 0 at the north pole
        inside = polar >= th0                           # disk from the south pole up to th0
        t = np.where(inside, (math.pi - polar) / (math.pi - th0 + 1e-9), 0)
        c = ramp(HEAT, 0.15 + 0.8 * t)
        c[~inside] = (55, 60, 95)
        sph.point_data["c"] = c
        items = [(sph, dict(scalars="c", rgb=True, opacity=1.0))]
        ring = np.stack([np.sin(th0) * np.cos(np.linspace(0, 2 * math.pi, 200)),
                         np.sin(th0) * np.sin(np.linspace(0, 2 * math.pi, 200)),
                         np.full(200, math.cos(th0))], 1)
        items.append((tube(ring, 0.022), dict(color="white")))
        for z in np.linspace(-0.9, math.cos(th0) - 0.1, 5):
            rr = math.sqrt(1 - z * z)
            fib = np.stack([1.003 * rr * np.cos(np.linspace(0, 2 * math.pi, 120)),
                            1.003 * rr * np.sin(np.linspace(0, 2 * math.pi, 120)),
                            np.full(120, 1.003 * z)], 1)
            items.append((tube(fib, 0.006), dict(color="#1b1d33")))
        ims.append(shot(items, (760, 760), (3.3, -3.6, 1.4), zoom=1.3))
        A = 2 * math.pi * (1 - math.cos(math.pi - th0))
        L = 2 * math.pi * math.sin(th0)
        R = 2 * math.pi * A / L ** 2
        valid = th0 <= math.pi / 2 + 1e-9
        labs.append((lab, f"R = {R:.3f}  " + ("valid filling" if valid else "has shortcuts")))
    im = sheet(ims, 3, "Eguchi–Hanson: the hemisphere is a calibrated complex curve",
               "The exceptional sphere of the Ricci-flat T*S² is round; holomorphic disks are its "
               "caps (fibre circles drawn dark). R ≥ 1 for every valid cap; = 1 only at the "
               "hemisphere.", labs)
    im.save(VIS / "11_eguchi_hanson.png", optimize=True)


def obstruction():
    """A filling with no 1-Lipschitz map to a round sphere: six domes on a wheel."""
    eps = math.pi / 7
    hues = [colorsys.hsv_to_rgb(k / 6, 0.85, 1.0) for k in range(6)]
    # left: the filling. Six tall domes over the sectors between x and the marked points
    nr, nt = 60, 60
    items, labels = [], []
    r, t = np.meshgrid(np.linspace(0, 1, nr), np.linspace(0, 1, nt), indexing="ij")
    wall = (np.clip(4 * r * (1 - r), 0, 1) * np.clip(4 * t * (1 - t), 0, 1)) ** 0.35
    for k in range(6):
        th = (k + t) * math.pi / 3
        g = pv.StructuredGrid(r * np.cos(th), r * np.sin(th), 0.62 * wall * r ** 0.3)
        items.append((g.extract_surface(algorithm="dataset_surface"),
                      dict(color=hues[k], opacity=0.62)))
    ang = np.arange(6) * math.pi / 3
    rim = np.linspace(0, 2 * math.pi, 240)[:-1]
    items.append((tube(np.c_[np.cos(rim), np.sin(rim), 0 * rim], 0.014), dict(color="white")))
    names = ["90°", "90° − ε", "90°", "90°", "90° + ε", "90°"]
    for k, a in enumerate(ang):
        line = np.linspace(0, 1, 12)[:, None] * [[math.cos(a), math.sin(a), 0]]
        items.append((tube(line, 0.014, closed=False),
                      dict(color="#ffe14a" if k in (1, 4) else "white")))
        items.append((pv.Sphere(radius=0.035, center=(math.cos(a), math.sin(a), 0)), dict(color="white")))
        labels.append(((1.24 * math.cos(a) - 0.06, 1.24 * math.sin(a), 0), names[k],
                       "#ffe14a" if k in (1, 4) else "white"))
    items.append((pv.Sphere(radius=0.05, center=(0, 0, 0)), dict(color="#ff3d7f")))
    left = shot(items, (980, 760), (1.5, -2.6, 3.6), zoom=1.16, labels=labels)
    # right: where the image y of x would have to be
    sph = pv.Sphere(radius=1, theta_resolution=240, phi_resolution=160)
    P = np.asarray(sph.points)
    p1 = np.array([math.cos(math.pi / 3), math.sin(math.pi / 3), 0])
    sph.point_data["ang"] = np.arccos(np.clip(P @ p1, -1, 1))
    lim = math.pi / 2 - eps
    items = [(sph.clip_scalar(scalars="ang", value=lim, invert=True),
              dict(color="#ffc428", scalars=None)),
             (sph.clip_scalar(scalars="ang", value=lim, invert=False),
              dict(color="#3f4a96", scalars=None))]
    labels = []
    items.append((tube(np.c_[np.cos(rim), np.sin(rim), 0 * rim], 0.012), dict(color="white")))
    for k, col in ((0, "#22e0ff"), (2, "#ff4fd8")):
        # points at 90 degrees from p_k: the great circle through the pole normal to p_k
        n = np.array([-math.sin(ang[k]), math.cos(ang[k]), 0])
        circ = 1.004 * (np.cos(rim)[:, None] * n + np.sin(rim)[:, None] * [[0, 0, 1]])
        items.append((tube(circ, 0.014), dict(color=col)))
    for k, a in enumerate(ang):
        q = np.array([math.cos(a), math.sin(a), 0])
        items.append((pv.Sphere(radius=0.04, center=1.01 * q), dict(color="white")))
        labels.append((1.17 * q, f"p{'₀₁₂₃₄₅'[k]}", "#ffe14a" if k == 1 else "white"))
    items.append((pv.Sphere(radius=0.06, center=(0, 0, 1.01)), dict(color="#ff3d7f")))
    labels.append(((0, 0, 1.2), "pole", "#ff8fb4"))
    right = shot(items, (980, 760), (1.9, 3.0, 2.3), zoom=1.3, labels=labels)
    im = sheet([left, right], 2, "Some fillings have no map to a round sphere",
               "If a map to the sphere does not stretch distances and wraps the boundary round a "
               "great circle, it also has to place the point x (pink).",
               [("A filling: six tall domes on a wheel",
                 "Distances from x to six boundary points. No path beats the boundary circle."),
                ("The image of x has nowhere to go",
                 "Cyan: 90° from p₀, p₃. Magenta: 90° from p₂, p₅. Yellow: near enough to p₁.")])
    im.save(VIS / "14_no_map_obstruction.png", optimize=True)


def gif():
    m = mesh(32)
    col = patch_colors(m)
    frames = []
    for k in range(40):
        a = 2 * math.pi * k / 40
        pd = clipped(m, a, cell=col)
        fr = shot([(pd, dict(scalars="c", rgb=True, smooth_shading=False))], (520, 520),
                  (3.2 * math.cos(a / 2), -4.2, 2.6), zoom=1.25, scale=1)
        frames.append(fr.convert("P", palette=Image.ADAPTIVE, colors=200))
    frames[0].save(VIS / "k3_slice_spin.gif", save_all=True, append_images=frames[1:],
                   duration=90, loop=0, optimize=True)


def tri_model(pd, path, smooth):
    """Write a coloured pyvista surface; flat colours need vertices split per triangle."""
    import trimesh
    pd = pd.extract_surface(algorithm="dataset_surface").triangulate()
    F = np.asarray(pd.faces).reshape(-1, 4)[:, 1:]
    V = np.asarray(pd.points)
    if smooth:
        C = np.asarray(pd.point_data["c"])
    else:
        C = np.repeat(np.asarray(pd.cell_data["c"]), 3, 0)
        V, F = V[F].reshape(-1, 3), np.arange(3 * len(F)).reshape(-1, 3)
    tm = trimesh.Trimesh(V, F, vertex_colors=np.c_[C, np.full(len(C), 255)], process=False)
    for q in path if isinstance(path, list) else [path]:
        tm.export(q)


def models():
    import trimesh
    out = VIS / "models"
    out.mkdir(exist_ok=True)
    m = mesh(32)
    tri_model(clipped(m, cell=patch_colors(m)), out / "k3_slice_patches.glb", False)
    el, _ = cy_lengths(m)
    K = vertex_curvature(m, el)
    tri_model(clipped(m, point=ramp(HEAT, (K - K.min()) / (K.max() - K.min()))),
              [out / "k3_slice_curvature.glb", out / "k3_slice_curvature.stl"], True)
    B, mb = np.load(RES / "fillings_best.npz"), mesh(36)
    f = disk_function(fl.Surface(mb, B["CY_el"]).dist_from, B["CY_disk"],
                      float(B["CY_disk_c"]))
    tri_model(clipped(mb, faces=(f[mb.F] >= 0).all(1), point=ramp(HEAT, f / 1.8)),
              out / "k3_best_filling.glb", True)
    sph = pv.Sphere(radius=1, theta_resolution=120, phi_resolution=80)
    P = np.asarray(sph.points)
    Fs = np.asarray(sph.faces).reshape(-1, 4)[:, 1:]
    lower = P[:, 2] <= 1e-9
    cc = np.where(lower[:, None], ramp(HEAT, 0.2 + 0.7 * (-P[:, 2]).clip(0, 1)), 70)
    tm = trimesh.Trimesh(P, Fs, vertex_colors=np.c_[cc, np.full(len(cc), 255)], process=False)
    tm.export(out / "eguchi_hanson_hemisphere.glb")
    print("models written")


if __name__ == "__main__":
    VIS.mkdir(parents=True, exist_ok=True)
    todo = sys.argv[1:] or ["slice_gallery", "curvature", "filling", "eh", "obstruction", "gif",
                            "models"]
    for f in todo:
        globals()[f]()
        print("done", f, flush=True)
