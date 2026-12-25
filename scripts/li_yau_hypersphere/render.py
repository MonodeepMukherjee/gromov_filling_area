"""3D renders, animations and models for the Li-Yau / hypersphere study.

    python3 scripts/li_yau_hypersphere/render.py [gallery|orbit|fillings|crofton|landscape|models]

Needs pyvista (off-screen OpenGL), pillow, trimesh. Surfaces in S^3 are drawn by stereographic
projection, which preserves angles but not sizes.
"""
from __future__ import annotations

import colorsys
import math
import os
import sys
from pathlib import Path

os.environ.setdefault("OMP_NUM_THREADS", "2")

import numpy as np
import pyvista as pv
from PIL import Image, ImageDraw, ImageFont

import hypersphere as H

ROOT = Path(__file__).resolve().parents[2]
VIS = ROOT / "visualizations" / "li_yau_hypersphere"
PI = math.pi
BG = (13, 14, 26)
STOPS = np.array([[255, 60, 120], [255, 140, 30], [255, 214, 50], [40, 215, 130], [20, 190, 240],
                  [90, 90, 255], [200, 60, 240], [255, 60, 120]], float)
HEAT = np.array([[60, 30, 160], [30, 110, 245], [10, 200, 215], [70, 225, 110], [255, 215, 40],
                 [255, 115, 40], [245, 40, 110]], float)


def ramp(stops, t):
    t = np.clip(t, 0, 1) * (len(stops) - 1)
    return np.stack([np.interp(t, np.arange(len(stops)), stops[:, k]) for k in range(3)],
                    -1).astype(np.uint8)


def font(size, bold=False):
    import matplotlib
    name = "DejaVuSans-Bold.ttf" if bold else "DejaVuSans.ttf"
    return ImageFont.truetype(str(Path(matplotlib.get_data_path()) / "fonts/ttf" / name), size)


def poly(P, F):
    return pv.PolyData(P, np.hstack([np.full((len(F), 1), 3), F]).ravel())


def shot(items, size, cam, zoom=1.0, scale=2, bounds=None):
    """items: list of (mesh, options). Returns a PIL image, rendered at scale x and reduced."""
    p = pv.Plotter(off_screen=True, window_size=(size[0] * scale, size[1] * scale),
                   lighting="none")
    p.set_background(tuple(c / 255 for c in BG))
    for pos, inten, col in (((4, -5, 7), 0.85, "white"), ((-6, -2, 3), 0.45, "#bcd0ff"),
                            ((1, 6, -4), 0.35, "#ffd0e8")):
        p.add_light(pv.Light(position=pos, focal_point=(0, 0, 0), intensity=inten, color=col))
    p.add_light(pv.Light(light_type="headlight", intensity=0.25))
    for m, o in items:
        o = dict(smooth_shading=True, specular=0.55, specular_power=35, ambient=0.18,
                 diffuse=0.85) | o
        p.add_mesh(m, **o)
    p.camera_position = [cam, (0, 0, 0), (0, 0, 1)]
    p.reset_camera(bounds=bounds)
    p.camera.zoom(zoom)
    im = Image.fromarray(p.screenshot(None, return_img=True))
    p.close()
    return im.resize(size, Image.LANCZOS)


def sheet(ims, cols, title, sub, labels, pad=16, head=150, foot=92, notes=None):
    w, h = ims[0].size
    rows = -(-len(ims) // cols)
    W, Ht = cols * w + (cols + 1) * pad, head + rows * (h + foot + pad)
    im = Image.new("RGB", (W, Ht), BG)
    d = ImageDraw.Draw(im)
    d.text((pad * 2, 28), title, font=font(46, True), fill=(255, 255, 255))
    d.text((pad * 2, 94), sub, font=font(26), fill=(185, 190, 215))
    for k, t in enumerate(ims):
        x, y = pad + (k % cols) * (w + pad), head + (k // cols) * (h + foot + pad)
        im.paste(t, (x, y))
        a, b = labels[k]
        d.text((x + w / 2, y + h + 8), a, font=font(30, True), fill=(255, 255, 255), anchor="ma")
        d.text((x + w / 2, y + h + 48), b, font=font(24), fill=(185, 190, 215), anchor="ma")
    return im


def best_pole(X, seed=0):
    """Point of S^3 far from the surface: projecting from it keeps the picture compact."""
    from scipy.spatial import cKDTree
    C = H.unit(np.random.default_rng(seed).normal(size=(6000, 4)))
    dist, _ = cKDTree(X).query(C)
    return C[np.argmax(dist)]


def to_pole(X, c):
    """Orthogonal map taking c to (0, 0, 0, -1), the centre of projection."""
    v = c - np.array([0, 0, 0, -1.0])
    n = v @ v
    return X if n < 1e-14 else X - 2 * np.outer(X @ v, v) / n


def lawson_view(g, N=32):
    X, F, lab, _ = H.lawson(g, N)
    # the pole (e1 + e2)/sqrt2 on the circle C1 lies midway between two of its four points on xi
    P = H.stereo(to_pole(X, np.array([1, 1, 0, 0]) / math.sqrt(2)))
    s = np.arctan2(X[:, 3], X[:, 2]) / (2 * PI) % 1.0
    c = ramp(STOPS, s).astype(float)
    r = np.hypot(X[:, 0], X[:, 1])[:, None]              # lighten towards the circle C1
    k = 0.25 * r ** 3 + 0.7 * r ** 40
    c = c * (1 - k) + 255 * k
    # principal axis of the picture along z
    ev, U = np.linalg.eigh(np.cov(P.T))
    P = (P - P.mean(0)) @ U[:, [2, 1, 0]]
    P /= np.abs(P).max()
    return X, F, P, c.astype(np.uint8), lab


def colored(P, F, c):
    m = poly(P, F)
    m["rgb"] = c
    return m


def gallery():
    ims, labs = [], []
    import json
    res = {r["genus"]: r for r in json.loads(
        (ROOT / "results/li_yau_hypersphere/lawson.json").read_text())}
    for g in (1, 2, 3, 4, 6, 9):
        X, F, P, c, lab = lawson_view(g, 32)
        ims.append(shot([(colored(P, F, c), dict(scalars="rgb", rgb=True))], (900, 760),
                        (1.5, -2.6, 2.3), 1.35))
        a = res[g]["area_extrapolated"]
        labs.append((f"genus {g}", f"area {a:.3f}  =  {a / (8 * PI):.3f} × 8π"))
    im = sheet(ims, 3, "Lawson minimal surfaces ξ(g,1) in the hypersphere S³",
               "Computed by area minimisation in S³, shown by stereographic projection. "
               "Colour = angle around one core circle.", labs)
    im.save(VIS / "01_lawson_gallery.png", optimize=True)
    X, F, P, c, _ = lawson_view(4, 24)
    fr = []
    for k in range(36):
        t = 2 * PI * k / 36
        fr.append(shot([(colored(P, F, c), dict(scalars="rgb", rgb=True))], (520, 460),
                       (3 * math.cos(t), 3 * math.sin(t), 2.1), 1.3, 2,
                       bounds=(-1, 1, -1, 1, -1, 1)))
    gif(fr, VIS / "lawson_genus4_spin.gif", 70)


def gif(fr, path, ms):
    pal = fr[len(fr) // 2].quantize(255, dither=Image.Dither.NONE)
    q = [f.quantize(palette=pal, dither=Image.Dither.FLOYDSTEINBERG) for f in fr]
    q[0].save(path, save_all=True, append_images=q[1:], duration=ms, loop=0, optimize=True)


def orbit():
    X, F, P0, c, _ = lawson_view(2, 48)
    A0 = H.triangle_areas(X, F).sum()
    d = H.unit(np.array([0.55, 0.25, 0.75, 0.3]))
    ims, labs = [], []
    pole = np.array([1, 1, 0, 0]) / math.sqrt(2)
    ev, U = np.linalg.eigh(np.cov(H.stereo(to_pole(X, pole)).T))
    for t in (0, 0.2, 0.38, 0.55):
        Y = H.mobius(X, t * d) if t else X
        A = H.triangle_areas(Y, F).sum()
        # conformal factor of the Moebius map shows where the area is concentrated
        lam = (1 - t * t) / (1 + 2 * t * (X @ d) + t * t)
        col = ramp(HEAT, 0.5 + np.log2(lam) / 5)
        P = H.stereo(to_pole(Y, pole)) @ U[:, [2, 1, 0]]
        P = P - (P.max(0) + P.min(0)) / 2
        P /= np.abs(P).max()
        ims.append(shot([(colored(P, F, col), dict(scalars="rgb", rgb=True))], (760, 700),
                        (0.6, -3.4, 1.0), 1.3))
        labs.append((f"|a| = {t:.2f}", f"area {A:.3f}  ({100 * A / A0:.1f}% of the maximum)"))
    im = sheet(ims, 4, "Hypersphere optimisation: Möbius images of the genus-2 surface",
               "Conformal volume = largest area over all Möbius maps of S³. The maximum is at the "
               "centre a = 0. Colour = log of the conformal factor (violet small, red large).",
               labs)
    im.save(VIS / "02_moebius_orbit.png", optimize=True)


def boundary_tube(r=0.016):
    t = np.linspace(0, 2 * PI, 241)
    return pv.Spline(np.stack([np.cos(t), np.sin(t), 0 * t], 1), 480).tube(radius=r, n_sides=24)


def fill_colors(X, lo=0.0, hi=1.0):
    """Colour by height |z| over the flat hemisphere, on a square-root scale."""
    return ramp(HEAT, np.sqrt(np.abs(X[:, 2]) / 0.95))


def descent_frames(h, height=0.62):
    X, F, bd = H.handle_filling(h, height=height)
    rec = []
    Y, hist = H.descend(X, F, bd, stages=4, iters=120, record=rec)
    return X, F, bd, rec, hist


RIM = dict(color="#ffffff", ambient=0.9, specular=0.2)


def fillings():
    ims, labs = [], []
    for h in (2, 4):
        X, F, bd, rec, hist = descent_frames(h)
        r = hist / (2 * PI)
        lv = r[0] - (r[0] - r[-1]) * np.array([0, 0.45, 0.8, 0.97])
        for v in lv:
            k = int(np.argmax(r <= v + 1e-12))
            P = H.stereo(rec[k])
            ims.append(shot([(colored(P, F, fill_colors(rec[k])), dict(scalars="rgb", rgb=True)),
                             (boundary_tube(), RIM)], (760, 600), (0.9, -2.7, 1.9), 1.45,
                            bounds=(-1, 1, -1, 1, 0, 0.6)))
            labs.append((f"genus {h},  step {k}", f"area = {r[k]:.4f} × 2π"))
    im = sheet(ims, 4, "Fillings of a great circle in S³ under area descent",
               "White: the boundary circle, length 2π. The flat disc is the hemisphere. "
               "Handles shrink and the area falls towards 2π, never below it. "
               "Colour = height above the hemisphere.", labs)
    im.save(VIS / "03_filling_descent.png", optimize=True)
    X, F, bd, rec, hist = descent_frames(3)
    # straight interpolation between descent steps; every frame is itself a filling of the circle
    sm = np.r_[np.zeros(5), np.linspace(0, 3, 26)[1:], np.linspace(3, 12, 14)[1:],
               np.full(8, 12.0)]
    fr = []
    for q in sm:
        k = min(int(q), len(rec) - 2)
        Z = H.unit((1 - (q - k)) * rec[k] + (q - k) * rec[k + 1])
        im = shot([(colored(H.stereo(Z), F, fill_colors(Z)), dict(scalars="rgb", rgb=True)),
                   (boundary_tube(), RIM)],
                  (600, 460), (0.9, -2.7, 1.9), 1.35, bounds=(-1, 1, -1, 1, 0, 0.6))
        ImageDraw.Draw(im).text(
            (18, 14), f"genus 3   area = {H.triangle_areas(Z, F).sum() / (2 * PI):.4f} × 2π",
            font=font(22, True), fill=(255, 255, 255))
        fr.append(im)
    gif(fr, VIS / "filling_descent_genus3.gif", 90)


def crofton():
    X, F, bd = H.handle_filling(3, height=0.6)
    P = H.stereo(X)
    items = [(colored(P, F, fill_colors(X)), dict(scalars="rgb", rgb=True, opacity=1.0)),
             (boundary_tube(0.02), RIM)]
    rng = np.random.default_rng(11)
    cnt, k = [], 0
    while k < 9:
        uv = H.random_codim2(1, 4, rng)
        q = np.linalg.svd(uv[0])[2][2:]                # orthonormal basis of the great circle
        t = np.linspace(0, 2 * PI, 721)
        Q = H.stereo(np.cos(t)[:, None] * q[0] + np.sin(t)[:, None] * q[1])
        if np.abs(Q).max() > 2.6:
            continue
        n = int(H.crossings(X, F, uv)[0])
        if n == 1 and cnt.count(1) >= 4:
            continue
        cnt.append(n)
        rgb = colorsys.hsv_to_rgb(k / 9, 0.75, 1.0)
        items.append((pv.Spline(Q, 1400).tube(radius=0.0085, n_sides=14),
                      dict(color=rgb, ambient=0.5)))
        hit = piercings(X, F, uv[0])
        assert len(hit) == n
        for h in H.stereo(hit):
            items.append((pv.Sphere(radius=0.034, center=h), dict(color="#ffffff", ambient=0.6)))
        k += 1
    im = shot(items, (1800, 1300), (1.9, -3.4, 2.3), 1.5, bounds=(-1.3, 1.3, -1.3, 1.3, -1, 1))
    out = Image.new("RGB", (1800, 1480), BG)
    out.paste(im, (0, 180))
    d = ImageDraw.Draw(out)
    d.text((40, 28), "Why no filling inside a hypersphere beats the hemisphere", font=font(46, True),
           fill="white")
    d.text((40, 96), "Almost every great circle links the boundary (white), so it must pierce the "
           "filling at least once. White dots: piercings.", font=font(25), fill=(185, 190, 215))
    d.text((40, 132), f"Piercings of the 9 circles shown: {', '.join(map(str, sorted(cnt)))} "
           "(always odd).   Area = 2π × average number of piercings ≥ 2π.", font=font(25),
           fill=(185, 190, 215))
    out.save(VIS / "04_crofton_linking.png", optimize=True)


def piercings(X, F, uv):
    s = X @ uv.T
    a, b, c = s[F[:, 0]], s[F[:, 1]], s[F[:, 2]]

    def cr(p, q):
        return p[:, 0] * q[:, 1] - p[:, 1] * q[:, 0]
    w = np.stack([cr(b, c), cr(c, a), cr(a, b)], 1)
    i = (w > 0).all(1) | (w < 0).all(1)
    w = np.abs(w[i])
    return H.unit((w[:, :, None] * X[F[i]]).sum(1))


def landscape():
    """Area of Moebius images over 2D slices of the ball: two Lawson surfaces, one flat torus."""
    ims, labs = [], []
    X, F, _, _ = H.lawson(2, 32)
    w = H.vertex_weights(X, F)
    X5, F5, _, _ = H.lawson(5, 32)
    w5 = H.vertex_weights(X5, F5)
    K, c2, A = H.torus_map(2.4j)
    T = H.torus_points(K, c2, 96)
    wt = np.full(len(T), A / len(T))
    e = np.eye(4)
    i, j = np.argsort(-c2)[:2]
    cases = [("Lawson genus 2", X, w, e[0], e[2]), ("Lawson genus 5", X5, w5, e[2], e[3]),
             ("flat torus τ = 2.4i", T, wt, np.eye(6)[i], np.eye(6)[j])]
    r = np.linspace(0, 0.86, 70)
    th = np.linspace(0, 2 * PI, 181)
    for name, Z, wz, u, v in cases:
        E = np.array([[H.mobius_area(q * (math.cos(t) * u + math.sin(t) * v), Z, wz)[0]
                       for t in th] for q in r[::2]])
        rr = r[::2]
        Pz = (E - 4 * PI) / (8 * PI - 4 * PI)
        gx, gy = rr[:, None] * np.cos(th), rr[:, None] * np.sin(th)
        S = pv.StructuredGrid(gx, gy, Pz * 0.95)
        lo, hi = E.min(), E.max()
        S["rgb"] = ramp(HEAT, (E.T.ravel() - lo) / (hi - lo))
        items = [(S, dict(scalars="rgb", rgb=True))]
        for q in np.linspace(lo, hi, 12)[1:-1]:
            S["e"] = E.T.ravel()
            co = S.contour([q], scalars="e")
            if co.n_points:
                items.append((co.tube(radius=0.0035), dict(color="white", opacity=0.75)))
        m = np.unravel_index(np.argmax(E), E.shape)
        for sg in ((1, -1) if m[0] else (1,)):               # area is even in a for these three
            items.append((pv.Sphere(radius=0.028, center=(sg * gx[m], sg * gy[m],
                                                          Pz[m] * 0.95 + 0.02)),
                          dict(color="white", ambient=0.6)))
        ims.append(shot(items, (820, 720), (1.3, -2.2, 1.9), 1.12))
        labs.append((name, f"slice maximum {hi:.3f} at |a| = {rr[m[0]]:.2f}"))
    im = sheet(ims, 3, "Area landscapes on the ball of Möbius maps",
               "Height and colour = area of the Möbius image over a 2D slice of the ball, "
               "|a| ≤ 0.86. White dots = maxima of the slice.", labs)
    im.save(VIS / "05_moebius_landscape.png", optimize=True)


def models():
    import trimesh
    out = VIS / "models"
    out.mkdir(exist_ok=True)

    def save(name, P, F, c, stl):
        m = trimesh.Trimesh(P, F, vertex_colors=np.c_[c, np.full(len(c), 255)], process=False)
        m.export(out / f"{name}.glb")
        if stl:
            m.export(out / f"{name}.stl")
        print(name, len(F), "watertight" if m.is_watertight else "open")
    for g in (1, 2, 3, 4, 6, 9):
        X, F, P, c, _ = lawson_view(g, 24 if g < 6 else 16)
        save(f"lawson_genus{g}", P, F, c, g in (2, 4))
    for h in (1, 2, 3, 4):
        X, F, bd, rec, hist = descent_frames(h)
        save(f"filling_genus{h}_start", H.stereo(X), F, fill_colors(X), h == 3)
        k = int(np.argmax(hist <= hist[0] - 0.8 * (hist[0] - hist[-1])))
        save(f"filling_genus{h}_descending", H.stereo(rec[k]), F, fill_colors(rec[k]), False)


if __name__ == "__main__":
    VIS.mkdir(parents=True, exist_ok=True)
    todo = sys.argv[1:] or ["gallery", "orbit", "fillings", "crofton", "landscape", "models"]
    for f in todo:
        globals()[f]()
        print("done", f, flush=True)
