"""Figure 0: the punctured Klein quartic in space, next to the hemisphere with the same rim.

Path tracing with Mitsuba 3 (optional dependency: pip install mitsuba) of the surface written by
sculpture.py.  Colours are those of figure 1.  The picture shows the topology and the pattern;
lengths in space are not those of any metric studied here.

    python3 sculpture.py
    python3 ../memguard.py --max-gb 3 -- python3 render_surface.py --spp 400
"""
import argparse
import math
import tempfile
import time

import numpy as np
from scipy.spatial import cKDTree

from fig_tessellation import palette
from look import HUES, INK2, footer, heading, plt, rgb, save
from round_hole import OUT
from sculpture import gradient, project
from tiling import Tiling

PI = math.pi
HOLE, SEAM, RIM = .33, .0095, .028
DOME = np.array([2.02, -1.30])                                # where the hemisphere stands
VIEW = np.array([-.08, -.90, .43])                            # direction towards the camera


def linear(c):
    c = np.asarray(c, float)
    return np.where(c <= .04045, c / 12.92, ((c + .055) / 1.055) ** 2.4)


def srgb(a):
    a = np.clip(a, 0, None)
    a = np.where(a <= .0031308, 12.92 * a, 1.055 * np.maximum(a, 1e-9) ** (1 / 2.4) - .055)
    return np.clip(a, 0, 1)


def punch(x, nor, tri, cell, c, rad):
    """Remove the ball |p - c| < rad; triangles are cut along the sphere.  Returns the rim loop."""
    d = np.linalg.norm(x - c, axis=1) - rad
    v, n, out, lab, cut, seg = list(x), list(nor), [], [], {}, {}

    def mid(i, j):
        k = (min(i, j), max(i, j))
        if k not in cut:
            t = d[i] / (d[i] - d[j])
            p = x[i] + t * (x[j] - x[i])
            m = nor[i] + t * (nor[j] - nor[i])
            cut[k] = len(v)
            v.append(c + (p - c) * rad / np.linalg.norm(p - c))
            n.append(m / np.linalg.norm(m))
        return cut[k]
    for t, ce in zip(tri, cell):
        keep = d[t] >= 0
        if keep.all():
            out.append(tuple(t))
            lab.append(ce)
        elif keep.any():
            i = next(i for i in range(3) if keep[i] and not keep[i - 1])
            a, b, e = (t[(i + q) % 3] for q in range(3))    # a stays, e goes
            if keep[(i + 1) % 3]:
                p, q = mid(b, e), mid(a, e)
                out += [(a, b, p), (a, p, q)]
                lab += [ce, ce]
            else:
                p, q = mid(a, b), mid(a, e)
                out.append((a, p, q))
                lab.append(ce)
            seg[p] = q
    loop = [next(iter(seg))]
    while seg[loop[-1]] != loop[0]:
        loop.append(seg[loop[-1]])
    return np.array(v), np.array(n), np.array(out), np.array(lab), loop


def tube(p, rad, closed, m=12):
    p = np.asarray(p, float)
    t = np.roll(p, -1, 0) - np.roll(p, 1, 0)
    if not closed:
        t[0], t[-1] = p[1] - p[0], p[-1] - p[-2]
    t /= np.linalg.norm(t, axis=1)[:, None]
    a = np.cross(t, min(np.eye(3), key=lambda e: np.abs(t @ e).max()))     # no frame flips
    a /= np.linalg.norm(a, axis=1)[:, None]
    b, ang, k = np.cross(t, a), 2 * PI * np.arange(m) / m, len(p)
    n = np.cos(ang)[None, :, None] * a[:, None] + np.sin(ang)[None, :, None] * b[:, None]
    i, q = np.meshgrid(np.arange(k if closed else k - 1), np.arange(m), indexing="ij")
    i, q, j, s = i.ravel(), q.ravel(), (i.ravel() + 1) % k, (q.ravel() + 1) % m
    f = np.r_[np.c_[i * m + q, j * m + q, j * m + s], np.c_[i * m + q, j * m + s, i * m + s]]
    return (p[:, None] + rad * n).reshape(-1, 3), n.reshape(-1, 3), f


def turn(d, az, el, roll):
    """Rotation taking the unit vector d to azimuth az and elevation el, then a roll about it."""
    a = np.array([math.cos(el) * math.cos(az), math.cos(el) * math.sin(az), math.sin(el)])

    def cross(v):
        return np.array([[0, -v[2], v[1]], [v[2], 0, -v[0]], [-v[1], v[0], 0]])
    k, u = cross(np.cross(d, a)), cross(a)
    r = np.eye(3) + k + k @ k / (1 + d @ a)
    return (np.eye(3) + math.sin(roll) * u + (1 - math.cos(roll)) * u @ u) @ r


def finer(x, tri, cell, seams):
    """Split every triangle in four; the new vertices are moved onto the smooth surface."""
    ends = np.sort(np.concatenate([tri[:, [0, 1]], tri[:, [1, 2]], tri[:, [2, 0]]]), 1)
    edge, inv = np.unique(ends, axis=0, return_inverse=True)
    a, b, c = (inv.ravel().reshape(3, -1) + len(x))
    p, q, r = tri.T
    key = {tuple(e): i + len(x) for i, e in enumerate(edge)}
    half = np.array([[key[min(u, v), max(u, v)] for u, v in zip(s[:-1], s[1:])] for s in seams])
    new = np.empty((len(seams), 2 * seams.shape[1] - 1), int)
    new[:, ::2], new[:, 1::2] = seams, half
    x = np.r_[x, project(x[edge].mean(1))]
    tri = np.concatenate([np.c_[p, a, c], np.c_[a, q, b], np.c_[c, b, r], np.c_[a, b, c]])
    return x, tri, np.tile(cell, 4), new


def geometry(az, el, roll, lean):
    """All pieces as (vertices, normals, faces, material)."""
    z = np.load(OUT / "sculpture.npz")
    x, tri, cell, seams = (z[k].astype(float if k == "x" else int)
                           for k in ("x", "tri", "cell", "seams"))
    x, tri, cell, seams = finer(*finer(project(x), tri, cell, seams))
    nor = gradient(x)
    nor /= np.linalg.norm(nor, axis=1)[:, None]
    hole, colours = int(z["hole"]), palette(Tiling())[z["heptagon"]]
    on = np.zeros(len(x), bool)
    on[seams.ravel()] = True
    own = np.unique(tri[cell == hole])
    c = own[cKDTree(x[own[on[own]]]).query(x[own])[0].argmax()]   # most central point of the tile
    corner = -np.array([1, 1, 1]) / math.sqrt(3)
    d = corner + lean * nor[c]
    rot = turn(d / np.linalg.norm(d), math.radians(az), math.radians(el), math.radians(roll))
    x, nor = x @ rot.T, nor @ rot.T
    ctr = x[c].copy()
    curves = [x[s][np.linalg.norm(x[s] - ctr, axis=1) > HOLE] for s in seams]
    x, nor, tri, cell, loop = punch(x, nor, tri, cell, ctr, HOLE)
    floor = x[:, 2].min()
    parts = []
    for t in range(24):
        u, inv = np.unique(tri[cell == t], return_inverse=True)
        parts.append((x[u], nor[u], inv.reshape(-1, 3), ("glaze", colours[t])))
    for s in curves:
        if len(s) > 1:
            parts.append((*tube(s, SEAM, False), ("matte", (.97, .965, .95))))
    rim = x[loop]
    rad = np.linalg.norm(rim - rim.mean(0), axis=1).mean()
    parts.append((*tube(rim, RIM, True, 20), ("gold", None)))
    base = np.array([*DOME, floor + RIM])
    th, ph = np.linspace(0, PI / 2, 80), 2 * PI * np.arange(200) / 200
    sph = np.stack([np.cos(th)[:, None] * np.cos(ph), np.cos(th)[:, None] * np.sin(ph),
                    np.sin(th)[:, None] * np.ones(200)], -1).reshape(-1, 3)
    i, q = (a.ravel() for a in np.meshgrid(np.arange(79), np.arange(200), indexing="ij"))
    s = (q + 1) % 200
    f = np.r_[np.c_[i * 200 + q, i * 200 + s, (i + 1) * 200 + s],
              np.c_[i * 200 + q, (i + 1) * 200 + s, (i + 1) * 200 + q]]
    parts.append((base + rad * sph, sph, f, ("glaze", (.93, .945, .97))))
    for j in range(7):                                      # great semicircles, one hue each
        a, t = PI * j / 7 + .18, np.linspace(0, PI, 90)
        arc = np.c_[np.cos(t) * math.cos(a), np.cos(t) * math.sin(a), np.sin(t)]
        parts.append((*tube(base + rad * 1.004 * arc, .0085, False),
                      ("matte", rgb(HUES[(j + 1) % 8]))))
    t = 2 * PI * np.arange(200) / 200
    parts.append((*tube(base + rad * np.c_[np.cos(t), np.sin(t), 0 * t], RIM, True, 20),
                  ("gold", None)))
    return parts, floor, rad


def camera(parts, w, h, box=(.035, .845, .175, .94)):
    """Camera so that everything fits the box (left, right, top, bottom, as image fractions)."""
    pts = np.concatenate([p[0] for p in parts])
    v = VIEW / np.linalg.norm(VIEW)
    right = np.cross([0, 0, 1], v)
    right /= np.linalg.norm(right)
    up, dist = np.cross(v, right), 13.
    target, tan = np.zeros(3), .3
    for _ in range(60):
        q = pts - target - dist * v
        depth = -q @ v
        x, y = q @ right / depth, q @ up / depth            # tangents of the viewing angles
        x0, x1, y0, y1 = x.min(), x.max(), y.min(), y.max()
        tan = max((x1 - x0) / (box[1] - box[0]) / 2, (y1 - y0) / (box[3] - box[2]) / 2 * w / h)
        cx = (x0 + x1) / 2 - (box[0] + box[1] - 1) * tan
        cy = (y0 + y1) / 2 + (box[2] + box[3] - 1) * tan * h / w
        target = target + dist * (cx * right + cy * up)

    def project(p):
        q = np.asarray(p, float) - target - dist * v
        d = -q @ v
        return .5 + q @ right / d / tan / 2, .5 - q @ up / d / tan / 2 * w / h
    look = dict(origin=[float(t) for t in target + dist * v], target=[float(t) for t in target],
                up=[0, 0, 1])
    return look, math.degrees(2 * math.atan(tan)), project


def scene(mi, parts, floor):
    tf = mi.ScalarTransform4f

    def colour(c):
        return {"type": "rgb", "value": [float(v) for v in linear(c)]}

    def material(kind, c):
        if kind == "gold":
            return {"type": "roughconductor", "material": "Au", "alpha": .14}
        if kind == "matte":
            return {"type": "twosided", "b": {"type": "diffuse", "reflectance": colour(c)}}
        return {"type": "twosided", "b": {"type": "principled", "base_color": colour(c),
                                          "roughness": .26, "specular": .55, "clearcoat": .7,
                                          "clearcoat_gloss": .93}}

    def lamp(origin, target, size, power):
        return {"type": "rectangle",
                "to_world": tf().look_at(origin=origin, target=target, up=[0, 0, 1]).scale(size),
                "emitter": {"type": "area", "radiance": {"type": "rgb", "value": power}}}
    out = {"type": "scene", "integrator": {"type": "path", "max_depth": 9},
           "sky": {"type": "constant", "radiance": {"type": "rgb", "value": [.76, .775, .80]}},
           "floor": {"type": "rectangle", "to_world": tf().translate([0, 0, floor]).scale(60),
                     "bsdf": {"type": "diffuse", "reflectance": colour((.93, .935, .95))}},
           "key": lamp([-3.6, -5.2, 6.8], [0, 0, 0], 1.7, [9.2, 8.8, 8.2]),
           "fill": lamp([6.5, -3, 4], [0, 0, 0], 1.4, [2.8, 3.3, 4.2]),
           "back": lamp([1, 6, 5], [0, 0, .3], 1.8, [4.4, 4.4, 4.8])}
    with tempfile.TemporaryDirectory() as tmp:
        for i, (v, n, f, (kind, c)) in enumerate(parts):
            name = f"{tmp}/{i}.ply"
            write_ply(name, v, n, f)
            out[f"part{i}"] = {"type": "ply", "filename": name, "bsdf": material(kind, c)}
        return mi.load_dict(out)


def write_ply(name, v, n, f):
    head = ["ply", "format binary_little_endian 1.0", f"element vertex {len(v)}"]
    head += [f"property float {p}" for p in ("x", "y", "z", "nx", "ny", "nz")]
    head += [f"element face {len(f)}", "property list uchar int vertex_indices", "end_header\n"]
    faces = np.empty(len(f), dtype=[("count", "u1"), ("v", "<i4", 3)])
    faces["count"], faces["v"] = 3, f
    with open(name, "wb") as out:
        out.write("\n".join(head).encode())
        out.write(np.c_[v, n].astype("<f4").tobytes())
        out.write(faces.tobytes())


def sensors(mi, parts, w, h, band):
    look, fov, _ = camera(parts, w, h)
    out = []
    for y in range(0, h, band):
        out.append((y, mi.load_dict({
            "type": "perspective", "fov": fov, "fov_axis": "x",
            "to_world": mi.ScalarTransform4f().look_at(**look),
            "sampler": {"type": "independent", "sample_count": 1},
            "film": {"type": "hdrfilm", "width": w, "height": h, "rfilter": {"type": "box"},
                     "pixel_format": "rgb", "crop_offset_x": 0, "crop_offset_y": y,
                     "crop_width": w, "crop_height": min(band, h - y)}})))
    return out


def trace(a, raw):
    """Render in horizontal bands and several passes; the running mean is saved after each pass."""
    import mitsuba as mi
    mi.set_variant("llvm_ad_rgb")
    import drjit
    drjit.set_thread_count(a.threads)
    parts, floor, _ = geometry(a.az, a.el, a.roll, a.lean)
    sc = scene(mi, parts, floor)
    w, h = a.size
    cams = sensors(mi, parts, w, h, max(16, 1_500_000 // (w * a.per_pass)))
    img, t0 = np.zeros((h, w, 3)), time.time()
    for p in range(max(1, a.spp // a.per_pass)):
        for i, (y, cam) in enumerate(cams):
            b = np.array(mi.render(sc, sensor=cam, spp=a.per_pass, seed=p * len(cams) + i))
            img[y:y + len(b)] += b
        np.save(raw, (img / (p + 1)).astype(np.float32))
        if p in (0, 1, 3) or p % 8 == 7:
            print(f"{(p + 1) * a.per_pass} samples per pixel, {time.time() - t0:.0f}s", flush=True)
    return img / (p + 1)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--size", type=int, nargs=2, default=(4200, 2500))
    ap.add_argument("--spp", type=int, default=400)
    ap.add_argument("--per-pass", type=int, default=8)
    ap.add_argument("--threads", type=int, default=2)
    ap.add_argument("--az", type=float, default=-85)
    ap.add_argument("--el", type=float, default=28)
    ap.add_argument("--roll", type=float, default=285)
    ap.add_argument("--lean", type=float, default=1.)
    ap.add_argument("--raw", default="/tmp/klein_render.npy")
    ap.add_argument("--plain", help="write only the render to this file")
    ap.add_argument("--compose", action="store_true", help="reuse the raw render")
    a = ap.parse_args()
    img = np.load(a.raw) if a.compose else trace(a, a.raw)
    if a.plain:
        plt.imsave(a.plain, srgb(img))
        return
    compose(img)


def compose(img):
    h, w = img.shape[:2]
    fig = plt.figure(figsize=(14, 14 * h / w))
    ax = fig.add_axes([0, 0, 1, 1])
    ax.imshow(srgb(img), interpolation="none", aspect="auto")
    ax.axis("off")
    heading(fig, "Two ways to fill the same golden circle",
            "Gromov's conjecture: without shortcuts, no orientable surface needs less area than the "
            "hemisphere.\nOn the Klein quartic, handles made it cost more in every case computed.",
            x=.04, top=.955, gap=.050)
    for x, y, title, text in (
            (.585, .60, "Klein quartic minus a disc", "genus 3, 24 heptagons in 8 colours"),
            (.745, .215, "Hemisphere", "Coloured arcs join opposite rim\npoints, all of length π.\n"
             "Area 2π, cost 1.")):
        fig.text(x, y, title, fontsize=14.5, fontweight="semibold", va="top")
        fig.text(x, y - .036, text, fontsize=11.5, color=INK2, va="top", linespacing=1.45)
    footer(fig, "Path-traced model. Sizes in space are schematic.", x=.04)
    save(fig, "00_punctured_klein_quartic", dpi=round(w / 14))


if __name__ == "__main__":
    main()
