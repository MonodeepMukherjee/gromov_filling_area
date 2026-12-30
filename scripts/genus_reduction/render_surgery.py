"""3D picture of cut-and-cap on a genus 2 surface (7680 x 4320). Shape only, not to scale."""
import sys
from pathlib import Path

import numpy as np
import pyvista as pv
from PIL import Image, ImageDraw, ImageFont
from skimage.measure import marching_cubes
import matplotlib

OUT = Path(__file__).resolve().parents[2] / "visualizations/genus_reduction/00_surgery.png"
TUBE, RING, GAP = 0.13, 0.36, 0.42        # tube radius, arch radius, half-angle removed


def smooth_min(a, b, k):
    h = np.clip(0.5 + 0.5 * (b - a) / k, 0, 1)
    return b + (a - b) * h - k * h * (1 - h)


def arch(P, lon, cut):
    """Distance to a half-buried torus tube standing on the sphere; `cut` caps it at the top."""
    up = np.array([np.cos(lon) * np.sin(0.75), np.sin(lon) * np.sin(0.75), np.cos(0.75)])
    side = np.array([-np.sin(lon), np.cos(lon), 0.0])
    q = P - up * 0.98
    u, v, w = q @ up, q @ side, q @ np.cross(up, side)
    phi = np.arctan2(v, u)                  # 0 at the top of the arch
    if cut:
        phi = np.where(np.abs(phi) < GAP, np.where(phi >= 0, GAP, -GAP), phi)
    c = RING * np.stack([np.cos(phi), np.sin(phi)])
    return np.sqrt((u - c[0]) ** 2 + (v - c[1]) ** 2 + w ** 2) - TUBE


def surface(cut, n):
    ax = np.linspace(-1.55, 1.55, n)
    az = np.linspace(-0.12, 1.75, int(n * 0.6))
    P = np.stack(np.meshgrid(ax, ax, az, indexing="ij"), -1).astype(np.float32)
    f = np.linalg.norm(P, axis=-1) - 1
    for lon, c in ((np.pi, False), (0.0, cut)):
        f = smooth_min(f, arch(P, lon, c), 0.12)
    V, F, _, _ = marching_cubes(f, 0.0)
    V = V * [ax[1] - ax[0], ax[1] - ax[0], az[1] - az[0]] + [ax[0], ax[0], az[0]]
    m = pv.PolyData(V, np.c_[np.full(len(F), 3), F]).clip("-z", origin=(0, 0, 0))
    return m.extract_surface(algorithm="dataset_surface")


def cap_field(pts):
    """Positive exactly on the two round caps: the points of the cut arch with |phi| < GAP."""
    up = np.array([np.sin(0.75), 0, np.cos(0.75)])
    q = pts - up * 0.98
    phi = np.arctan2(q[:, 1], q @ up)
    return np.where(q @ up > 0.1, GAP - np.abs(phi), -1.0)


def main(scale=1.0):
    W, H = int(7680 * scale), int(4320 * scale)
    p = pv.Plotter(off_screen=True, shape=(1, 2), window_size=(W, H), border=False)
    th = np.linspace(0, 2 * np.pi, 400)
    rim = pv.Spline(np.c_[np.cos(th), np.sin(th), 0 * th], 400).tube(radius=0.016)
    up = np.array([np.sin(0.75), 0, np.cos(0.75)])
    wdir = np.cross(up, [0, 1, 0])
    loop = up * (0.98 + RING) + TUBE * 1.02 * (np.outer(np.cos(th), up)
                                               + np.outer(np.sin(th), wdir))
    for i, cut in enumerate((False, True)):
        p.subplot(0, i)
        p.set_background("#ffffff")
        m = surface(cut, 260 if scale == 1 else 120)
        m = m.compute_normals(split_vertices=False, consistent_normals=True)
        m["cap"] = cap_field(np.asarray(m.points)) if cut else np.full(m.n_points, -1.0)
        look = dict(smooth_shading=True, specular=0.2, specular_power=20, ambient=0.25)
        p.add_mesh(m.clip_scalar(scalars="cap", value=0.0), color="#9dc8f7", **look)
        if cut:
            p.add_mesh(m.clip_scalar(scalars="cap", value=0.0, invert=False), color="#f47230", **look)
        p.add_mesh(rim, color="#191919")
        if not cut:
            p.add_mesh(pv.Spline(loop, 400).tube(radius=0.014), color="#f47230")
        p.camera_position = [(3.6, -4.3, 2.9), (0, 0, 0.52), (0, 0, 1)]
        p.camera.zoom(1.22)
    img = Image.fromarray(p.screenshot(return_img=True))
    d = ImageDraw.Draw(img)
    fd = Path(matplotlib.get_data_path()) / "fonts/ttf"
    big = ImageFont.truetype(str(fd / "DejaVuSans-Bold.ttf"), int(130 * scale))
    mid = ImageFont.truetype(str(fd / "DejaVuSans.ttf"), int(88 * scale))
    x0 = int(260 * scale)
    d.text((x0, 200 * scale), "Cut-and-cap removes one handle", font=big, fill="#191919")
    d.text((x0, 380 * scale), "It pays off only if the loop is short: length² < π (2π − area)",
           font=mid, fill="#666666")
    for i, t in enumerate(("Genus 2: a loop of length ℓ round a handle (orange)",
                           "Genus 1: two round hemispheres added, area + ℓ²/π")):
        d.text((x0 + i * W // 2, 3900 * scale), t, font=mid, fill="#191919")
    img.save(OUT if scale == 1 else sys.argv[2], optimize=True)
    print(img.size)


if __name__ == "__main__":
    main(float(sys.argv[1]) if len(sys.argv) > 1 else 1.0)
