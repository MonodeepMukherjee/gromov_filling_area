"""3D renders, animations and models of the saddles.

    python3 scripts/yau_saddle/render.py [fans] [geodes] [cabinet] [modes] [immersed]
        [landscape] [helical] [climb_tiles] [neck_tiles] [climb] [pinch] [flow_601] [flow_841] [models] [--draft]

Run run.py first: it writes the meshes to build/yau_saddle/. Needs pyvista (off-screen OpenGL),
pillow and trimesh. Surfaces of S^3 are drawn by stereographic projection from a point far from
them, which keeps angles but not sizes. Most are cut open: by a sphere around the centre of
projection and by a plane facing the camera.
"""
from __future__ import annotations

import importlib.util
import json
import math
import os
import subprocess
import sys
from pathlib import Path

os.environ.setdefault('OMP_NUM_THREADS', '2')

import numpy as np
import pyvista as pv
from PIL import Image, ImageDraw
from scipy.spatial import cKDTree

import coxeter as C
from census import distinct
from levelset import frame_to, stereo
from s3 import unit

ROOT = Path(__file__).resolve().parents[2]
VIS, MESH = ROOT / 'visualizations' / 'yau_saddle', ROOT / 'build' / 'yau_saddle'
RES = ROOT / 'results' / 'yau_saddle'
_spec = importlib.util.spec_from_file_location('first_study',
                                               ROOT / 'scripts/li_yau_hypersphere/render.py')
sys.path.insert(0, str(ROOT / 'scripts/li_yau_hypersphere'))
L = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(L)                                # ramp, font, gif, palette of the first study
BG, STOPS, INK, SOFT = L.BG, L.STOPS, (255, 255, 255), (185, 190, 215)
PI = math.pi
CAM = np.array([1.5, -2.6, 1.6])
DRAFT = '--draft' in sys.argv
# signed quantities: blue - near-black - orange, the two hues of the charts
SIGNED = np.array([[150, 215, 255], [51, 140, 237], [24, 58, 110], [34, 32, 44], [120, 52, 18],
                   [231, 102, 36], [255, 205, 150]], float)


def px(n):
    return n // 3 if DRAFT else n


def load(name, size=90000):
    d = np.load(MESH / f'{name}.npz')
    return smooth(d['X'], d['F'].astype(int), d['fun'], size)


def smooth(X, F, f=None, size=90000):
    """Loop subdivision until the mesh is fine enough for a close view. Only for pictures."""
    Q = np.c_[X, np.zeros(len(X)) if f is None else f]
    while len(Q) < size:
        n, m = len(Q), len(F)
        E = np.sort(np.concatenate([F[:, [0, 1]], F[:, [1, 2]], F[:, [2, 0]]]), 1)
        E, i = np.unique(E, axis=0, return_inverse=True)
        i = i.ravel()
        across, deg = np.concatenate([F[:, 2], F[:, 0], F[:, 1]]), np.bincount(E.ravel())
        add = lambda at, v, k: np.stack([np.bincount(at, c, k) for c in v.T], 1)
        new = .375 * (Q[E[:, 0]] + Q[E[:, 1]]) + .125 * add(i, Q[across], len(E))
        ring = add(E.ravel(), Q[E[:, ::-1].ravel()], n)
        beta = np.where(deg > 3, 3 / (8 * deg), 3 / 16)[:, None]
        Q = np.r_[(1 - deg[:, None] * beta) * Q + beta * ring, new]
        a, b, c = i.reshape(3, m) + n
        F = np.concatenate([np.c_[F[:, 0], a, c], np.c_[F[:, 1], b, a], np.c_[F[:, 2], c, b],
                            np.c_[a, b, c]])
    return unit(Q[:, :4]), F, Q[:, 4]


def read(name):
    return json.loads((RES / f'{name}.json').read_text())


def void(X, seed=0):
    """The point of S^3 farthest from the surface (a local maximum of the distance)."""
    T, rng = cKDTree(X), np.random.default_rng(seed)
    c = unit(rng.normal(size=(4000, 4)))
    d = T.query(c)[0]
    c, best, s = c[d.argmax()], d.max(), .1
    for _ in range(80):
        q = unit(c + s * rng.normal(size=(64, 4)))
        d = T.query(q)[0]
        if d.max() > best:
            c, best = q[d.argmax()], d.max()
        else:
            s *= .8
    return c


def hopf_color(X):
    """Hue = longitude of the Hopf fibre on S^2, lighter towards one pole, darker to the other."""
    z, w = X[:, 0] + 1j * X[:, 1], X[:, 2] + 1j * X[:, 3]
    q, h = 2 * np.conj(z) * w, abs(z) ** 2 - abs(w) ** 2
    c = L.ramp(STOPS, np.angle(q) / (2 * PI) % 1).astype(float)
    h = h[:, None]
    return np.where(h > 0, c + (255 - c) * .5 * np.maximum(h, 0) ** 1.5,
                    c * (1 - .4 * np.maximum(-h, 0) ** 1.5))


def shell_color(P):
    """Rainbow by rank of the distance from the centre of the picture."""
    r = np.linalg.norm(P, axis=1)
    t = np.interp(np.log(r), *_quantiles(np.log(r)))
    return L.ramp(STOPS, t).astype(float)


def _quantiles(v, n=200):
    q = np.quantile(v, np.linspace(0, 1, n))
    return q + 1e-9 * np.arange(n), .5 * np.linspace(0, 1, n) + .5 * (q - q[0]) / (q[-1] - q[0])


def signed_color(f):
    s = np.quantile(abs(f), .985)
    f = np.clip(f / s, -1, 1)
    return L.ramp(SIGNED, .5 + .5 * np.sign(f) * abs(f) ** .8).astype(float)


def solid(P, F, rgb, radius=None, plane=None, view=CAM):
    """The mesh cut by the ball of the given radius and by a plane facing the camera."""
    m = L.poly(P, F)
    m['c'], m['r'] = rgb.astype(float), np.linalg.norm(P, axis=1)
    if radius is not None:
        m = m.clip_scalar(scalars='r', value=radius)
    if plane is not None:
        n = view / np.linalg.norm(view)
        m = m.clip(normal=n, origin=n * plane)
    if not isinstance(m, pv.PolyData):
        m = m.extract_surface(algorithm='dataset_surface')
    m['rgb'] = np.clip(np.asarray(m['c']), 0, 255).astype(np.uint8)
    return m


def shot(items, size, zoom=1.0, cam=CAM, box=1.0, occlusion=.07, scale=2, up=(0, 0, 1)):
    """items: list of (mesh, options). Rendered at `scale` times the size, then reduced."""
    if DRAFT:
        scale = 1
    p = pv.Plotter(off_screen=True, window_size=(size[0] * scale, size[1] * scale),
                   lighting='none')
    p.set_background(tuple(c / 255 for c in BG))
    for pos, power, col in (((4, -5, 7), .95, 'white'), ((-6, -2, 3), .5, '#9fc0ff'),
                            ((1, 6, -4), .4, '#ffb0e0')):
        p.add_light(pv.Light(position=pos, focal_point=(0, 0, 0), intensity=power, color=col))
    p.add_light(pv.Light(light_type='headlight', intensity=.2))
    for m, o in items:
        o = dict(smooth_shading=True, specular=.6, specular_power=40, ambient=.2,
                 diffuse=.85) | (dict(scalars='rgb', rgb=True) if 'rgb' in m.array_names
                                 and 'color' not in o else {}) | o
        p.add_mesh(m, **o)
    p.camera_position = [tuple(cam), (0, 0, 0), up]
    p.reset_camera(bounds=(-box, box) * 3)
    p.camera.zoom(zoom)
    if occlusion:
        p.enable_ssao(radius=occlusion * box, bias=occlusion * box / 40, kernel_size=64, blur=True)
    im = Image.fromarray(p.screenshot(None, return_img=True))
    p.close()
    return im.resize(size, Image.LANCZOS) if scale > 1 else im


def spin(P, a):
    """Rotate about the vertical axis."""
    c, s = math.cos(a), math.sin(a)
    return P @ np.array([[c, s, 0], [-s, c, 0], [0, 0, 1]])


def canvas(w, h, title, lines, s=1.0):
    im = Image.new('RGB', (w, h), BG)
    d = ImageDraw.Draw(im)
    d.text((int(48 * s), int(34 * s)), title, font=L.font(int(64 * s), True), fill=INK)
    for i, t in enumerate(lines):
        d.text((int(50 * s), int((118 + 44 * i) * s)), t, font=L.font(int(32 * s)), fill=SOFT)
    return im, d


def label(d, x, y, a, b, s=1.0):
    d.text((x, y), a, font=L.font(int(38 * s), True), fill=INK, anchor='ma')
    d.text((x, y + 50 * s), b, font=L.font(int(29 * s)), fill=SOFT, anchor='ma')


def lay(im, tile, where):
    """Paste a render without its background."""
    a = np.asarray(tile).astype(int)
    im.paste(tile, where, Image.fromarray((abs(a - BG).sum(2) > 5).astype(np.uint8) * 255))


def write(im, name):
    VIS.mkdir(parents=True, exist_ok=True)
    out = (MESH if DRAFT else VIS) / name
    im.save(out, optimize=True)
    print(out.name, im.size, f'{out.stat().st_size / 1e6:.1f} MB', flush=True)


# ---------------------------------------------------------------- still pictures

SOLIDS = ['icosidodecahedron', 'dodecahedron', 'icosahedron', 'cuboctahedron', 'cube',
          'octahedron', 'tetrahedron']


def fan(solid_name, size, radius=2.0, zoom=1.5):
    X, F, _ = load(f'hopf_{solid_name}')
    P = stereo(X @ frame_to(void(X)).T)
    return shot([(solid(P, F, hopf_color(X), radius, .1), {})], (size, size), zoom, box=radius,
                occlusion=.06)


def fans():
    res = {r['solid']: r for r in read('hopf')}
    u, g, top, foot = px(1000), px(24), px(230), px(110)
    W, H = 5 * u + 6 * g, top + 2 * (u + foot) + g
    im, d = canvas(W, H, 'Saddles of area over seven polyhedra',
                   ['Closed embedded minimal surfaces in S³ through the Hopf circles over the '
                    'vertices of a polyhedron, cut open. Hue = longitude of the Hopf fibre on S².',
                    'λ⊥ is the lowest Laplace eigenvalue beyond the coordinate functions. '
                    'Yau’s conjecture says λ⊥ ≥ 2 for every closed embedded minimal surface.'],
                   px(1000) / 1000)
    s = px(1000) / 1000
    big = 2 * u + g + foot
    im.paste(fan(SOLIDS[0], big, zoom=1.55), (g, top - g))
    r = res[SOLIDS[0]]
    label(d, g + big // 2, top + 2 * u + foot + px(8), f"{SOLIDS[0]}: genus {r['genus']}",
          f"λ⊥ = {r['perp']:.2f},  area {r['area']:.2f}", s)
    x0 = big + 2 * g
    w = (W - x0 - 3 * g) // 3
    for i, nm in enumerate(SOLIDS[1:]):
        r = res[nm]
        x, y = x0 + (i % 3) * (w + g), top + (i // 3) * (w + foot + (2 * (u - w)) // 2)
        im.paste(fan(nm, w), (x, y))
        label(d, x + w // 2, y + w + px(4), f"{nm}: genus {r['genus']}",
              f"λ⊥ = {r['perp']:.2f},  area {r['area']:.2f}", s)
    write(im, '01_hopf_fans.png')


def geode(name, pole, size, radius, n=5, zoom=1.45, plane=.12):
    group, ab = name.split('_')
    p, w, _ = C.mountain_pass(group, (int(ab[0]), int(ab[1])), n)
    X, F = C.assemble(p.points(w)[0], p.F, C.rim(p.shape), C.group(group))
    P = stereo(X @ frame_to(unit(p.V[pole])).T)
    keep = (np.linalg.norm(P, axis=1)[F] < 1.3 * radius).all(1)
    m = solid(P, F[keep], shell_color(np.clip(P, -radius, radius)), radius, plane * radius)
    return shot([(m, {})], (size, size), zoom, box=radius, occlusion=.09)


def geodes():
    res = {(r['group'], tuple(r['separates'])): r for r in read('mirrors')}
    u, g, top, foot = px(1600), px(30), px(230), px(130)
    s = px(1000) / 1000
    im, d = canvas(3 * u + 4 * g, top + u + foot, 'Mountain passes of the 600-cell',
                   ['The mirrors of the 600-cell cut S³ into 14,400 congruent tetrahedra. A minimal '
                    'disk sits at each of the three mountain passes of area between opposite edges.',
                    'Its mirror images close up to an embedded minimal surface, shown here cut '
                    'open. Colour runs from the centre of the picture outwards.'], s)
    for i, (ab, pole, radius) in enumerate((((0, 1), 3, 1.6), ((0, 3), 1, 1.5), ((0, 2), 3, 1.6))):
        r = res['H4', ab]
        im.paste(geode(f'H4_{ab[0]}{ab[1]}', pole, u, radius), (g + i * (u + g), top))
        label(d, g + i * (u + g) + u // 2, top + u - px(6), f"genus {r['genus']}",
              f"λ⊥ = {r['perp']:.2f},  area {r['area']:.2f}", 1.15 * s)
    write(im, '02_geodes_600_cell.png')


# ---------------------------------------------------------------- the whole collection

def specimens():
    """All embedded minimal surfaces of the census: (mesh name, record, sublabel, family)."""
    out = []
    for f, name, r in distinct():
        if f == 'mirrors':
            a, b = r['separates']
            what = (f"doubled sphere, {r['genus'] + 1} necks" if 'x' in r['group'] else
                    f"mirrors of {r['group']}, edges {a + 1}{b + 1}")
        elif f == 'vortices':
            what = f"{r['N']} vortices, saddle {r['saddle']}"
        elif f == 'helical':
            what = f"helical tower, {r['k']} spheres, {r['p']} periods"
        else:
            what = r['solid'] if f == 'hopf' else 'f = ' + polynomial(*(r[k] for k in 'abpq'))
        out.append((name, r, what, 'mirror' if f == 'mirrors' else 'hopf'))
    return out


def polynomial(a, b, p, q):
    sup = dict(zip('123456789', ('', '²', '³', '⁴', '⁵', '⁶', '⁷', '⁸', '⁹')))
    m = 'z' * a + 'w' * b
    core = f'w{sup[str(q)]} − Rz{sup[str(p)]}'
    return f'{m}({core})' if m else core


def specimen(name, family, size, quantile=.965, limit=2.3, zoom=1.45):
    X, F, _ = load(name)
    if 'xA1' in name:                                      # two parallel spheres, cut in half
        P = stereo(X @ frame_to(C.tetrahedron(name.split('_')[1])[1][3]).T)
        r = np.linalg.norm(P, axis=1)
        wide = max(1, .42 / np.log(r).max())               # draw a narrow gap wider
        P, r = P * (r ** (wide - 1))[:, None], r ** wide
        c = L.ramp(STOPS, np.clip(.48 + 1.1 * np.log(r), 0, 1) * .93).astype(float)
        return shot([(solid(P, F, c, None, .02), {})], (size, size), 1.42, box=min(r.max(), 1.75))
    P = stereo(X @ frame_to(void(X)).T)
    radius = min(limit, float(np.quantile(np.linalg.norm(P, axis=1), quantile)))
    c = hopf_color(X) if family == 'hopf' else shell_color(np.clip(P, -radius, radius))
    return shot([(solid(P, F, c, radius, .08 * radius), {})], (size, size), zoom, box=radius,
                occlusion=.07)


def cabinet():
    S, cols, u, g, foot, top = specimens(), 10, px(480), px(14), px(104), px(240)
    rows, s = -(-len(S) // cols), px(1000) / 1000
    low = min(r['perp'] for _, r, _, _ in S)
    im, d = canvas(cols * (u + g) + g, top + rows * (u + foot) + g,
                   f'{len(S)} saddles of area, no violation of Yau’s bound',
                   ['Every closed embedded minimal surface in the census, by genus, cut open. λ⊥ is '
                    f'the lowest eigenvalue beyond the coordinates; the smallest here is {low:.3f}. '
                    'The conjecture asks for at least 2.', 'Doubled spheres are drawn with a wider '
                    'gap between their two sheets, to show the necks.'], s)
    for i, (name, r, what, family) in enumerate(S):
        x, y = g + (i % cols) * (u + g), top + (i // cols) * (u + foot)
        im.paste(specimen(name, family, u), (x, y))
        label(d, x + u // 2, y + u - px(4), f"genus {r['genus']}   λ⊥ {r['perp']:.2f}", what,
              .86 * s)
    write(im, '03_cabinet.png')


def modes():
    """The lowest eigenfunction beyond the coordinates on six surfaces, and unstable directions."""
    from s3 import jacobi
    pick = [('mirror_A4_01', 'genus 6'), ('hopf_octahedron', 'genus 25'),
            ('mirror_F4_01', 'genus 73'), ('mirror_H3xA1_23', 'genus 11, 12 necks'),
            ('hopf_dodecahedron', 'genus 361')]
    u, g, top, foot, s = px(900), px(20), px(230), px(120), px(1000) / 1000
    im, d = canvas(len(pick) * (u + g) + g, top + 2 * (u + foot) + g,
                   'What the saddles sound like, and how they fall',
                   ['Top: the eigenfunction of λ⊥, the first Laplace tone beyond the coordinate '
                    'functions. Yau’s conjecture says it is never lower than 2.',
                    'Bottom: directions in which the area of the genus 6 surface decreases. Blue and '
                    'orange move to opposite sides. The multiplicities add up to the Morse index '
                    '19.'], s)
    for i, (name, what) in enumerate(pick):
        X, F, f = load(name)
        P = stereo(X @ frame_to(void(X)).T)
        R = min(2.0, float(np.quantile(np.linalg.norm(P, axis=1), .965)))
        im.paste(shot([(solid(P, F, signed_color(f), R, .08 * R), {})], (u, u), 1.45, box=R),
                 (g + i * (u + g), top))
        perp = [r for n, r, _, _ in specimens() if n == name][0]['perp']
        label(d, g + i * (u + g) + u // 2, top + u - px(6), what, f'λ⊥ = {perp:.3f}', s)
    p, w, _ = C.mountain_pass('A4', (0, 1), 16)
    X, F = C.assemble(p.points(w)[0], p.F, C.rim(p.shape), C.group('A4'))
    j = jacobi(X, F, 26)
    sig, seen = j['sigma'], []
    for k, v in enumerate(sig):
        if v < 1.995 and (not seen or v > sig[seen[-1]] + .01):
            seen.append(k)
    y = top + u + foot
    for i, k in enumerate(seen[:len(pick)]):
        m = int((abs(sig - sig[k]) < .008).sum())
        Y, T, f = smooth(X, F, j['modes'][:, k])
        P = stereo(Y @ frame_to(unit(p.V[3])).T)
        im.paste(shot([(solid(P, T, signed_color(f)), {})], (u, u), 1.3, box=np.abs(P).max()),
                 (g + i * (u + g), y))
        label(d, g + i * (u + g) + u // 2, y + u - px(6), f'unstable direction, σ = {sig[k]:.2f}',
              f'multiplicity {m}; unstable means σ < 2', s)
    write(im, '08_modes.png')


def vortices_on_sphere(points, size):
    """The configuration on S^2, each point in the colour of its Hopf fibre."""
    P = np.array(points)
    up = np.sqrt(np.maximum((1 + P[:, 2]) / 2, 1e-12))
    w = (P[:, 0] + 1j * P[:, 1]) / (2 * up)
    col = hopf_color(unit(np.stack([up, 0 * up, w.real, w.imag], 1)))
    items = [(pv.Sphere(radius=.93, theta_resolution=80, phi_resolution=80),
              dict(color=(92, 98, 140), specular=.25))]
    for q, c in zip(P, col):
        items.append((pv.Sphere(radius=.2, center=q, theta_resolution=40, phi_resolution=40),
                      dict(color=tuple(np.clip(c, 0, 255).astype(int)))))
    return shot(items, (size, size), 1.12, box=1.05, occlusion=0)


def landscape(N='8'):
    """All critical configurations of N vortices by index, with their minimal surfaces."""
    v = read('vortices')[N]
    R, E = v['critical'], [tuple(e) for e in v['connections']]
    level = [r['index_of_energy'] for r in R]
    top_level, u, s = max(level), px(600), px(1000) / 1000
    gx, gy, top, foot = px(56), px(40), px(250), px(150)
    cols = [[i for i in range(len(R)) if level[i] == k] for k in range(top_level, -1, -1)]
    rows = max(map(len, cols))
    W, H = len(cols) * (u + gx) + gx, top + rows * (u + foot + gy) + gy
    im, d = canvas(W, H, f'The landscape of {N} vortices',
                   ['Every column holds critical points of one index: the number of directions in '
                    'which the configuration on the small sphere can still lower its energy.',
                    'Lines are descents found by the saddle search. Beside each configuration: the '
                    f'minimal surface of genus {(int(N) - 1) ** 2} in S³ through its Hopf circles, '
                    'in matching colours.'], s)
    at = {}
    for c, nodes in enumerate(cols):
        y0 = top + (H - top - len(nodes) * (u + foot + gy)) // 2
        for k, i in enumerate(nodes):
            at[i] = (gx + c * (u + gx), y0 + k * (u + foot + gy))
    for i in range(len(R)):                                # only the descents to the next level down
        down = [j for a, j in E if a == i and level[j] < level[i]]
        near = [j for j in down if level[j] == max(level[q] for q in down)] if down else []
        for j in near:
            a, b = at[i], at[j]
            p0, p1 = (a[0] + u - px(20), a[1] + u // 2), (b[0] + px(20), b[1] + u // 2)
            t = np.linspace(0, 1, 60)
            x = p0[0] + (p1[0] - p0[0]) * t
            y = p0[1] + (p1[1] - p0[1]) * (3 * t ** 2 - 2 * t ** 3)
            d.line(list(zip(x, y)), fill=(120, 128, 175), width=max(1, px(7)), joint='curve')
    solids = [r for r in read('hopf') if r['N'] == int(N)]
    for i, r in enumerate(R):
        x, y = at[i]
        mesh = f'vortex_{N}_{i}'
        for q in solids:                                   # already solved by reflections
            if abs(q['energy'] - r['energy']) < 1e-3:
                mesh, r = f"hopf_{q['solid']}", r | q
        if 'genus' in r:
            lay(im, specimen(mesh, 'hopf', u), (x, y))
            ball, where = px(230), (x - px(20), y + u - px(220))
            what = f"λ⊥ = {r['perp']:.2f},  area {r['area']:.2f}"
        else:
            ball, where = px(330), (x + (u - px(330)) // 2, y + (u - px(330)) // 2)
            what = 'no minimal surface found'
        lay(im, vortices_on_sphere(r['points'], ball), where)
        label(d, x + u // 2, y + u + px(4), f"energy {r['energy']:.3f}", what, .85 * s)
    for c, k in enumerate(range(top_level, -1, -1)):
        d.text((gx + c * (u + gx) + u // 2, top - px(40)), f'index {k}', font=L.font(int(36 * s), True),
               fill=SOFT, anchor='ma')
    write(im, '10_landscape.png')


def immersed():
    pick = [(3, 1), (5, 1), (7, 1), (5, 3), (7, 3), (7, 5)]
    res = {(r['m'], r['k']): r for r in read('controls')}
    u, g, top, foot, s = px(900), px(20), px(230), px(120), px(1000) / 1000
    im, d = canvas(3 * (u + g) + g, top + 2 * (u + foot) + g, 'Control: surfaces that cross '
                   'themselves do break the bound',
                   ['Lawson’s immersed minimal tori τ(m,k), cut open and coloured by their lowest '
                    'nonconstant eigenfunction.', 'The same code finds every eigenvalue below 2 '
                    'that Penskoi’s formula predicts.'], s)
    for i, key in enumerate(pick):
        X, F, f = load('control_{}_{}'.format(*key), 400000)
        P = stereo(X @ frame_to(void(X)).T)
        R = min(2.4, float(np.quantile(np.linalg.norm(P, axis=1), .965)))
        x, y, r = g + (i % 3) * (u + g), top + (i // 3) * (u + foot), res[key]
        im.paste(shot([(solid(P, F, signed_color(f), R, .1 * R), {})], (u, u), 1.45, box=R),
                 (x, y))
        label(d, x + u // 2, y + u - px(6), f'τ({key[0]},{key[1]}):  λ₁ = {r["lowest"][0]:.3f}',
              f'{r["below_two"]} eigenvalues below 2, formula {r["penskoi"]}', s)
    write(im, '09_immersed_controls.png')


def helical():
    """Towers of three great spheres around a helicoid, with more and more periods."""
    res = {(r['k'], r['p']): r for r in read('helical')}
    pick, u, g, top, foot = (3, 5, 8, 16), px(1250), px(24), px(230), px(130)
    s = px(1000) / 1000
    im, d = canvas(4 * (u + g) + g, top + u + foot, 'Closest to the bound: helical towers without '
                   'mirrors', ['Three great spheres joined along a circle by a tower with p periods '
                               'around a helicoid, cut open. No reflection maps the surface to '
                               'itself.', 'λ⊥ falls towards 2 as p grows, but stays above it in '
                               'every case computed. Hue = longitude of the Hopf fibre on S².'], s)
    for i, p in enumerate(pick):
        X, F, _ = load(f'helical_3_{p}', 200000)
        c = unit(np.array([.55, 0, .6 * math.cos(1.05), .6 * math.sin(1.05)]))
        P = stereo(X @ frame_to(c).T)
        r = res[3, p]
        im.paste(shot([(solid(P, F, hopf_color(X), 3.0, None), {})], (u, u), 1.3, box=2.75),
                 (g + i * (u + g), top))
        label(d, g + i * (u + g) + u // 2, top + u - px(6), f"{p} periods: genus {r['genus']}",
              f"λ⊥ = {r['perp']:.3f},  area {r['area']:.2f}", 1.15 * s)
    write(im, '12_helical_towers.png')


# ---------------------------------------------------------------- tiles for the charts

def climb_states(case=0):
    q = read('passes')[case]
    p = C.mountain_pass(q['group'], tuple(q['separates']), q['n'])[0]
    return q, p, C.group(q['group'])


def climb_view(p, G, w, size, box=2.75, zoom=1.3, radius=None, turn=0.0, fine=90000):
    """One surface of a mountain pass family, cut open by a plane through the centre."""
    X, F, _ = smooth(*C.assemble(p.points(np.asarray(w))[0], p.F, C.rim(p.shape), G), size=fine)
    P = spin(stereo(X @ frame_to(unit(p.V[3])).T), turn)
    r = np.linalg.norm(P, axis=1)
    c = L.ramp(STOPS, np.clip((np.log(r) + 1.5) / 2.6, 0, 1) * .93).astype(float)
    return shot([(solid(P, F, c, radius or 1.5 * box, .05), {})], (size, size), zoom, box=box)


def climb_tiles():
    for case, box, zoom, radius in ((0, 2.75, 1.3, None), (3, 2.3, 1.45, 2.3)):
        q, p, G = climb_states(case)
        V = np.array([r['volume'] for r in q['path']])
        for i, v in enumerate(np.linspace(V[0], V[-1], 3)):
            r = q['path'][int(abs(V - v).argmin())]
            climb_view(p, G, r['w'], px(1100), box, zoom, radius).save(
                MESH / f'tile_climb_{case}_{i}.png')
    print('climb tiles')


def necks(size, targets=(2.0, 1.5, 1.0), name='B3xA1', j=2, n=14, zoom=1.35):
    """The doubled sphere with six necks, cut open: minimal, and at lower first eigenvalues."""
    import doubling as D
    d, shape = D.double(name, j, n)
    lam, tau, N = D.odd_mode(d, shape)[0], D.waist(d, shape, j), len(D.sites(name, j))
    G = C.group(name)
    for t in targets:
        if t < 2:
            d, shape = D.start(name, j, tau * math.exp(-N * (2 - t) / (4 * t)), n)
            D.cheapest(d, shape, t * lam / 2, len(G))
        u = D.odd_mode(d, shape)[1]
        X, F = C.assemble(d.X, d.F, C.rim(shape), G)
        f = cKDTree(X).query(np.einsum('gij,vj->gvi', G, d.X).reshape(-1, 4))[1]
        val = np.zeros(len(X))
        val[f] = np.outer(np.sign(np.einsum('i,gij,j->g', d.V[3], G, d.V[3])), u).ravel()
        P = stereo(X @ frame_to(unit(d.V[3])).T)
        yield t, D.waist(d, shape, j), shot([(solid(P, F, signed_color(val), None, .02), {})],
                                            (size, size), zoom, box=1.35, occlusion=.05)


def neck_tiles():
    for i, (t, tau, im) in enumerate(necks(px(900))):
        im.save(MESH / f'tile_neck_{i}.png')
        print('neck tile', t, round(tau, 5))


# ---------------------------------------------------------------- animations

def gif(name, count, width):
    """The first `count` frames of a video as a GIF, with one palette made from all of them."""
    subprocess.run(['ffmpeg', '-y', '-loglevel', 'error', '-i', str(VIS / f'{name}.mp4'),
                    '-frames:v', str(count), '-vf', f'trim=end_frame={count},scale={width}:-1:'
                    'flags=lanczos,split[a][b];[a]palettegen=stats_mode=full[p];[b][p]paletteuse='
                    'dither=sierra2_4a', str(VIS / f'{name}.gif')], check=True)


def film(frames, name, ms, width, repeat=1):
    """Write the frames as a video at full size and as a GIF of the given width."""
    VIS.mkdir(parents=True, exist_ok=True)
    w, h = frames[0].size
    cmd = ['ffmpeg', '-y', '-loglevel', 'error', '-f', 'rawvideo', '-pix_fmt', 'rgb24', '-s',
           f'{w}x{h}', '-r', str(1000 / ms), '-i', '-', '-c:v', 'libx264', '-crf', '19', '-preset',
           'slow', '-pix_fmt', 'yuv420p', '-movflags', '+faststart', str(VIS / f'{name}.mp4')]
    with subprocess.Popen(cmd, stdin=subprocess.PIPE) as p:
        for f in frames * repeat:
            p.stdin.write(f.tobytes())
    gif(name, len(frames), width)
    for e in ('mp4', 'gif'):
        print(f'{name}.{e}', f'{(VIS / f"{name}.{e}").stat().st_size / 1e6:.1f} MB', flush=True)


def climb(size=1080, frames=60):
    q, p, G = climb_states()
    V = np.array([r['volume'] for r in q['path']])
    W = np.array([r['w'] for r in q['path']])
    A, E = (np.array([r[k] for r in q['path']]) for k in ('area', 'first'))
    s, u = .5 - .5 * np.cos(2 * PI * np.arange(frames) / frames), size / 620
    out = []
    for t in V[0] + s * (V[-1] - V[0]):
        w = np.array([np.interp(t, V, W[:, k]) for k in range(W.shape[1])])
        im = Image.new('RGB', (int(size + 380 * u) // 2 * 2, size), BG)
        im.paste(climb_view(p, G, w, size), (0, 0))
        d = ImageDraw.Draw(im)
        text = lambda x, y, a, n, bold=False, c=INK: d.text((x * u, y * u), a, fill=c,
                                                            font=L.font(int(n * u), bold))
        text(18, 14, 'Over the mountain pass', 24, True)
        for k, (y, name, col) in enumerate(((A, 'area', (51, 140, 237)),
                                            (E, 'first eigenvalue λ₁', (231, 102, 36)))):
            x0, y0, w_, h_ = 640, 70 + k * 280, 330, 190
            lo, hi = y.min() - .06 * np.ptp(y), y.max() + .10 * np.ptp(y)
            f = lambda a, b: ((x0 + (a - V[0]) / np.ptp(V) * w_) * u,
                              (y0 + h_ - (b - lo) / (hi - lo) * h_) * u)
            d.line([(x0 * u, (y0 + h_) * u), ((x0 + w_) * u, (y0 + h_) * u)], fill=(70, 74, 98),
                   width=2)
            d.line([f(a, b) for a, b in zip(V, y)], fill=col, width=int(4 * u), joint='curve')
            (cx, cy), r = f(t, np.interp(t, V, y)), 9 * u
            d.ellipse([cx - r, cy - r, cx + r, cy + r], fill=INK)
            text(x0, y0 - 34, f'{name} = {np.interp(t, V, y):.3f}', 20, True)
        text(640, 576, 'enclosed volume →', 18, c=SOFT)
        out.append(im)
    film(out, 'mountain_pass', 80, 1000, 2)


def flow_601(size=1200, frames=36):
    """A Clifford translation by 36 degrees maps the surface to itself, so the film is a loop."""
    p, w, _ = C.mountain_pass('H4', (0, 1), 4)
    G = C.group('H4')
    X, F = C.assemble(p.points(w)[0], p.F, C.rim(p.shape), G)
    c = math.cos(PI / 5)
    g = next(g for g in G if abs(g + g.T - 2 * c * np.eye(4)).max() < 1e-9)
    J = (g - c * np.eye(4)) / math.sin(PI / 5)
    R, radius, out = frame_to(unit(p.V[3])), 1.6, []
    for k in range(frames):
        t = PI / 5 * k / frames
        P = stereo(X @ (math.cos(t) * np.eye(4) + math.sin(t) * J).T @ R.T)
        r = np.linalg.norm(P, axis=1)
        keep = (r[F] < 1.3 * radius).all(1)
        col = L.ramp(STOPS, np.clip((np.log(r) + 1.75) / 2.3, 0, 1)).astype(float)
        out.append(shot([(solid(P, F[keep], col, radius, .12 * radius), {})], (size, size), 1.5,
                        box=radius, occlusion=.09))
    film(out, 'flow_genus_601', 70, 600, 4)


def flow_841(size=1200, frames=30):
    """The Hopf flow by the angle pi / 30 maps the surface to itself."""
    X, F, _ = load('hopf_icosidodecahedron')
    R, col, out = frame_to(void(X)), hopf_color(X), []
    for k in range(frames):
        t = PI / 30 * k / frames
        z, w = (X[:, 0] + 1j * X[:, 1]) * np.exp(1j * t), (X[:, 2] + 1j * X[:, 3]) * np.exp(1j * t)
        P = stereo(np.stack([z.real, z.imag, w.real, w.imag], 1) @ R.T)
        out.append(shot([(solid(P, F, col, 2.0, .1), {})], (size, size), 1.55, box=2.0,
                        occlusion=.06))
    film(out, 'flow_genus_841', 70, 600, 4)


def pinch(size=1080):
    T, u = np.r_[2.0, np.arange(1.95, .59, -.05)], size / 600
    fr = []
    for t, tau, im in necks(size, T, n=12):
        d = ImageDraw.Draw(im)
        d.text((18 * u, 14 * u), f'λ₁ = {t:.2f}   neck radius {tau:.4f}', fill=INK,
               font=L.font(int(24 * u), True))
        d.text((18 * u, 46 * u), 'the closest to minimal at this λ₁' if t < 2 else
               'minimal surface, genus 5', font=L.font(int(19 * u)), fill=SOFT)
        fr.append(im)
    film([fr[0]] * 6 + fr + [fr[-1]] * 6 + fr[::-1], 'pinching_necks', 110, 540, 2)


# ---------------------------------------------------------------- models

def models():
    import trimesh

    import hopf
    out = VIS / 'models'
    out.mkdir(parents=True, exist_ok=True)

    def save(name, P, F, c, stl=False):
        P = P / np.abs(P).max()
        m = trimesh.Trimesh(P, F, vertex_colors=np.c_[np.clip(c, 0, 255), np.full(len(c), 255)]
                            .astype(np.uint8), process=False)
        m.export(out / f'{name}.glb')
        if stl:
            m.export(out / f'{name}.stl')
        print(name, len(F), 'faces', 'watertight' if m.is_watertight else 'cut open', round(
            (out / f'{name}.glb').stat().st_size / 1e6, 2), 'MB')

    for (group, ab), n, pole in ((('A4', (0, 1)), 10, 3), (('A4', (0, 3)), 10, 1),
                                 (('F4', (0, 1)), 4, 3)):
        p, w, _ = C.mountain_pass(group, ab, n)
        X, F = C.assemble(p.points(w)[0], p.F, C.rim(p.shape), C.group(group))
        P = stereo(X @ frame_to(unit(p.V[pole])).T)
        save(f'mirror_{group}_genus{C.topology(group, ab, len(C.group(group)))}', P, F,
             shell_color(P), group == 'A4')
    for (group, j), n in ((('A3xA1', 0), 6), (('B3xA1', 2), 4), (('B3xA1', 0), 4)):
        X, F, o = hopf.surface(group, j, n)
        P = stereo(X @ frame_to(void(X)).T)
        save(f"hopf_{hopf.NAMES[group, j]}_genus{(o['N'] - 1) ** 2}", P, F, hopf_color(X),
             group == 'A3xA1')

    import helical as tower
    X, F, o = tower.surface(3, 5, 16)
    save('helical_tower_genus13', stereo(X @ frame_to(void(X)).T), F, hopf_color(X))

    def cut(name, X, F, c, pole, radius):
        P = stereo(X @ frame_to(pole).T)
        m = solid(P, F, c(X, P), radius, .1 * radius).triangulate().clean()
        save(name, np.asarray(m.points), m.faces.reshape(-1, 4)[:, 1:],
             np.asarray(m['rgb']).astype(float))
    p, w, _ = C.mountain_pass('H4', (0, 1), 2)
    X, F = C.assemble(p.points(w)[0], p.F, C.rim(p.shape), C.group('H4'))
    cut('geode_genus601', X, F, lambda X, P: shell_color(np.clip(P, -1.6, 1.6)), unit(p.V[3]), 1.6)
    X, F, _ = hopf.surface('H3xA1', 1, 4)
    cut('fan_genus841', X, F, lambda X, P: hopf_color(X), void(X), 2.0)


PARTS = ['fans', 'geodes', 'cabinet', 'modes', 'immersed', 'landscape', 'helical',
         'climb_tiles', 'neck_tiles', 'climb', 'pinch', 'flow_601', 'flow_841', 'models']

if __name__ == '__main__':
    for part in [a for a in sys.argv[1:] if a[0] != '-'] or PARTS:
        globals()[part]()
