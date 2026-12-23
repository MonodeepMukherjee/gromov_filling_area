"""Figure: the hemisphere inside the tight span of the circle's six marked points (n = 3).

With three antipodal pairs the coordinates (g_0, g_1, g_2) take values in the polytope
E = {|F_{p+1} - F_p| <= 1, F_3 = 3 - F_0}, a cube in the slope coordinates D_p = F_{p+1} - F_p.
The circle becomes the closed zigzag along six cube edges. Every filling maps into the cube with
that boundary; the picture shows the image of the round hemisphere.
"""

from __future__ import annotations

import numba as nb
import numpy as np

from style import AXIS, BLUE, INK, INK2, ORANGE, SEQ, SURFACE, footer, heading, plt, save


def slopes(P):
    th = np.pi * np.arange(3) / 3
    A = np.column_stack([np.cos(th), np.sin(th), 0 * th])
    F = np.arccos(np.clip(P @ A.T, -1, 1)) * 3 / np.pi
    F = np.concatenate([F, 3 - F[..., :1]], -1)
    return np.diff(F, axis=-1)


def camera(direction, up=(0, 0, 1)):
    w = np.array(direction, float)
    w /= np.linalg.norm(w)
    u = np.cross(up, w)
    u /= np.linalg.norm(u)
    return np.array([u, np.cross(w, u), w])  # screen x, screen y, towards the viewer


@nb.njit(cache=True)
def raster(tri, attr, size, half, depth, buf):
    """z-buffer triangles (screen coordinates); attributes are interpolated linearly."""
    for t in range(len(tri)):
        p = (tri[t, :, :2] / half + 1) * size / 2
        x0, x1 = p[:, 0].min(), p[:, 0].max()
        y0, y1 = p[:, 1].min(), p[:, 1].max()
        d = ((p[1, 0] - p[0, 0]) * (p[2, 1] - p[0, 1]) - (p[2, 0] - p[0, 0]) * (p[1, 1] - p[0, 1]))
        if abs(d) < 1e-12:
            continue
        for i in range(max(0, int(y0)), min(size, int(y1) + 2)):
            for j in range(max(0, int(x0)), min(size, int(x1) + 2)):
                x, y = j + 0.5, i + 0.5
                b = ((x - p[0, 0]) * (p[2, 1] - p[0, 1]) - (p[2, 0] - p[0, 0]) * (y - p[0, 1])) / d
                c = ((p[1, 0] - p[0, 0]) * (y - p[0, 1]) - (x - p[0, 0]) * (p[1, 1] - p[0, 1])) / d
                a = 1 - b - c
                if a < -1e-6 or b < -1e-6 or c < -1e-6:
                    continue
                z = a * tri[t, 0, 2] + b * tri[t, 1, 2] + c * tri[t, 2, 2]
                if z > depth[i, j]:
                    depth[i, j] = z
                    for k in range(attr.shape[2]):
                        buf[i, j, k] = a * attr[t, 0, k] + b * attr[t, 1, k] + c * attr[t, 2, k]


def surface(cam, half, size, m=420):
    """Shaded image of the hemisphere's image in the cube. Returns RGBA and the depth buffer."""
    r = np.sqrt(np.linspace(0, 1, m))  # equal-area radii
    ph = np.linspace(0, 2 * np.pi, 6 * m + 1)
    R, H = np.meshgrid(r, ph, indexing="ij")
    P = np.stack([R * np.sqrt(2 - R**2) * np.cos(H), R * np.sqrt(2 - R**2) * np.sin(H), 1 - R**2], -1)
    D = slopes(P)
    e = 1e-4
    lat = np.arccos(np.clip(1 - R**2, -1, 1))
    N = np.zeros_like(D)  # normals from the gradient directions of the embedding
    du = slopes(np.stack([np.sin(lat - e) * np.cos(H), np.sin(lat - e) * np.sin(H),
                          np.cos(lat - e)], -1)) - D
    dv = slopes(np.stack([np.sin(lat) * np.cos(H + e), np.sin(lat) * np.sin(H + e),
                          np.cos(lat)], -1)) - D
    N = np.cross(du, dv)
    N[0] = N[1].mean(0)
    N /= np.linalg.norm(N, axis=-1, keepdims=True) + 1e-300
    S = D @ cam.T
    att = np.concatenate([N, lat[..., None] / (np.pi / 2), H[..., None]], -1)
    a, b, c, d = (slice(None, -1), slice(None, -1)), (slice(1, None), slice(None, -1)), \
        (slice(1, None), slice(1, None)), (slice(None, -1), slice(1, None))
    quad = lambda X: np.concatenate([np.stack([X[a], X[b], X[c]], 2).reshape(-1, 3, X.shape[-1]),  # noqa: E731
                                     np.stack([X[a], X[c], X[d]], 2).reshape(-1, 3, X.shape[-1])])
    depth = np.full((size, size), -np.inf)
    buf = np.zeros((size, size, att.shape[-1]))
    raster(quad(S), quad(att), size, half, depth, buf)
    hit = np.isfinite(depth)
    n = buf[..., :3]
    n = n / (np.linalg.norm(n, axis=-1, keepdims=True) + 1e-300)
    view = cam[2]
    n = np.where((n @ view)[..., None] < 0, -n, n)
    light = 0.45 * cam[0] * -1 + 0.75 * cam[1] + 0.85 * cam[2]
    light /= np.linalg.norm(light)
    diff = np.clip(n @ light, 0, 1)
    half_v = light + view
    half_v /= np.linalg.norm(half_v)
    spec = np.clip(n @ half_v, 0, 1)**90
    base = SEQ(0.62 - 0.42 * buf[..., 3])[..., :3]
    # thin parallels and meridians of the round hemisphere
    lat, lon = buf[..., 3] * 90, np.degrees(buf[..., 4])
    dist = np.minimum(np.abs((lat + 7.5) % 15 - 7.5),
                      np.abs((lon + 7.5) % 15 - 7.5) * np.sin(np.radians(np.maximum(lat, 1e-3))))
    line = np.clip(1.35 - dist / 0.22, 0, 1)[..., None] * 0.55
    col = base * (0.74 + 0.32 * diff[..., None]) + 0.10 * spec[..., None]
    col = np.clip(col * (1 - line) + line, 0, 1)
    return np.dstack([col, hit.astype(float)]), depth


def down(img):
    a = img[..., 3:]
    rgb = img[..., :3] * a
    f = lambda x: (x[::2, ::2] + x[1::2, ::2] + x[::2, 1::2] + x[1::2, 1::2]) / 4  # noqa: E731
    rgb, a = f(rgb), f(a)
    return np.dstack([rgb / np.maximum(a, 1e-9), a])


def edge(ax, p, q, cam, depth, half, front, back, z=5):
    """A cube edge, drawn lighter where the surface or nothing in front hides it."""
    t = np.linspace(0, 1, 400)[:, None]
    S = (p + t * (q - p)) @ cam.T
    size = depth.shape[0]
    ij = np.clip(((S[:, :2] / half + 1) * size / 2).astype(int), 0, size - 1)
    hidden = depth[ij[:, 1], ij[:, 0]] > S[:, 2] + 0.012
    k = 0
    while k < len(t):
        j = k
        while j + 1 < len(t) and hidden[j + 1] == hidden[k]:
            j += 1
        st = back if hidden[k] else front
        if st:
            e = min(j + 1, len(t) - 1)
            ax.plot(S[k:e + 1, 0], S[k:e + 1, 1], zorder=z if not hidden[k] else 6, **st)
        k = j + 1


def main(size=4000):
    half = 1.95
    fig = plt.figure(figsize=(14, 8.6))
    heading(fig, "The circle spans a cube, and every filling maps into it",
            "Three antipodal pairs of points give three 1-Lipschitz coordinates. Together they send "
            "any filling of the circle, whatever its genus or metric,\ninto one fixed cube. The "
            "circle becomes the orange zigzag. Shown inside: the image of the round hemisphere.")
    V = np.array([[a, b, c] for a in (-1, 1) for b in (-1, 1) for c in (-1, 1)], float)
    zig = np.array([[1, 1, 1], [-1, 1, 1], [-1, -1, 1], [-1, -1, -1], [1, -1, -1], [1, 1, -1],
                    [1, 1, 1]], float)
    on = {tuple(sorted((tuple(a), tuple(b)))) for a, b in zip(zig[:-1], zig[1:])}
    views = (((0.90, 0.24, 0.40), "from the side"), ((1.0, -1.0, 1.0), "along its axis of symmetry"))
    for k, (direction, name) in enumerate(views):
        cam = camera(direction)
        img, depth = surface(cam, half, size)
        ax = fig.add_axes([0.045 + 0.465 * k, 0.105, 0.44, 0.44 * 14 / 8.6])
        ax.imshow(down(img), origin="lower", extent=(-half, half, -half, half), zorder=4,
                  interpolation="antialiased")
        nearest = V[np.argmax(V @ cam[2])]
        for i in range(8):
            for j in range(i + 1, 8):
                if np.abs(V[i] - V[j]).sum() != 2:
                    continue
                key = tuple(sorted((tuple(V[i]), tuple(V[j]))))
                if key in on:
                    edge(ax, V[i], V[j], cam, depth, half, dict(color=ORANGE, lw=4),
                         dict(color=ORANGE, lw=4, alpha=0.45), z=9)
                else:
                    near = (V[i] == nearest).all() or (V[j] == nearest).all()
                    edge(ax, V[i], V[j], cam, depth, half,
                         dict(color=INK if near else "#9a9a9a", lw=1.4 if near else 1.2,
                              alpha=0.75 if near else 1), dict(color="#ffffff", lw=1.1, alpha=0.55),
                         z=8 if near else 3)
        for q in range(6):
            s = cam @ zig[q]
            ax.plot(s[0], s[1], "o", ms=11, color=ORANGE, mec=SURFACE, mew=2, zorder=10)
            o = s[:2] / np.linalg.norm(s[:2])
            ax.text(*(s[:2] + 0.17 * o), "x" + "₀₁₂₀₁₂"[q] + ("" if q < 3 else "′"), fontsize=14,
                    ha="center", va="center", zorder=11)
        ax.set_xlim(-half, half), ax.set_ylim(-half, half), ax.axis("off")
        fig.text(0.045 + 0.465 * k + 0.22, 0.098, "Seen " + name, fontsize=12.5, color=INK2,
                 ha="center")
    footer(fig, "Axes: slopes gₚ₊₁ − gₚ, each between −1 and 1 (circle scaled to length 6). White "
                "lines: parallels and meridians of the hemisphere, every 15°. The pole goes to the "
                "centre of the cube.\nA calibration is a closed 2-form on this cube; the Whitney "
                "calibrations are constant on each simplex of a triangulation of its n-dimensional "
                "analogue.", y=0.022)
    save(fig, "06_tight_span")


if __name__ == "__main__":
    main()
