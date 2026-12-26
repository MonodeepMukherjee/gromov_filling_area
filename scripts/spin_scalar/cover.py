"""Universal covers in the Poincare disc, coloured by the rim, and the half disc of radius pi in them."""
import json

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.colors import hsv_to_rgb
import numpy as np
from numba import njit, prange

from hexagons import arcs, back, go, left, positions

PI = np.pi
OUT = "visualizations/spin_scalar"
PAGE, INK, SUB = "#0b0b0b", "#efefef", "#9c9c9c"


def frames(mate, d):
    """Frames of the arcs and seams of every hexagon, in coordinates based at its first arc, and
    the isometry that rewrites a point beyond seam c in the coordinates of the next hexagon."""
    a = arcs(d); n = len(mate); A = np.empty((n, 3, 3)); Sm = np.empty((n, 3, 3))
    for h in range(0, n, 3):
        F = np.eye(3)
        for c in range(h, h + 3):
            A[c] = F; go(F, a[c]); left(F); Sm[c] = F; go(F, d[c]); left(F)
    X = np.empty((n, 3, 3)); J = np.diag([-1., 1, 1])
    for c in range(n):
        M = Sm[c].copy(); go(M, d[c]); back(M)
        X[c] = Sm[mate[c]] @ J @ M.T @ J
    return a, A, Sm, X


@njit(parallel=False, cache=True)
def classify(P, mate, a, s, A, Sm, X, h0):
    """For each point: hexagon (-1 outside the cover), rim coordinate of the nearest rim point,
    distance to the rim, distance to the nearest seam, number of seams crossed."""
    n = len(P); out = np.empty((n, 5))
    for i in range(n):
        q0, q1, q2 = P[i]; h = h0; k = 0; out[i, 0] = -1
        while k < 200:
            moved = False
            for c in range(3 * h, 3 * h + 3):
                if -q0 * Sm[c, 0, 2] + q1 * Sm[c, 1, 2] + q2 * Sm[c, 2, 2] < 0:
                    Y = X[c]
                    q0, q1, q2 = (Y[0, 0] * q0 + Y[0, 1] * q1 + Y[0, 2] * q2,
                                  Y[1, 0] * q0 + Y[1, 1] * q1 + Y[1, 2] * q2,
                                  Y[2, 0] * q0 + Y[2, 1] * q1 + Y[2, 2] * q2)
                    h = mate[c] // 3; k += 1; moved = True
                    break
            if not moved:
                break
        best = 1e9; seam = 1e9; inside = True
        for c in range(3 * h, 3 * h + 3):
            z = -q0 * A[c, 0, 2] + q1 * A[c, 1, 2] + q2 * A[c, 2, 2]
            if z < 0:
                inside = False
            if z < best:
                best = z
                t = -q0 * A[c, 0, 1] + q1 * A[c, 1, 1] + q2 * A[c, 2, 1]
                p = q0 * A[c, 0, 0] - q1 * A[c, 1, 0] - q2 * A[c, 2, 0]
                out[i, 1] = s[c] + np.arctanh(t / p)
            seam = min(seam, abs(-q0 * Sm[c, 0, 2] + q1 * Sm[c, 1, 2] + q2 * Sm[c, 2, 2]))
        out[i, 2] = np.arcsinh(max(best, 0.)); out[i, 3] = np.arcsinh(seam); out[i, 4] = k
        if inside:
            out[i, 0] = h
    return out


def best(g):
    r = json.load(open(f"results/spin_scalar/constant_curvature_g{g}.json"))[0]
    return r, np.array(r["gluing"]), np.array(r["seams"])


def picture(g, size=1500, ss=2, zoom=1.0, half=False):
    """RGB image of the cover. With half=True the view is centred on a rim point and the half disc
    of radius pi (after rescaling) is kept bright. Also returns area figures for that half disc."""
    r, m, d = best(g); a, A, Sm, X = frames(m, d); s, L = positions(m, a); k = L / 2 / PI
    N = size * ss; t = (np.arange(N) + .5) / N * 2 - 1; x, y = np.meshgrid(t * zoom, -t * zoom)
    rr = x * x + y * y; ok = rr < .9999
    P = np.stack([(1 + rr) / (1 - rr), 2 * x / (1 - rr), 2 * y / (1 - rr)], -1)[ok]
    if half:
        C = A[0].copy(); go(C, a[0] / 2)
    else:                                   # centre of the first hexagon
        c = sum(A[j][:, 0] + Sm[j][:, 0] for j in range(3)); c /= np.sqrt(c[0] ** 2 - c[1:] @ c[1:])
        e = np.array([c[1], 1 + c[1] ** 2 / (1 + c[0]), c[1] * c[2] / (1 + c[0])])
        f = np.array([c[2], c[1] * c[2] / (1 + c[0]), 1 + c[2] ** 2 / (1 + c[0])])
        C = np.stack([c, e, f], 1)
    R = classify(P @ C.T, m, a, s, A, Sm, X, 0)
    rad = np.arccosh(P[:, 0]); ins = R[:, 0] >= 0
    dist = np.where(ins, R[:, 2], 0) / k
    hue = (R[:, 1] / L) % 1
    val = .60 + .40 * np.cos(np.minimum(dist, 3.2) * 2 * PI / .4) ** 2 * .55 + .16 * (R[:, 0] % 2)
    val = np.clip(val, 0, 1) * np.exp(-.035 * R[:, 4])
    rgb = hsv_to_rgb(np.stack([hue, np.full_like(hue, .82), val], -1))
    px = 2 * zoom / size * (1 + P[:, 0]) / 2       # hyperbolic size of a pixel
    line = np.exp(-(R[:, 3] / (1.1 * px)) ** 2)[:, None]
    rgb = rgb * (1 - .75 * line) + .75 * line * np.array([.04, .04, .08])
    rim = np.exp(-(R[:, 2] / (2.6 * px)) ** 2)[:, None]
    rgb = rgb * (1 - rim) + rim
    info = {}
    if half:
        inn = rad < PI * k
        rgb[~inn] *= .22
        edge = np.exp(-((rad - PI * k) / (1.6 * px)) ** 2)[:, None] * ins[:, None]
        rgb = rgb * (1 - edge) + edge * np.array([1, .93, .55])
        w = (4 / (1 - rr[ok]) ** 2) * (2 * zoom / N) ** 2
        info = dict(half_disc=float((w * (inn & ins)).sum() / k ** 2), area=r["area"])
    rgb[~ins] = np.array([.075, .075, .095])
    im = np.full((N, N, 3), .043); im[ok] = rgb
    im = im.reshape(size, ss, size, ss, 3).mean((1, 3))
    return np.clip(im, 0, 1), info, r


def sheet(gs, half, name, title, sub):
    n = len(gs); H = 4.75 if half else 7.1; info = {}
    fig = plt.figure(figsize=(5.4 * n, H), facecolor=PAGE)
    fig.text(.02, 1 - .32 / H, title, color=INK, fontsize=19, weight="bold", va="center")
    fig.text(.02, 1 - .6 / H, sub, color=SUB, fontsize=11.5, va="top", linespacing=1.45)
    for i, g in enumerate(gs):
        im, inf, r = picture(g, half=half); info[g] = inf
        if half:
            im = im[:int(len(im) * .505)]
        h = .96 * 5.4 * len(im) / im.shape[1]
        ax = fig.add_axes([(i + .02) / n, .8 / H, .96 / n, h / H]); ax.imshow(im); ax.axis("off")
        cap = f"Genus {g}   K = {r['K']:.3f}   area = {r['area'] / 2 / PI:.3f} × 2π"
        if half:
            cap = (f"Genus {g}   half disc in the cover {inf['half_disc'] / 2 / PI:.2f} × 2π\n"
                   f"surface {r['area'] / 2 / PI:.2f} × 2π, so covered "
                   f"{inf['half_disc'] / r['area']:.2f} times on average")
        fig.text((i + .5) / n, .68 / H, cap, color=INK, fontsize=12.5, ha="center", va="top",
                 linespacing=1.5)
    fig.savefig(f"{OUT}/{name}", dpi=260, facecolor=PAGE); plt.close(fig)
    return info


if __name__ == "__main__":
    sheet([1, 2, 3], False, "01_universal_covers.png",
          "The cheapest constant-curvature fillings found, unrolled",
          "Universal covers in the Poincaré disc. White curves are lifts of the rim circle. Hue is "
          "the position along the rim, 0 to 2π, seen from inside the same hexagon; bands mark the distance to the rim.\n"
          "Dark lines cut the surface into right-angled hexagons. Curvature is constant and "
          "negative, and no path through the surface is a shortcut between rim points.")
    info = sheet([1, 2, 3], True, "02_half_discs.png",
                 "What the fundamental group costs: the half disc overlaps itself",
                 "Bright: all points of the cover within distance π of one rim point (middle of "
                 "the straight edge). In the cover this region is large.\nDown on the "
                 "surface it wraps round the handles and covers points several times, so its area "
                 "is not a lower bound for the surface unless loops are long.")
    json.dump(info, open("results/spin_scalar/half_discs.json", "w"), indent=1)
    print(info)
