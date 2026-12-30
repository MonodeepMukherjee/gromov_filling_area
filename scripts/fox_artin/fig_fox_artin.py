"""Figures for the Fox-Artin horn (reads results/fox_artin/fox_artin.json).

01: z-buffer rendering of the hemisphere with the wild horn, and a close-up.
02: strand diagram with the A5 certificate, area law, position among the bounds.
"""
import json

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt  # noqa: E402
import numpy as np  # noqa: E402
from scipy.ndimage import gaussian_filter  # noqa: E402

import fox_artin as fa  # noqa: E402

VIS = fa.ROOT / "visualizations" / "fox_artin"
BG = np.array([13, 16, 32]) / 255
INK, INK2, BLUE, ORANGE = "#191919", "#666666", "#257de0", "#f47230"


class Canvas:
    """Orthographic z-buffer filled with dense surface samples."""

    def __init__(self, w, h, centre, scale, right, up):
        self.w, self.h, self.c, self.s = w, h, np.array(centre, float), scale
        self.r = np.array(right, float) / np.linalg.norm(right)
        u = np.array(up, float) - self.r * np.dot(up, self.r)
        self.u = u / np.linalg.norm(u)
        self.v = np.cross(self.r, self.u)      # towards the viewer
        self.z = np.full(w * h, -np.inf)
        self.img = np.tile(BG, (w * h, 1))

    def patch(self, f, na, nb, colour, chunk=150):
        """f(a, b) -> points, normals on the unit square; sampled na x nb."""
        b = (np.arange(nb) + 0.5) / nb
        for lo in range(0, na, chunk):
            a = (np.arange(lo, min(lo + chunk, na)) + 0.5) / na
            p, n = f(a, b)
            p, n = p.reshape(-1, 3), n.reshape(-1, 3)
            q = p - self.c
            x = np.floor(q @ self.r * self.s + self.w / 2).astype(int)
            y = np.floor(self.h / 2 - q @ self.u * self.s).astype(int)
            z = q @ self.v
            ok = (x >= 0) & (x < self.w) & (y >= 0) & (y < self.h)
            k, z, n = (y * self.w + x)[ok], z[ok], n[ok]
            keep = z > self.z[k]
            k, z, n = k[keep], z[keep], n[keep]
            o = np.argsort(z, kind="stable")      # last write = nearest
            self.z[k[o]] = z[o]
            self.img[k[o]] = self.shade(n[o], colour)

    def shade(self, n, colour):
        n = n * np.where(n @ self.v < 0, -1, 1)[:, None]
        key = -0.55 * self.r + 0.6 * self.u + 0.6 * self.v
        key /= np.linalg.norm(key)
        half = (key + self.v) / np.linalg.norm(key + self.v)
        dif = np.clip(n @ key, 0, 1)[:, None]
        rim = (1 - np.clip(n @ self.v, 0, 1))[:, None] ** 3
        spec = np.clip(n @ half, 0, 1)[:, None] ** 60
        return np.array(colour) * (0.25 + 0.8 * dif) + 0.35 * spec + 0.18 * rim

    def image(self, occl):
        z = self.z.reshape(self.h, self.w)
        back = np.isinf(z)
        zz = np.where(back, z[~back].min(), z)
        im = self.img.reshape(self.h, self.w, 3).copy()
        for sig in (6, 18):
            d = np.clip((gaussian_filter(zz, sig) - zz) / occl, 0, 1)
            im *= np.where(back, 1, 1 - 0.3 * d)[..., None]
        im = np.clip(im, 0, 1)
        return im.reshape(self.h // 2, 2, self.w // 2, 2, 3).mean((1, 3))


def horn_patch(size, n_stitch, z0, up_to=None):
    c, s = fa.to_space(fa.log_curve(n_stitch, 40))
    c, s = c[:up_to], s[:up_to]
    c = (c - [0, 0, c[0, 2]]) * size + [0, 0, z0]
    r = fa.R0 * fa.W * s * size
    _, nrm = fa.tube(c, r, 4)
    e1, e2 = nrm[:, 0], nrm[:, 1]
    i = np.r_[0, np.cumsum(np.linalg.norm(np.diff(c, axis=0), axis=1))]

    def f(a, b):
        t = a * i[-1]
        def ip(v):
            return np.stack([np.interp(t, i, v[:, k]) for k in range(3)], 1)
        th = 2 * np.pi * b
        n = (np.cos(th)[None, :, None] * ip(e1)[:, None]
             + np.sin(th)[None, :, None] * ip(e2)[:, None])
        return ip(c)[:, None] + np.interp(t, i, r)[:, None, None] * n, n
    return f


def hemisphere(a, b):
    th, ph = 0.5 * np.pi * a, 2 * np.pi * b
    n = np.stack([np.sin(th)[:, None] * np.cos(ph), np.sin(th)[:, None] * np.sin(ph),
                  np.cos(th)[:, None] * np.ones_like(ph)], -1)
    return n, n


def boundary(a, b):
    ph, t = 2 * np.pi * a, 2 * np.pi * b
    e = np.stack([np.cos(ph), np.sin(ph), 0 * ph], 1)[:, None]
    n = np.cos(t)[None, :, None] * e + np.sin(t)[None, :, None] * np.array([0, 0, 1.0])
    return e + 0.012 * n, n


def hero():
    size, w, h = 1.0, 3840, 4320
    tilt = np.radians(20)
    up = (0, np.sin(tilt), np.cos(tilt))
    left = Canvas(w, h, (0, 0, 0.93), 1560, (1, 0, 0), up)
    left.patch(hemisphere, 4000, 11000, (0.20, 0.50, 0.85))
    left.patch(boundary, 11000, 130, (0.95, 0.95, 0.98))
    left.patch(horn_patch(size, 14, 1.0), 16000, 300, (0.95, 0.47, 0.22))
    a = left.image(0.12)
    # the same horn seen from the front of its stitches, lying down
    k = fa.M * 40 * 14
    c, _ = fa.to_space(fa.log_curve(14, 40))
    mid = (0, 0.5 * (c[:, 1].min() + c[:, 1].max()), 0.66)
    right = Canvas(w, h // 2, mid, 2700, (0, 0, 1), (1, 0, 0))
    right.patch(horn_patch(1.0, 14, 0.0, k), 26000, 800, (0.95, 0.47, 0.22))
    b = right.image(0.03)

    fig = plt.figure(figsize=(19.2, 10.8), dpi=200, facecolor=BG)
    ax = fig.add_axes([0, 0, 0.5, 1])
    ax.imshow(a, interpolation="none")
    ax.axis("off")
    ax = fig.add_axes([0.5, 0.27, 0.5, 0.5])
    ax.imshow(b, interpolation="none")
    ax.axis("off")
    res = json.loads(fa.OUT.read_text())
    ex = res["sweep"][0]["area_over_2pi"]
    t = dict(color="#efefef", ha="left", va="top")
    fig.text(0.51, 0.95, "A wild filling of the circle", fontsize=32, weight="bold", **t)
    fig.text(0.51, 0.885, "Round hemisphere with a Fox–Artin horn grafted at the pole. "
             "The boundary circle keeps\nits distances, and the disc is wildly embedded "
             "at the tip.", fontsize=15, linespacing=1.5, **t)
    fig.text(0.51, 0.25, "Close-up: each loop is pulled through the previous one. "
             f"Scale {fa.Q} per stitch.", fontsize=15, **t)
    fig.text(0.51, 0.18, f"Area shown: {ex:.3f} × 2π. Smaller horns approach 2π from above.",
             fontsize=17, weight="bold", **t)
    fig.text(0.51, 0.125, "Area only sees the intrinsic metric, so wildness gives neither a "
             "counterexample\nnor a better lower bound. The conjecture stays open for "
             "genus ≥ 2.", fontsize=15, linespacing=1.5, **t)
    fig.savefig(VIS / "01_fox_artin_filling.png", facecolor=BG)
    plt.close(fig)


def analysis():
    res = json.loads(fa.OUT.read_text())
    plt.rcParams.update({"font.size": 11, "axes.edgecolor": "#bbbbbb", "text.color": INK,
                         "axes.labelcolor": INK2, "xtick.color": INK2, "ytick.color": INK2})
    fig = plt.figure(figsize=(15, 9.6), dpi=200, facecolor="white")
    g = fig.add_gridspec(2, 2, height_ratios=[1, 1], hspace=0.42, wspace=0.2,
                         left=0.06, right=0.97, top=0.88, bottom=0.08)
    fig.text(0.06, 0.955, "Fox–Artin horn against Gromov's 2π: what wildness does and "
             "does not change", fontsize=18, weight="bold")

    # (a) one period of the diagram, broken at under-crossings
    ax = fig.add_subplot(g[0, :])
    cr, xy, _ = fa.diagram(n_stitch=10, per_seg=48)
    n = fa.M * 48
    t = np.arange(len(xy)) / n
    unders = np.array([c[0] for c in cr])
    segs = np.r_[0, unders, t[-1]]
    perms = res["a5_representation"]["images"][0]
    names = {}
    m = res["crossings_per_stitch"]
    for a, b in zip(segs[:-1], segs[1:]):
        k = (t > a + 0.007) & (t < b - 0.007)
        ax.plot(*xy[k].T, color=ORANGE, lw=4, solid_capstyle="round")
    first = int(np.searchsorted(unders, 3))
    for j in range(-m, 5 * m):    # arc j starts at under-crossing first + j
        a, b = unders[first + j], unders[first + j + 1]
        p = tuple(perms[j % (3 * m)])
        x = xy[int(0.5 * (a + b) * n), 0]
        if not 3.02 < x < 6.55:
            continue
        names.setdefault(p, chr(ord("a") + len(names)))
        i = int(0.5 * (a + b) * n)
        ax.text(*xy[i], names[p], ha="center", va="center", fontsize=11, weight="bold",
                bbox=dict(boxstyle="circle,pad=0.22", fc="white", ec=INK2, lw=0.8))
    ax.set_xlim(2.95, 6.6)
    ax.set_ylim(-0.47, 0.47)
    ax.axis("off")

    def cyc(p):
        o = [0]
        while p[o[-1]] != 0:
            o.append(p[o[-1]])
        return "(" + "".join(str(x + 1) for x in o) + ")"
    ax.set_title("Why it is wild: meridians of the stitches map to non-commuting 5-cycles "
                 "in A₅, repeating every 3 stitches, however close to the tip",
                 loc="left", fontsize=12.5, weight="bold")
    ax.text(0, -0.05, "     ".join(f"{v} = {cyc(k)}" for k, v in names.items()),
            transform=ax.transAxes, fontsize=11.5, color=INK2)

    # (b) excess area
    ax = fig.add_subplot(g[1, 0])
    s = np.array([r["size"] for r in res["sweep"]])
    e = np.array([r["excess"] for r in res["sweep"]])
    ax.loglog(s, e, color=BLUE, lw=2, marker="o", ms=7, mec="white", mew=1.2)
    ax.set_xlabel("horn scale s (axial length ≈ 1.3 s, hemisphere radius = 1)")
    ax.set_ylabel("area − 2π")
    ax.set_title("The price of wildness goes to zero, but stays positive", loc="left",
                 fontsize=12.5, weight="bold")
    ax.text(0.05, 0.88, f"area − 2π ≈ {e[-1] / s[-1] ** 2:.3f} · s²",
            transform=ax.transAxes, fontsize=12)
    ax.grid(color="#eeeeee", lw=0.8)
    ax.set_axisbelow(True)
    ax.spines[["top", "right"]].set_visible(False)

    # (c) bounds
    ax = fig.add_subplot(g[1, 1])
    ex = res["sweep"][0]["area_over_2pi"]
    ax.plot([0.68, 1], [0, 0], color="#d5d5d5", lw=10, solid_capstyle="butt", zorder=1)
    ax.plot([1, ex], [0, 0], color=ORANGE, lw=10, solid_capstyle="butt", zorder=1)
    ax.plot([np.pi / 16 * np.pi, 0.68], [0, 0], "o", ms=11, color=BLUE, mec="white",
            mew=2, zorder=3)
    ax.plot([1, 1], [-0.25, 0.25], color=INK, lw=2, zorder=4)
    for x, y, s_, ha in [
            (np.pi ** 2 / 16, 0.32, "π²/2 in μH²\n(Lean, this repo)\n0.617", "center"),
            (0.68, -0.32, "1.36π\nBriggs–Wells 2026\n0.680", "center"),
            (1.0, 0.32, "hemisphere\n2π", "center"),
            (1.0, -0.32, f"wild horns shown here\n1 < area/2π ≤ {ex:.3f}", "center"),
            (0.84, 0.12, "open gap, genus ≥ 2: unchanged", "center")]:
        ax.text(x, y, s_, ha=ha, va="bottom" if y > 0 else "top", fontsize=11)
    ax.set_xlim(0.55, 1.12)
    ax.set_ylim(-1.1, 1.1)
    ax.set_yticks([])
    ax.set_xlabel("filling area / 2π")
    ax.set_title("No bound moves", loc="left", fontsize=12.5, weight="bold")
    ax.spines[["top", "right", "left"]].set_visible(False)
    fig.savefig(VIS / "02_fox_artin_analysis.png")
    plt.close(fig)


if __name__ == "__main__":
    import sys
    VIS.mkdir(parents=True, exist_ok=True)
    if "02" not in sys.argv:
        hero()
    if "01" not in sys.argv:
        analysis()
