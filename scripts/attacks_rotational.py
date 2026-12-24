#!/usr/bin/env python3
"""Ten rotationally symmetric attacks on the filling area of the circle.

Metric du^2 + f(u)^2 dv^2 on u in [0, U], v in [0, 2*pi). The rim is u = U. At u = 0 either the
circle is a point (a disk, k = 0) or it is glued to itself by the rotation 2*pi/k (k = 1: an
annulus, which retracts onto its rim and is only a sanity control; k = 2: a Mobius band;
k >= 3: the rim wraps k times round a core circle, not a surface). For k >= 2 the rim is not a
retract.

Score = area / min(d(rim 0, rim v) / |v|)^2, to be compared with 2*pi. Distances are shortest
paths in a grid graph, which over-estimates them, so coarse scores err on the LOW side.
"""
import json
import pathlib
import sys
from math import gcd

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
from scipy.optimize import minimize
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import dijkstra

OUT = pathlib.Path(__file__).resolve().parent.parent / "results" / "attacks_rotational"
TWO_PI = 2 * np.pi
def stencil(radius):
    """Primitive grid directions up to the given radius (one of each +- pair)."""
    return [(a, b) for a in range(radius + 1) for b in range(-radius, radius + 1)
            if (a > 0 or b > 0) and gcd(a, abs(b)) == 1]


def score(f, U, k, nu, nv, radius=4):
    """f is a vectorised profile on [0, 1] (argument u/U)."""
    du = U / nu
    dv = TWO_PI / nv
    fs = f(np.linspace(0, 1, 2 * nu + 1))  # samples at half steps
    ids = np.arange((nu + 1) * nv).reshape(nu + 1, nv)
    if k == 0:
        ids[0] = 0
    else:
        ids[0] = np.arange(nv) % (nv // k)
    rows, cols, data = [], [], []
    j = np.arange(nv)
    for a, b in stencil(radius):
        for i in range(nu + 1 - a):
            if a == 0 and i == 0 and k == 0:
                continue
            # Simpson rule along the straight coordinate segment
            x = np.linspace(i, i + a, 9)
            g = np.interp(x, np.arange(2 * nu + 1) / 2, fs)
            sp = np.hypot(a * du, g * b * dv)
            w = (sp[0] + sp[-1] + 4 * sp[1:-1:2].sum() + 2 * sp[2:-1:2].sum()) / 24
            rows.append(ids[i, j])
            cols.append(ids[i + a, (j + b) % nv])
            data.append(np.full(nv, w))
    r, c, d = map(np.concatenate, (rows, cols, data))
    # keep the shortest of parallel edges (csr_matrix would add them)
    lo, hi = np.minimum(r, c), np.maximum(r, c)
    keep = lo != hi
    lo, hi, d = lo[keep], hi[keep], d[keep]
    order = np.lexsort((d, hi, lo))
    lo, hi, d = lo[order], hi[order], d[order]
    first = np.r_[True, (np.diff(lo) != 0) | (np.diff(hi) != 0)]
    n = (nu + 1) * nv
    graph = csr_matrix((d[first], (lo[first], hi[first])), shape=(n, n))
    dist = dijkstra(graph, directed=False, indices=ids[nu, 0])
    js = np.arange(1, nv // 2 + 1)
    ratio = np.min(dist[ids[nu, js]] / (js * dv))
    area = TWO_PI * U * np.mean((fs[1:] + fs[:-1]) / 2)
    return float(area / ratio ** 2)


def knots(values):
    xs = np.linspace(0, 1, len(values))
    return lambda t: np.interp(t, xs, values)


def clip(p, lo, hi):
    return float(np.clip(p, lo, hi))


# name, k, parameters -> (profile, U), starting points
def cap(p):
    a = clip(p[0], 0.2, 3.0)
    return (lambda t: np.sin(a * t)), a


def spheroid(p):
    c = clip(p[0], 0.1, 4.0)
    s = np.linspace(0, np.pi / 2, 2001)
    arc = np.r_[0, np.cumsum(np.hypot(np.cos(s), c * np.sin(s))[1:] * (s[1] - s[0]))]
    return (lambda t: np.sin(np.interp(t * arc[-1], arc, s))), float(arc[-1])


def cone(p):
    slope = clip(p[0], 0.05, 3.0)
    return (lambda t: slope * t), 1.0


def can(p):
    h = clip(p[0], 0.0, 4.0)
    U = np.pi / 2 + h
    return (lambda t: np.sin(np.minimum(t * U, np.pi / 2))), U


def free_disk(p):
    U = float(np.exp(clip(p[0], -2, 2)))
    vals = np.r_[0.0, np.exp(np.clip(p[1:], -4, 1.5))]
    return knots(vals), U


def flat_band(p):
    U = float(np.exp(clip(p[0], -3, 2)))
    return (lambda t: np.ones_like(t)), U


def cosh_band(p):
    U = float(np.exp(clip(p[0], -3, 1.5)))
    c = clip(p[1], -1.5, 1.5)  # c > 0 hyperbolic, c < 0 spherical
    r = np.sqrt(abs(c))
    g = np.cosh if c >= 0 else np.cos
    return (lambda t: g(r * U * t) if c >= 0 else g(min(r * U, 1.5) * t)), U


def free_band(p):
    U = float(np.exp(clip(p[0], -3, 1.5)))
    return knots(np.exp(np.clip(p[1:], -3, 1.5))), U


HEMI = [np.log(np.pi / 2)] + list(np.log(np.sin(np.linspace(0, np.pi / 2, 6)[1:])))
BAND = [np.log(0.8)] + [0.0] * 5
ATTACKS = [
    ("R01_spherical_caps", 0, cap, [[1.2], [2.0]]),
    ("R02_spheroid_caps", 0, spheroid, [[0.6], [1.6]]),
    ("R03_cones", 0, cone, [[0.5], [1.2]]),
    ("R04_capped_cylinders", 0, can, [[0.3], [1.5]]),
    ("R05_free_disk_profile", 0, free_disk, [HEMI, [0.5] + [0.0] * 5]),
    ("R06_flat_mobius", 2, flat_band, [[0.0], [-1.0]]),
    ("R07_curved_mobius", 2, cosh_band, [[0.0, 0.5], [0.0, -0.5]]),
    ("R08_free_mobius", 2, free_band, [BAND, [0.0, -0.7, -0.4, -0.2, 0.0, 0.1]]),
    ("R09_triple_wrap_free", 3, free_band, [BAND, [0.0, -1.0, -0.6, -0.3, 0.0, 0.1]]),
    ("R10_sixfold_wrap_free", 6, free_band, [BAND, [0.0, -1.5, -0.9, -0.5, -0.2, 0.0]]),
]


def run(name, k, family, starts):
    def obj(p):
        return score(*family(p), k, 24, 144)

    best = min((minimize(obj, x0, method="Powell",
                         options={"maxfev": 90 * len(x0), "xtol": 1e-3, "ftol": 1e-5})
                for x0 in starts), key=lambda r: r.fun)
    f, U = family(best.x)
    levels = {f"{nu}x{nv}": score(f, U, k, nu, nv)
              for nu, nv in ((24, 144), (48, 360), (96, 720))}
    # re-measure the winner with far more path directions: less upward bias in distances
    for radius in (8, 12):
        levels[f"96x720 r{radius}"] = score(f, U, k, 96, 720, radius)
    out = {"name": name, "k": k, "params": [float(x) for x in np.atleast_1d(best.x)],
           "U": U, "profile": [float(v) for v in f(np.linspace(0, 1, 41))], "scores": levels}
    (OUT / f"{name}.json").write_text(json.dumps(out, indent=1))
    print(name, {a: round(v, 4) for a, v in levels.items()}, flush=True)
    return out


def figure(results):
    plt.style.use("dark_background")
    fig = plt.figure(figsize=(16, 9))
    grid = fig.add_gridspec(3, 5, height_ratios=[1.7, 1, 1])
    ax = fig.add_subplot(grid[0, :])
    colors = plt.cm.turbo(np.linspace(0.08, 0.92, len(results)))
    for i, (r, c) in enumerate(zip(results, colors)):
        v = r["scores"]["96x720 r12"]
        ax.bar(i, v, color=c)
        ax.text(i, v + 0.1, f"{v:.3f}", ha="center", fontweight="bold")
        t = np.linspace(0, r["U"], 41)
        p = np.array(r["profile"])
        sub = fig.add_subplot(grid[1 + i // 5, i % 5])
        sub.fill_between(t, -p, p, color=c, alpha=0.85)
        sub.set_title(f"{r['name'][:3]}  U={r['U']:.2f}", fontsize=10)
        sub.set_aspect("equal", adjustable="datalim")
    ax.axhline(TWO_PI, color="white", ls="--")
    ax.text(len(results) - 0.5, TWO_PI - 0.5, "2π", ha="right")
    ax.set_xticks(range(len(results)), [r["name"][4:].replace("_", " ") for r in results],
                  fontsize=8.5)
    ax.set_ylabel("rescaled area (96x720, 12-step directions)")
    fig.suptitle("Ten rotationally symmetric attacks: best filling found in each family",
                 fontsize=16, fontweight="bold")
    fig.tight_layout()
    fig.savefig(OUT / "attacks.png", dpi=160)


if __name__ == "__main__":
    OUT.mkdir(parents=True, exist_ok=True)
    wanted = sys.argv[1:]
    for a in ATTACKS:
        if not wanted or a[0][:3] in wanted:
            run(*a)
    if not wanted:
        figure([json.loads((OUT / f"{a[0]}.json").read_text()) for a in ATTACKS])
