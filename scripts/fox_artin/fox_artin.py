"""Fox-Artin horn grafted on the round hemisphere: geometry, wildness check, area.

The one-ended Fox-Artin arc is an infinite chain stitch shrinking to a point.
Stitch n is built in "log" coordinates (x, y, z) with period 1 in x, then sent to
space by x -> 1 - q^x, transverse scale ~ q^x, so the tail is exactly self-similar.

Run: python3 scripts/fox_artin/fox_artin.py   (about 10 s, < 1 GB)
"""
import itertools
import json
from pathlib import Path

import numpy as np
from scipy.interpolate import CubicSpline

ROOT = Path(__file__).resolve().parents[2]
OUT = ROOT / "results" / "fox_artin" / "fox_artin.json"

Q = 0.74            # contraction per stitch
R0 = 0.075          # tube radius / transverse scale
W = -np.log(Q)      # makes the log map conformal on the axis
STITCH = np.array([
    (0.00, 0.10, -0.15), (0.08, 0.16, 0.18), (0.50, 0.36, 0.20), (1.00, 0.36, 0.05),
    (1.38, 0.00, 0.00), (1.00, -0.36, 0.05), (0.50, -0.36, 0.20), (0.08, -0.16, 0.18),
    (0.00, -0.10, -0.15), (0.20, -0.04, -0.36), (0.75, 0.04, -0.36)])
M = len(STITCH)
LEAD = (-1.0, 0.0, -0.36)   # the straight round cylinder ends here


def log_curve(n_stitch, per_seg=24, lead=True):
    """Points of the arc in log coordinates (n_stitch stitches)."""
    pts = np.concatenate([STITCH + [n, 0, 0] for n in range(n_stitch + 1)])
    if lead:
        pts = np.vstack([LEAD, (-0.35, 0.0, -0.36), pts])
        bc = ((1, np.array([0.6, 0, 0])), (2, np.zeros(3)))
    else:
        bc = "natural"
    cs = CubicSpline(np.arange(len(pts)), pts, bc_type=bc)
    last = len(pts) - M
    return cs(np.linspace(0, last, last * per_seg + 1))


def to_space(p):
    """Log coordinates -> space (axis = 3rd coordinate) and local scale."""
    x = p[:, 0]
    s = np.where(x > 0, Q ** np.maximum(x, 0), 1.0)
    ax = np.where(x > 0, 1 - s, W * x)
    return np.stack([W * s * p[:, 1], W * s * (p[:, 2] - LEAD[2]), ax], 1), s


def tube(c, r, n_ang=48):
    """Tube mesh (parallel-transported frame) with radius r along the curve c."""
    t = np.gradient(c, axis=0)
    t /= np.linalg.norm(t, axis=1)[:, None]
    u = np.zeros_like(c)
    u[0] = np.cross(t[0], [0, 1.0, 0])
    u[0] /= np.linalg.norm(u[0])
    for i in range(1, len(c)):
        v = u[i - 1] - t[i] * (u[i - 1] @ t[i])
        u[i] = v / np.linalg.norm(v)
    w = np.cross(t, u)
    a = np.linspace(0, 2 * np.pi, n_ang + 1)
    nrm = np.cos(a)[None, :, None] * u[:, None] + np.sin(a)[None, :, None] * w[:, None]
    return c[:, None] + r[:, None, None] * nrm, nrm


def mesh_area(p):
    a, b, c, d = p[:-1, :-1], p[1:, :-1], p[1:, 1:], p[:-1, 1:]
    def tri(x, y, z):
        return 0.5 * np.linalg.norm(np.cross(y - x, z - x), axis=-1).sum()
    return tri(a, b, c) + tri(a, c, d)


def clearance(n_stitch=5):
    """min over non-neighbouring points of |c_i-c_j| / (r_i+r_j); > 1 = embedded."""
    c, s = to_space(log_curve(n_stitch, 16))
    r = R0 * W * s
    arc = np.r_[0, np.cumsum(np.linalg.norm(np.diff(c, axis=0), axis=1))]
    best = np.inf
    for i in range(len(c)):
        far = np.abs(arc - arc[i]) > np.pi * (r + r[i])
        best = min(best, (np.linalg.norm(c - c[i], axis=1) / (r + r[i]))[far].min())
    # local condition: tube radius below radius of curvature
    d1 = np.gradient(c, arc, axis=0)
    k = np.linalg.norm(np.gradient(d1, arc, axis=0), axis=1)
    return float(best), float((k * r)[2:-2].max())


# ---------------------------------------------------------------- wildness
def diagram(n_stitch=7, per_seg=12, tilt=(0.031, 0.017), flat=False):
    """Crossings of the bi-infinite periodic pattern seen from +z.
    Returns [(t_under, t_over, sign)] with t in units of stitches."""
    p = log_curve(n_stitch, per_seg, lead=False)
    xy = p[:, :2] + p[:, 2:3] * np.array(tilt)
    if flat:  # control: height decreasing along the arc, so nothing is hooked
        p = np.column_stack([p[:, :2], -np.arange(len(p))])
    d = np.diff(xy, axis=0)
    out = []
    for i in range(len(d)):
        j = np.arange(i + 2, len(d))
        den = d[i, 0] * d[j, 1] - d[i, 1] * d[j, 0]
        e = xy[j] - xy[i]
        with np.errstate(divide="ignore", invalid="ignore"):
            a = (e[:, 0] * d[j, 1] - e[:, 1] * d[j, 0]) / den
            b = (e[:, 0] * d[i, 1] - e[:, 1] * d[i, 0]) / den
        for k in np.flatnonzero((a >= 0) & (a < 1) & (b >= 0) & (b < 1)):
            jj, ta, tb = j[k], i + a[k], j[k] + b[k]
            zi = p[i, 2] + a[k] * (p[i + 1, 2] - p[i, 2])
            zj = p[jj, 2] + b[k] * (p[jj + 1, 2] - p[jj, 2])
            un, ov, du, do = ((ta, tb, d[i], d[jj]) if zi < zj else (tb, ta, d[jj], d[i]))
            sign = int(np.sign(do[0] * du[1] - do[1] * du[0]))
            out.append((un / (M * per_seg), ov / (M * per_seg), sign))
    return sorted(out), xy, p


def mul(a, b):
    """Apply a, then b."""
    return tuple(b[i] for i in a)


def inv(a):
    r = [0] * len(a)
    for i, x in enumerate(a):
        r[x] = i
    return tuple(r)


def periodic_reps(period, limit=1, flat=False):
    """Meridian colourings of the pattern by 5-cycles of A5, invariant under
    translation by `period` stitches, nonabelian, and with trivial loop around the
    whole horn (needed because that loop contracts past the wild point)."""
    cr, xy, _ = diagram(flat=flat)
    lo = 3
    base = [c for c in cr if lo <= c[0] < lo + 1]
    m = len(base)
    unders = [b[0] - lo for b in base]

    def arc_of(t):  # arc index mod period*m; arc k starts at the k-th under-crossing
        n = int(np.floor(t))
        k = int(np.searchsorted(unders, t - n, side="right")) - 1
        return (n * m + k) % (period * m)

    N = period * m
    rel = []
    for s in range(period):
        for u, o, sg in base:
            i = arc_of(u - lo + s + 1e-9)
            rel.append(((i - 1) % N, i, arc_of(o - lo + s), sg))
    cyc = [g for g in itertools.permutations(range(5))
           if len({0, g[0], g[g[0]], g[g[g[0]]], g[g[g[g[0]]]]}) == 5]

    # strands met by a vertical cut, ordered by y (several cuts: a consistency check)
    def cut_at(X):
        sg = np.flatnonzero((xy[:-1, 0] - X) * (xy[1:, 0] - X) < 0)
        return sorted((xy[i, 1], (i + 0.5) / (M * 12), int(np.sign(xy[i + 1, 0] - xy[i, 0])))
                      for i in sg)

    cuts = [cut_at(lo + 0.6 + 0.1 * k) for k in range(13)]
    cut = cut_at(lo + 1.7)

    def close(col):
        """Propagate the Wirtinger relations; None on contradiction."""
        col, size = dict(col), -1
        while size != len(col):
            size = len(col)
            for a, b, o, s in rel:
                if o not in col:
                    continue
                g = col[o] if s > 0 else inv(col[o])
                if a in col:
                    v = mul(mul(inv(g), col[a]), g)
                    if col.setdefault(b, v) != v:
                        return None
                elif b in col:
                    col[a] = mul(mul(g, col[b]), inv(g))
        return col

    def product(col):
        def one(strands):
            e = tuple(range(5))
            for _, t, s in strands:
                g = col[arc_of(t - lo)]
                e = mul(e, g if s > 0 else inv(g))
            return e == tuple(range(5))
        ok = [one(c) for c in cuts]
        assert all(ok) or not any(ok), "loop product must not depend on the cut"
        return ok[0]

    found = []

    def rec(col):
        if len(found) >= limit:
            return
        if len(col) == N:
            v = set(col.values())
            if any(mul(a, b) != mul(b, a) for a in v for b in v) and product(col):
                assert all(col[b] == mul(mul(inv(g), col[a]), g) for a, b, o, s in rel
                           for g in [col[o] if s > 0 else inv(col[o])])
                found.append([col[i] for i in range(N)])
            return
        i = next(k for k in range(N) if k not in col)
        for g in cyc:
            c2 = close({**col, i: g})
            if c2 is not None:
                rec(c2)

    c0 = close({0: cyc[0]})
    if c0 is not None:
        rec(c0)
    return m, len(cut), found


# ---------------------------------------------------------------- area
def horn_area(per_seg=48, n_ang=96):
    """Area of the infinite horn at unit size (geometric series in the stitches)."""
    n = 6
    c, s = to_space(log_curve(n, per_seg))
    p, _ = tube(c, R0 * W * s, n_ang)
    step = M * per_seg
    k = 2 * per_seg + 3 * step        # first stitches directly ...
    head = mesh_area(p[:k + 1])
    one = mesh_area(p[k:k + step + 1])    # ... then ratio Q^2 per stitch
    two = mesh_area(p[k + step:k + 2 * step + 1])
    return head + one / (1 - Q ** 2), two / one


def attack():
    clear, bend = clearance()
    reps = {}
    for period in (1, 2, 3):
        m, strands, f = periodic_reps(period)
        reps[period] = f
        if f:
            break
    coarse, _ = horn_area(24, 48)
    area, ratio = horn_area()
    r = R0 * W
    rows = []
    for size in np.geomspace(1.0, 1e-3, 13):
        rho = np.arcsin(r * size)
        cyl = 2 * np.pi * r * size * rho      # straight collar of length rho
        ex = area * size ** 2 + cyl - 2 * np.pi * (1 - np.cos(rho))
        rows.append(dict(size=float(size), hole_radius=float(rho), excess=float(ex),
                         area_over_2pi=float(1 + ex / (2 * np.pi))))
    return dict(q=Q, tube_ratio=R0, clearance=clear, max_curvature_times_radius=bend,
                crossings_per_stitch=m, strands_at_cut=strands,
                a5_representation=dict(period=period, images=reps[period]),
                horn_area_unit=area, horn_area_coarse=coarse,
                stitch_area_ratio=ratio, q_squared=Q ** 2, sweep=rows)


if __name__ == "__main__":
    res = attack()
    OUT.parent.mkdir(parents=True, exist_ok=True)
    OUT.write_text(json.dumps(res, indent=1) + "\n")
    print(json.dumps({k: v for k, v in res.items() if k != "sweep"}))
    for w in res["sweep"]:
        print(w)
