"""Stage 3: calibrations in Eguchi-Hanson and Gibbons-Hawking spaces, Wirtinger, flat disks.

    .venv/bin/python3 scripts/calabi_yau/gibbons_hawking.py

Writes results/calabi_yau/gibbons_hawking.json.

1. Eguchi-Hanson in C^2/{+-1}: potential phi(s), s = |z|^2, with phi'(s) = sqrt(s^2 + a^4)/s.
   Check the Monge-Ampere equation det(d dbar phi) = 1 by finite differences, and that the
   projection to the exceptional sphere is 1-Lipschitz.
2. Gibbons-Hawking form: V = eps + sum 1/(2|x - p_i|), fibre period 2 pi. Fibres over a segment
   on the axis form holomorphic disks. A disk is a valid filling when its boundary does not curve
   towards it (exact, from V') and no Clairaut geodesic beats the boundary (numerical). Their
   normalised area R is computed in closed form.
3. Calibration landscape: for the fibre over x, every surface bounded by it once has area at
   least 2 pi max_n min_c |n.(c - x)| over the relative periods c; normalised, Q(x).
4. Wirtinger: Kaehler angles of random real 2-planes in C^n.
5. Holomorphic graphs w = c z^m over the unit disk in C^2: all have shortcuts (Gauss-Bonnet).
"""
from __future__ import annotations

import json
import math
from pathlib import Path

import numpy as np
from scipy.sparse import coo_matrix
from scipy.sparse.csgraph import dijkstra

ROOT = Path(__file__).resolve().parents[2]
OUT = ROOT / "results" / "calabi_yau"
PI = math.pi


# ---------------------------------------------------------------- 1. Eguchi-Hanson
def eh_phi(s, a2):
    r = np.sqrt(s ** 2 + a2 ** 2)
    return r + a2 * np.log(s / (a2 + r))


def eh_monge_ampere(n=400, a2=2.0, h=1e-4, seed=0):
    """det of the complex Hessian of phi(|z|^2), by central differences, at random points."""
    rng = np.random.default_rng(seed)
    z = (rng.normal(size=(n, 2)) + 1j * rng.normal(size=(n, 2))) * rng.uniform(0.2, 3, (n, 1))
    def F(w):
        return eh_phi(np.sum(np.abs(w) ** 2, -1), a2)
    dets = []
    for p in z:
        H = np.zeros((2, 2), complex)
        for i in range(2):
            for j in range(2):
                # d_i dbar_j = 1/4 (d_xi - i d_yi)(d_xj + i d_yj)
                acc = 0
                for (ci, di) in ((1, 1), (-1j, 1j)):
                    for (cj, dj) in ((1, 1), (1j, 1j)):
                        e_i, e_j = np.zeros(2, complex), np.zeros(2, complex)
                        e_i[i], e_j[j] = di * h, dj * h
                        d2 = (F(p + e_i + e_j) - F(p + e_i - e_j) - F(p - e_i + e_j)
                              + F(p - e_i - e_j)) / (4 * h * h)
                        acc += ci * cj * d2
                H[i, j] = acc / 4
        dets.append(np.real(np.linalg.det(H)))
    dets = np.array(dets)
    # projection to the exceptional sphere: ratio of base metrics a^2/sqrt(s^2+a^4) <= 1
    s = np.sum(np.abs(z) ** 2, 1)
    lip = a2 / np.sqrt(s ** 2 + a2 ** 2)
    return {"a2": a2, "n_points": n, "det_mean": float(dets.mean()),
            "det_max_dev": float(np.abs(dets - 1).max()),
            "projection_lipschitz_max": float(lip.max()),
            "exceptional_sphere_area": 2 * PI * a2,
            "equator_length": 2 * PI * math.sqrt(a2 / 2)}


# ---------------------------------------------------------------- 2. holomorphic disks
def V_axis(z, centres, eps):
    return eps + sum(1 / (2 * abs(z - c)) for c in centres)


def disk_of_revolution(z0, z1, centres, eps, npts=4000):
    """Fibres over the axis segment from the centre z0 to z1: profile r(rho) = 1/sqrt(V)."""
    t = np.linspace(0, 1, npts + 1)[1:]
    zs = z0 + (z1 - z0) * (1 - (1 - t) ** 2)          # dense near the centre
    zs = np.r_[z0, zs]
    V = np.array([V_axis(z, centres, eps) if z != z0 else np.inf for z in zs])
    sq = np.sqrt(V[1:])
    dz = np.abs(np.diff(zs))
    # rho = integral sqrt(V) dz: near a centre V ~ 1/(2|z - c|), integrate analytically
    mid = 0.5 * (zs[1:] + zs[:-1])
    rho_step = np.sqrt(np.array([V_axis(z, centres, eps) for z in mid])) * dz
    rho_step[0] = math.sqrt(2 * abs(zs[1] - z0))       # integral of 1/sqrt(2u) du
    rho = np.r_[0, np.cumsum(rho_step)]
    r = np.r_[0, 1 / sq]
    area = 2 * PI * abs(z1 - z0)
    return rho, r, area


def clairaut_valid(rho, r, n_c=400, nu=3000):
    """Is the boundary circle of the disk of revolution free of shortcuts?

    A geodesic leaving the boundary inward with Clairaut constant c = r sin(angle) turns at the
    first radius rho* < rho_b (going inward) where r = c, and comes back to the boundary after
    the angle dth(c), having length len(c). The boundary arc between its ends is
    R_b * min(dth, 2 pi - dth). Valid iff len >= arc for every c in (0, R_b]; c = 0 is the
    geodesic through the centre (length 2 rho_b, angle pi). The profile need not be monotone.
    """
    Rb, rb = r[-1], rho[-1]
    worst = PI * Rb / (2 * rb)
    worst_c = 0.0
    u = np.linspace(0, 1, nu)
    for c in np.linspace(1e-3, 0.999, n_c) * Rb:
        below = np.flatnonzero(r <= c)
        j = below.max()                      # last grid point (going inward) with r <= c
        # interpolate the crossing between j and j + 1
        t = (c - r[j]) / (r[j + 1] - r[j])
        rs = rho[j] + t * (rho[j + 1] - rho[j])
        q = rs + (rb - rs) * u ** 2
        rq = np.interp(q, rho, r)
        root = np.sqrt(np.maximum(rq ** 2 - c * c, 1e-300))
        dq = 2 * (rb - rs) * u                # dq/du
        Ln = 2 * np.trapezoid(rq / root * dq, u)
        Th = 2 * np.trapezoid(c / (rq * root) * dq, u)
        th = Th % (2 * PI)
        arc = Rb * min(th, 2 * PI - th)
        if Ln > 0 and arc / Ln > worst:
            worst, worst_c = arc / Ln, c / Rb
    return {"S": float(worst), "worst_c_over_R": float(worst_c),
            "monotone_profile": bool(np.all(np.diff(r) > -1e-12))}


def curves_inward(z0, z1, centres, eps):
    """Does the boundary fibre over z1 curve towards the disk, i.e. is r = V^(-1/2) increasing?

    Then nearby boundary points have a chord shorter than their arc. The gain is cubic in the
    arc, so the ratio S sees it only as 1 + tiny; this test decides it exactly.
    """
    out = math.copysign(1.0, z1 - z0)
    dV = sum(-math.copysign(1.0, z1 - c) / (2 * (z1 - c) ** 2) for c in centres) * out
    return dV < -1e-9


def axis_family(eps=0.0, d=2.0, n=41):
    """Disks from the centre p1 = -d/2 to x on the axis, x from p1 to beyond p2 = +d/2."""
    centres = [-d / 2, d / 2]
    rows = []
    for x in np.r_[np.linspace(-d / 2 + 0.05, d / 2 - 0.05, n)]:
        rho, r, area = disk_of_revolution(-d / 2, x, centres, eps)
        L = 2 * PI * r[-1]
        R = 2 * PI * area / L ** 2
        cv = clairaut_valid(rho, r)
        inward = curves_inward(-d / 2, x, centres, eps)
        rows.append({"x": float(x), "L": float(L), "area": float(area), "R": float(R),
                     "S": cv["S"], "valid": cv["S"] <= 1 + 2e-3 and not inward,
                     "monotone": cv["monotone_profile"]})
    return rows


def outward_family(eps=0.0, d=2.0, n=24):
    """Disks from the outer centre p2 outward along the axis (x > p2)."""
    centres = [-d / 2, d / 2]
    rows = []
    for x in d / 2 + np.geomspace(0.05, 20, n):
        rho, r, area = disk_of_revolution(d / 2, x, centres, eps)
        L = 2 * PI * r[-1]
        cv = clairaut_valid(rho, r)
        rows.append({"x": float(x), "R": float(2 * PI * area / L ** 2), "S": cv["S"],
                     "valid": cv["S"] <= 1 + 2e-3
                     and not curves_inward(d / 2, x, centres, eps)})
    return rows


# ---------------------------------------------------------------- 3. calibration landscape
def landscape(eps=0.0, d=2.0, n=121, extent=3.0, kmax=6, nth=361):
    """Q(x) on the (rho, z) half plane for two centres at z = -+d/2."""
    xs = np.linspace(0, extent, n)
    zs = np.linspace(-extent, extent, 2 * n - 1)
    th = np.linspace(0, PI, nth)
    ks = np.arange(-kmax, kmax + 1)
    Q = np.zeros((len(zs), len(xs)))
    B = np.zeros_like(Q)
    for i, z in enumerate(zs):
        for j, rho in enumerate(xs):
            r1 = math.hypot(rho, z + d / 2)
            r2 = math.hypot(rho, z - d / 2)
            if r1 < 1e-9 or r2 < 1e-9:
                Q[i, j] = np.nan
                continue
            V = eps + 1 / (2 * r1) + 1 / (2 * r2)
            cz = -d / 2 + ks * d                       # relative periods along the axis
            # n = (sin t, 0, cos t), t in [0, pi]: both tilts count, and tilting n out of this
            # plane only shrinks its in-plane part, so the maximum over the sphere is here
            vals = np.abs(np.cos(th)[:, None] * (cz[None, :] - z)
                          - np.sin(th)[:, None] * rho)
            m = np.max(np.min(vals, 1))
            B[i, j] = m
            Q[i, j] = V * m
    return {"rho": xs.tolist(), "z": zs.tolist(), "Q": np.round(Q, 5).tolist(),
            "eps": eps, "d": d}


# ---------------------------------------------------------------- 4. Wirtinger
def kahler_angles(nc, n=200000, seed=0):
    rng = np.random.default_rng(seed)
    u = rng.normal(size=(n, 2 * nc))
    v = rng.normal(size=(n, 2 * nc))
    u /= np.linalg.norm(u, axis=1, keepdims=True)
    v -= np.sum(u * v, 1, keepdims=True) * u
    v /= np.linalg.norm(v, axis=1, keepdims=True)
    uc = u[:, :nc] + 1j * u[:, nc:]
    vc = v[:, :nc] + 1j * v[:, nc:]
    w = np.imag(np.sum(uc.conj() * vc, 1))           # omega(e1, e2), |w| <= 1
    hist, edges = np.histogram(w, bins=60, range=(-1, 1), density=True)
    return {"n": nc, "max_abs": float(np.abs(w).max()), "mean_abs": float(np.abs(w).mean()),
            "hist": hist.tolist(), "edges": edges.tolist()}


# ---------------------------------------------------------------- 5. holomorphic graphs
def disk_mesh(nr=40, nt=160):
    pts = [(0.0, 0.0)]
    for i in range(1, nr + 1):
        for j in range(nt):
            t = 2 * PI * j / nt
            pts.append((i / nr * math.cos(t), i / nr * math.sin(t)))
    pts = np.array(pts)
    F = []
    for j in range(nt):
        F.append((0, 1 + j, 1 + (j + 1) % nt))
    for i in range(1, nr):
        a, b = 1 + (i - 1) * nt, 1 + i * nt
        for j in range(nt):
            j2 = (j + 1) % nt
            F.append((a + j, b + j, b + j2))
            F.append((a + j, b + j2, a + j2))
    return pts, np.array(F), np.arange(1 + (nr - 1) * nt, 1 + nr * nt)


def holomorphic_graph(c, m, nr=40, nt=160):
    """The disk z -> (z, c z^m) in C^2, rescaled so its boundary has length 2 pi."""
    xy, F, bd = disk_mesh(nr, nt)
    z = xy[:, 0] + 1j * xy[:, 1]
    w = c * z ** m
    X = np.stack([z.real, z.imag, w.real, w.imag], 1)
    E = np.unique(np.sort(np.concatenate([F[:, [0, 1]], F[:, [1, 2]], F[:, [2, 0]]]), 1),
                  axis=0)
    el = np.linalg.norm(X[E[:, 0]] - X[E[:, 1]], axis=1)
    a, b, cc = (np.linalg.norm(X[F[:, i]] - X[F[:, (i + 1) % 3]], axis=1) for i in range(3))
    s = (a + b + cc) / 2
    area = np.sqrt(np.maximum(s * (s - a) * (s - b) * (s - cc), 0)).sum()
    nv = len(X)
    G = coo_matrix((np.r_[el, el], (np.r_[E[:, 0], E[:, 1]], np.r_[E[:, 1], E[:, 0]])),
                   shape=(nv, nv)).tocsr()
    bl = np.linalg.norm(X[bd] - X[np.roll(bd, -1)], axis=1)
    L = bl.sum()
    cum = np.r_[0, np.cumsum(bl)[:-1]]
    src = bd[::4]
    D = dijkstra(G, indices=src)[:, bd]
    arc = np.abs(cum[::4][:, None] - cum[None, :])
    arc = np.minimum(arc, L - arc)
    with np.errstate(divide="ignore", invalid="ignore"):
        S = np.nanmax(np.where(D > 1e-9, arc / D, 1))
    # curvature sign: K = -|f''|^2 m.. for a graph, always <= 0
    return {"c": c, "m": m, "L": float(L), "R": float(2 * PI * area / L ** 2), "S": float(S),
            "X": X, "F": F}


def main():
    OUT.mkdir(parents=True, exist_ok=True)
    res = {"eguchi_hanson": eh_monge_ampere()}
    print("EH Monge-Ampere:", res["eguchi_hanson"], flush=True)
    res["axis_disks"] = {str(e): axis_family(eps=e) for e in (0.0, 0.25, 1.0)}
    for e, rows in res["axis_disks"].items():
        val = [r for r in rows if r["valid"]]
        print(f"eps={e}: valid disks {len(val)}/{len(rows)}, min R among valid "
              f"{min(r['R'] for r in val) if val else None}", flush=True)
    res["outward_disks"] = outward_family()
    res["landscape"] = {str(e): landscape(eps=e) for e in (0.0, 0.25)}
    res["wirtinger"] = [kahler_angles(n) for n in (1, 2, 3, 5)]
    graphs = []
    for m in (2, 3):
        for c in (0.0, 0.25, 0.5, 1.0, 1.5, 2.0, 3.0):
            g = holomorphic_graph(c, m)
            graphs.append({k: v for k, v in g.items() if k not in ("X", "F")})
            print(f"graph m={m} c={c}: R={g['R']:.3f} S={g['S']:.3f}", flush=True)
    res["holomorphic_graphs"] = graphs
    (OUT / "gibbons_hawking.json").write_text(json.dumps(res, indent=1))


if __name__ == "__main__":
    main()
