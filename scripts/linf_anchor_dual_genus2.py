"""Multi-anchor L^inf_N dual attack: genus-0 vs genus-2 fillings of gamma_N, and the lift test.

Pipeline (one N at a time):
  1. gamma_N = Kuratowski image of the unit circle under x -> (d(x, p_1), ..., d(x, p_N)),
     N equally spaced anchors.  Measure how far gamma_N is from isometric in L^inf_N.
  2. Minimise mu_H^2 (units: hemisphere = 8) over triangulated DISKS spanning gamma_N.
  3. Same for GENUS-2 surfaces: the disk with 4 holes glued in pairs by triangulated tubes.
  4. Lift test.  Replace the Finsler metric of each optimal face by the Riemannian metric
     whose unit ball is the John ellipse of the face's unit ball (the smallest Riemannian
     metric dominating the Finsler one, so distances do not shrink).  Report its area in
     the same units, the g-length of the boundary, and the scale-normalised area
     A_g (2 pi / L_g)^2 / (2 pi).  A counterexample needs this below 1 AND an isometric
     boundary; we report both.
"""

from __future__ import annotations

import argparse
import json
import sys
import time
from pathlib import Path

import numpy as np
from scipy.optimize import minimize

sys.path.insert(0, str(Path(__file__).resolve().parent))
from fast_linf_area import surface_muh_fast  # noqa: E402
from linf_multi_point_search import (TWO_PI, boundary_samples, circ_dist,  # noqa: E402
                                     disk_faces, hemisphere_positions)

UNIT = 4.0 / np.pi  # mu_H^2 units: Riemannian area A <-> 4 A / pi (hemisphere 2 pi -> 8)


def vid(M, r, k):
    return 1 + (r - 1) * M + (k % M)


def genus2_mesh(M, R, L, rh):
    """Disk faces minus 4 quads at ring rh, plus 2 tubes of L layers; returns faces, n_new."""
    base = [tuple(f) for f in disk_faces(M, R).tolist()]
    ks = [0, M // 4, M // 2, 3 * M // 4]
    holes = []
    for k in ks:
        q = (vid(M, rh, k), vid(M, rh + 1, k), vid(M, rh + 1, k + 1), vid(M, rh, k + 1))
        holes.append(q)
        t1 = (q[0], q[1], q[2])
        t2 = (q[0], q[2], q[3])
        base = [f for f in base if f not in (t1, t2)]
    n0 = 1 + R * M
    nxt = n0
    tubes = []
    for a, b in ((0, 1), (2, 3)):
        rings = [list(holes[a])]
        for _ in range(L):
            rings.append(list(range(nxt, nxt + 4)))
            nxt += 4
        rings.append(list(holes[b]))
        tubes.append(rings)
        for s in range(len(rings) - 1):
            A, B = rings[s], rings[s + 1]
            for j in range(4):
                base.append((A[j], B[j], B[(j + 1) % 4]))
                base.append((A[j], B[(j + 1) % 4], A[(j + 1) % 4]))
    return np.array(base), nxt - n0, tubes


def euler_genus(faces, n_vert):
    E = {tuple(sorted(e)) for f in faces for e in ((f[0], f[1]), (f[1], f[2]), (f[0], f[2]))}
    chi = n_vert - len(E) + len(faces)
    return chi, (1 - chi) / 2  # one boundary component: chi = 1 - 2g


def optimise(pos0, faces, free, maxiter):
    n = pos0.shape[1]
    pos = pos0.copy()

    def f(x):
        pos[free] = x.reshape(-1, n)
        v, g = surface_muh_fast(pos, faces)
        return v, g[free].ravel()

    res = minimize(f, pos0[free].ravel(), jac=True, method="L-BFGS-B",
                   options={"maxiter": maxiter, "ftol": 1e-13, "gtol": 1e-9})
    pos[free] = res.x.reshape(-1, n)
    return float(surface_muh_fast(pos, faces, grad=False)[0]), int(res.nit), pos


def john_lift(pos, faces, iters=300):
    """Per face: mu (Busemann-Hausdorff, units 4/pi) and Riemannian John-lift area, same units.

    Face unit ball K = {(s,t): |s u_i + t v_i| <= 1}.  Its polar is conv{+-a_i}, a_i=(u_i,v_i).
    Khachiyan gives the centred Loewner ellipse {x: x^T Q x <= 1} of the a_i, Q = (2 W)^-1,
    W = sum w_i a_i a_i^T.  The John ellipse of K is its polar {y: y^T Q^-1 y <= 1}, the
    unit ball of G = Q^-1 = 2W.  Lift area of the parameter triangle = 2 / area(J) (units).
    Returns (mu_faces, lift_faces, G per face).
    """
    U = pos[faces[:, 1]] - pos[faces[:, 0]]
    V = pos[faces[:, 2]] - pos[faces[:, 0]]
    a = np.stack([U, V], axis=2)  # F x N x 2
    F, N, _ = a.shape
    w = np.full((F, N), 1.0 / N)
    for _ in range(iters):
        W = np.einsum("fn,fni,fnj->fij", w, a, a)
        tr = np.trace(W, axis1=1, axis2=2)[:, None, None]
        Wi = np.linalg.inv(W + (1e-14 * tr + 1e-300) * np.eye(2))
        m = np.einsum("fni,fij,fnj->fn", a, Wi, a)  # = 2 * a^T Q a ... /d with d = 2
        w = w * m / 2.0
        w /= w.sum(axis=1, keepdims=True)
    W = np.einsum("fn,fni,fnj->fij", w, a, a)
    G = 2.0 * W
    areaJ = np.pi / np.sqrt(np.linalg.det(G))
    mu = surface_face_mu(pos, faces)
    lift = np.where(mu > 0, 2.0 / np.where(np.isfinite(areaJ), areaJ, np.inf), 0.0)
    lift = np.nan_to_num(lift)
    return mu, lift, G


def surface_face_mu(pos, faces):
    out = np.empty(len(faces))
    for i0 in range(0, len(faces), 512):
        for j, f in enumerate(faces[i0:i0 + 512]):
            out[i0 + j] = surface_muh_fast(pos, f[None, :], grad=False)[0]
    return out


def boundary_length_g(pos, faces, G, M, R):
    """g-length of the boundary ring using the John metric of the adjacent face."""
    bnd = [vid(M, R, k) for k in range(M)]
    edge_face = {}
    for fi, f in enumerate(faces):
        for x, y in ((f[0], f[1]), (f[1], f[2]), (f[2], f[0])):
            edge_face[frozenset((x, y))] = fi
    L = 0.0
    for k in range(M):
        x, y = bnd[k], bnd[(k + 1) % M]
        fi = edge_face[frozenset((x, y))]
        f = faces[fi]
        U = pos[f[1]] - pos[f[0]]
        V = pos[f[2]] - pos[f[0]]
        e = pos[y] - pos[x]
        st, *_ = np.linalg.lstsq(np.stack([U, V], 1), e, rcond=None)
        L += float(np.sqrt(st @ G[fi] @ st))
    return L


def boundary_shortcut_ratio(pos, faces, G, M, R):
    """min over boundary pairs of d_graph^g / d_circle (graph distance >= intrinsic, so this
    is an UPPER bound for the true ratio rho).  Edge g-length = min over adjacent faces."""
    from scipy.sparse import coo_matrix
    from scipy.sparse.csgraph import dijkstra
    best = {}
    for fi, f in enumerate(faces):
        U = pos[f[1]] - pos[f[0]]
        V = pos[f[2]] - pos[f[0]]
        loc = {f[0]: np.zeros(2), f[1]: np.array([1.0, 0]), f[2]: np.array([0, 1.0])}
        for x, y in ((f[0], f[1]), (f[1], f[2]), (f[2], f[0])):
            st = loc[y] - loc[x]
            ln = float(np.sqrt(st @ G[fi] @ st))
            k = (min(x, y), max(x, y))
            best[k] = min(best.get(k, np.inf), ln)
    ij = np.array(list(best.keys()))
    w = np.array(list(best.values()))
    n = len(pos)
    A = coo_matrix((w, (ij[:, 0], ij[:, 1])), shape=(n, n)).tocsr()
    bnd = np.array([vid(M, R, k) for k in range(M)])
    D = dijkstra(A, directed=False, indices=bnd)[:, bnd]
    return D


def gamma_isometry_defect(anchors, nsamp=720):
    th = np.arange(nsamp) * TWO_PI / nsamp
    P = circ_dist(th[:, None], anchors[None, :])
    D = np.zeros((nsamp, nsamp))
    for i0 in range(0, nsamp, 90):  # blocked: never a dense nsamp x nsamp x N tensor
        D[i0:i0 + 90] = np.abs(P[i0:i0 + 90, None, :] - P[None, :, :]).max(axis=2)
    C = circ_dist(th[:, None], th[None, :])
    with np.errstate(invalid="ignore", divide="ignore"):
        ratio = np.where(C > 1e-12, D / C, 1.0)
    return float(ratio.min()), D, C


def run(N, s, R, L, rh, maxiter, outdir):
    anchors = np.arange(N) * TWO_PI / N
    ang = boundary_samples(anchors, s)
    M = len(ang)
    res = {"N": N, "M": M, "R": R}
    rmin, D, C = gamma_isometry_defect(anchors)
    res["gamma_min_linf_over_circle"] = rmin
    np.savez_compressed(outdir / f"gamma_N{N}.npz", D=D[::4, ::4], C=C[::4, ::4])

    faces0 = disk_faces(M, R)
    pos0 = hemisphere_positions(anchors, ang, R)
    free0 = np.arange(1 + (R - 1) * M)
    res["hemisphere_mu"] = float(surface_muh_fast(pos0, faces0, grad=False)[0])
    jit = np.random.default_rng(1000 + N).standard_normal((len(free0), N))
    pos0[free0] += 0.02 * jit  # break the symmetric critical point of the hemisphere image
    t = time.time()
    a0, it0, p0 = optimise(pos0, faces0, free0, maxiter)
    res["genus0"] = {"mu": a0, "nit": it0, "sec": round(time.time() - t, 1),
                     "faces": len(faces0), "chi_genus": euler_genus(faces0, len(p0))}

    faces2, nnew, tubes = genus2_mesh(M, R, L, rh)
    rng = np.random.default_rng(N)
    bump = rng.standard_normal(N)
    bump /= np.abs(bump).max()
    newpos = []
    for rings in tubes:
        A, B = pos0[rings[0]], pos0[rings[-1]]
        for s_ in range(1, L + 1):
            t_ = s_ / (L + 1)
            newpos.append((1 - t_) * A + t_ * B + 0.4 * np.sin(np.pi * t_) * bump)
    pos2 = np.vstack([pos0] + newpos)
    free2 = np.concatenate([free0, np.arange(1 + R * M, len(pos2))])
    res["genus2_start_mu"] = float(surface_muh_fast(pos2, faces2, grad=False)[0])
    t = time.time()
    a2, it2, p2 = optimise(pos2, faces2, free2, maxiter)
    tube_faces = len(faces2) - (len(faces0) - 8)
    mu2f = surface_face_mu(p2, faces2)
    res["genus2"] = {"mu": a2, "nit": it2, "sec": round(time.time() - t, 1),
                     "faces": len(faces2), "chi_genus": euler_genus(faces2, len(p2)),
                     "tube_mu": float(mu2f[-tube_faces:].sum())}

    for tag, p, fc in (("genus0", p0, faces0), ("genus2", p2, faces2)):
        mu, lift, G = john_lift(p, fc)
        Lg = boundary_length_g(p, fc, G, M, R)
        A = float(lift.sum())
        Dg = boundary_shortcut_ratio(p, fc, G, M, R)
        Cb = circ_dist(ang[:, None], ang[None, :])
        rho = float(np.min(np.where(Cb > 1e-12, Dg / np.where(Cb > 1e-12, Cb, 1), np.inf)))
        np.savez_compressed(outdir / f"lift_dist_{tag}_N{N}.npz", Dg=Dg, C=Cb, ang=ang)
        res[tag].update({
            "lift_mu_units": A, "lift_area_over_2pi": A / UNIT / TWO_PI,
            "boundary_g_length_over_2pi": Lg / TWO_PI,
            "lift_scaled_area_over_2pi": A / UNIT / TWO_PI * (TWO_PI / Lg) ** 2,
            "rho_upper": rho,
            "nonshrink_area_lower_over_2pi": A / UNIT / TWO_PI / rho**2,
            "face_ratio_lift_over_mu_median": float(np.median(lift / np.maximum(mu, 1e-300))),
            "face_ratio_lift_over_mu_max": float((lift / np.maximum(mu, 1e-300)).max())})
        np.savez_compressed(outdir / f"surf_{tag}_N{N}.npz", pos=p, faces=fc, mu=mu, lift=lift)
    return res


def main():
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--Ns", type=int, nargs="+", default=[8, 12, 16, 24, 32])
    ap.add_argument("--samples-total", type=int, default=128)
    ap.add_argument("--R", type=int, default=10)
    ap.add_argument("--L", type=int, default=4)
    ap.add_argument("--maxiter", type=int, default=4000)
    ap.add_argument("--out", default="results/linf_anchor_dual_genus2")
    a = ap.parse_args()
    out = Path(a.out)
    out.mkdir(parents=True, exist_ok=True)
    allres = []
    for N in a.Ns:
        s = max(1, a.samples_total // N)
        r = run(N, s, a.R, a.L, a.R // 2, a.maxiter, out)
        print(json.dumps(r), flush=True)
        allres.append(r)
        (out / "summary.json").write_text(json.dumps(allres, indent=1))


if __name__ == "__main__":
    main()
