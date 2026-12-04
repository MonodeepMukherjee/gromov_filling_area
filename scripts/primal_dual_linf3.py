"""Primal-dual search for the filling area of the 3-anchor curve gamma_3 in L^inf_3.

gamma_3(theta) = (d(theta, 0), d(theta, 2 pi / 3), d(theta, 4 pi / 3)) is a closed hexagon in
(R^3, sup norm) (``GromovFillingArea/ThreePointEmbedding.lean``). Area unit: Mathlib's
unnormalized mu_H^2 (round hemisphere = 8), computed by ``fast_linf_area.surface_muh_fast``.

PRIMAL (upper bound on the minimal filling area of gamma_3 in L^inf_3)
    Triangulated disks with boundary vertices exactly on gamma_3 (``disk_faces`` meshes).
    Simulated annealing (basin hopping): random Gaussian kicks of interior vertices, each
    followed by a short L-BFGS-B descent with the analytic gradient, Metropolis acceptance
    at a geometrically cooling temperature. The best state is polished by a long L-BFGS-B
    run and prolonged to the next (finer) mesh level.

DUAL (lower bound, a calibration)
    A divergence-free field F = curl A on the box [0, pi]^3, where A is continuous piecewise
    quadratic (P2 Lagrange) on the Kuhn triangulation of an N^3 grid, so F is piecewise
    LINEAR on tetrahedra. Comass for mu_H^2: on a plane with unit normal n,
    mu_H^2 = (Euclidean area) / a(n), where a(n) is the central section area of the unit
    cube [-1/2, 1/2]^3 by n-perp. So comass(F) = max_n (F . n) a(n), and comass <= 1 is a
    convex condition (F lies in the polar of the cube's intersection body); for a linear
    field on a tetrahedron it suffices at the 4 vertices. For any Lipschitz disk S with
    boundary gamma_3:
        mu_H^2(S) >= mu_H^2(clamp(S)) >= int_{clamp S} F . dS = oint_{gamma_3} A . dl,
    where clamp is the coordinatewise retraction onto [0, pi]^3 (1-Lipschitz in L^inf,
    fixes gamma_3, and area does not increase under it). The flux is maximized by an LP
    (HiGHS) with cutting planes for the comass constraint, and the result is then rescaled
    by its comass measured on a fine direction set with local refinement.
    The constant field (4/9)(1,1,1) recovers the 16 pi^2 / 27 bound proved in
    ``GromovFillingArea/CubeSectionProjection.lean``.

The script alternates the two solvers over increasing resolution and keeps the tightest
(primal min, dual max) pair, written to ``benchmarks/primal_dual_linf3.json``.

Usage:  .venv/bin/python3 scripts/primal_dual_linf3.py [--quick]
"""

from __future__ import annotations

import argparse
import itertools
import json
import sys
import time
from pathlib import Path

import numpy as np
import scipy.sparse as sp
from scipy.interpolate import LinearNDInterpolator
from scipy.optimize import linprog, minimize

sys.path.insert(0, str(Path(__file__).resolve().parent))
from fast_linf_area import surface_muh_fast  # noqa: E402
from linf_multi_point_search import (boundary_samples, circ_dist, disk_faces,  # noqa: E402
                                     hemisphere_positions, triangle_muh)

PI = np.pi
ANCHORS = np.array([0.0, 2 * PI / 3, 4 * PI / 3])
SIXTEEN_PI_SQ_27 = 16 * PI**2 / 27
PRIOR_CEILING = 5.992840802523578  # benchmarks/three_anchor_projection.json
ROOT = Path(__file__).resolve().parent.parent


def gamma3(theta: np.ndarray) -> np.ndarray:
    return circ_dist(np.asarray(theta)[:, None], ANCHORS[None, :])


HEXAGON = gamma3(np.arange(6) * PI / 3)  # vertices of gamma_3, in boundary order


# ---------------------------------------------------------------------------
# Primal: simulated annealing + L-BFGS-B on triangulated disks
# ---------------------------------------------------------------------------


class Disk:
    def __init__(self, s: int, R: int):
        self.s, self.R = s, R
        self.ang = boundary_samples(ANCHORS, s)
        self.M = len(self.ang)
        self.faces = disk_faces(self.M, R)
        self.nfree = 1 + (R - 1) * self.M
        self.bdry = gamma3(self.ang)
        rho = np.concatenate([[0.0]] + [np.full(self.M, r / R) for r in range(1, R + 1)])
        th = np.concatenate([[0.0]] + [self.ang] * R)
        self.param = np.stack([rho * np.cos(th), rho * np.sin(th)], axis=1)

    def full(self, x: np.ndarray) -> np.ndarray:
        return np.vstack([x.reshape(-1, 3), self.bdry])

    def area(self, x: np.ndarray) -> float:
        return float(surface_muh_fast(self.full(x), self.faces, grad=False)[0])

    def fg(self, x: np.ndarray):
        val, g = surface_muh_fast(self.full(x), self.faces)
        return val, g[: self.nfree].ravel()

    def descend(self, x: np.ndarray, maxiter: int):
        res = minimize(self.fg, x, jac=True, method="L-BFGS-B",
                       options={"maxiter": maxiter, "ftol": 1e-13, "gtol": 1e-9})
        return res.x, self.area(res.x)

    def prolong(self, coarse: "Disk", xc: np.ndarray) -> np.ndarray:
        """Interpolate a coarse surface onto this mesh in the parameter disk."""
        interp = LinearNDInterpolator(coarse.param, coarse.full(xc))
        out = interp(self.param[: self.nfree])
        bad = np.isnan(out).any(axis=1)
        if bad.any():  # outside the coarse hull (should not happen): nearest coarse vertex
            d = ((self.param[: self.nfree][bad, None] - coarse.param[None]) ** 2).sum(-1)
            out[bad] = coarse.full(xc)[d.argmin(axis=1)]
        return out.ravel()


def anneal(disk: Disk, x0: np.ndarray, rng, steps: int, local_iter: int,
           T0: float, T1: float, sigma0: float, log=print) -> tuple[np.ndarray, float, dict]:
    x, e = disk.descend(x0, 4 * local_iter)
    best_x, best_e = x.copy(), e
    sigma, acc = sigma0, 0
    for k in range(steps):
        T = T0 * (T1 / T0) ** (k / max(steps - 1, 1))
        y = x.reshape(-1, 3).copy()
        mode = rng.integers(3)
        if mode == 0:  # global kick
            y += sigma * rng.standard_normal(y.shape)
        elif mode == 1:  # local blob around a random interior vertex
            c = rng.integers(len(y))
            w = np.exp(-((disk.param[: disk.nfree] - disk.param[c]) ** 2).sum(1) / 0.05)
            y += (w[:, None] * 3 * sigma) * rng.standard_normal(3)[None, :]
        else:  # move toward / away from the centre (1/2)(pi, pi, pi)
            y += sigma * rng.standard_normal() * (y - PI / 2)
        y, ey = disk.descend(y.ravel(), local_iter)
        if ey < e or rng.random() < np.exp(-(ey - e) / T):
            x, e = y, ey
            acc += 1
            sigma *= 1.1
        else:
            sigma *= 0.93
        sigma = float(np.clip(sigma, 1e-4, 0.5))
        if e < best_e - 1e-12:
            best_x, best_e = x.copy(), e
    best_x, best_e = disk.descend(best_x, 20000)
    stats = {"steps": steps, "accepted": acc, "final_sigma": sigma}
    log(f"    SA s={disk.s} R={disk.R}: best {best_e:.6f} (accepted {acc}/{steps})")
    return best_x, best_e, stats


# ---------------------------------------------------------------------------
# Comass: max_n (F . n) a(n), a(n) = central section area of [-1/2, 1/2]^3
# ---------------------------------------------------------------------------


def plane_basis(n: np.ndarray):
    n = n / np.linalg.norm(n)
    t = np.array([1.0, 0.0, 0.0]) if abs(n[0]) < 0.9 else np.array([0.0, 1.0, 0.0])
    u = np.cross(n, t)
    u /= np.linalg.norm(u)
    return n, u, np.cross(n, u)


def section_area(n: np.ndarray) -> float:
    """a(n): Euclidean area / mu_H^2 on the plane n-perp (= unit cube central section)."""
    n, u, v = plane_basis(n)
    mu_tri = triangle_muh(u, v, grad=False)[0]  # Euclidean area of this triangle is 1/2
    return 0.5 / mu_tri


def section_area_vec(Nrm: np.ndarray) -> np.ndarray:
    """Vectorized a(n) for rows of Nrm: area of n-perp cut of [-1/2, 1/2]^3.

    In an orthonormal basis (u, v) of n-perp the cut of [-1, 1]^3 is the polygon
    {z : |w_i . z| <= 1}, w_i = (u_i, v_i); its vertices are among the pairwise
    intersections of the lines w_i . z = +-1. a(n) is a quarter of its area.
    """
    Nrm = Nrm / np.linalg.norm(Nrm, axis=1, keepdims=True)
    t = np.where(np.abs(Nrm[:, :1]) < 0.9, [[1.0, 0, 0]], [[0, 1.0, 0]])
    U = np.cross(Nrm, t)
    U /= np.linalg.norm(U, axis=1, keepdims=True)
    V = np.cross(Nrm, U)
    W = np.stack([U, V], axis=2)  # (m, 3, 2): rows w_i
    pts = []
    for i, j in ((0, 1), (0, 2), (1, 2)):
        a, b = W[:, i], W[:, j]
        det = a[:, 0] * b[:, 1] - a[:, 1] * b[:, 0]
        ok = np.abs(det) > 1e-12
        ds = np.where(ok, det, 1.0)
        for si in (1, -1):
            for sj in (1, -1):
                x = (si * b[:, 1] - sj * a[:, 1]) / ds
                y = (sj * a[:, 0] - si * b[:, 0]) / ds
                z = np.stack([x, y], 1)
                feas = ok & (np.abs(np.einsum("mij,mj->mi", W, z)) <= 1 + 1e-9).all(1)
                pts.append(np.where(feas[:, None], z, np.nan))
    P = np.stack(pts, 1)  # (m, 12, 2)
    ang = np.where(np.isnan(P[..., 0]), 99.0, np.arctan2(P[..., 1], P[..., 0]))
    order = np.argsort(ang, axis=1)
    P = np.take_along_axis(P, order[..., None], 1)
    valid = ~np.isnan(P[..., 0])
    # compact valid points to the front (they already are, nan angles sorted last)
    cnt = valid.sum(1)
    idx = np.arange(12)[None, :]
    nxt = np.where(idx + 1 < cnt[:, None], idx + 1, 0)
    Q = np.take_along_axis(P, nxt[..., None], 1)
    cr = np.where(valid, P[..., 0] * Q[..., 1] - P[..., 1] * Q[..., 0], 0.0)
    return 0.125 * np.abs(cr.sum(1))


def ib_point(n: np.ndarray) -> np.ndarray:
    """Point a(n) n on the boundary of the cube's intersection body IC."""
    n = n / np.linalg.norm(n)
    return section_area(n) * n


def fibonacci_sphere(k: int) -> np.ndarray:
    i = np.arange(k) + 0.5
    phi = np.arccos(1 - 2 * i / k)
    th = PI * (1 + 5**0.5) * i
    return np.stack([np.cos(th) * np.sin(phi), np.sin(th) * np.sin(phi), np.cos(phi)], 1)


def symmetric_directions() -> np.ndarray:
    """Coordinate, face-diagonal and body-diagonal directions (26 of them)."""
    d = [np.array(v, float) for v in itertools.product((-1, 0, 1), repeat=3) if any(v)]
    return np.array([v / np.linalg.norm(v) for v in d])


class Comass:
    def __init__(self, k_fine: int):
        dirs = fibonacci_sphere(k_fine)
        dirs = dirs[dirs[:, 2] >= 0]  # a(n) is even: half the sphere, use |F . p|
        self.P = np.array([ib_point(n) for n in dirs])

    def coarse(self, Fv: np.ndarray, chunk: int = 4096):
        val = np.empty(len(Fv))
        arg = np.empty(len(Fv), int)
        for i in range(0, len(Fv), chunk):
            S = np.abs(Fv[i: i + chunk] @ self.P.T)
            arg[i: i + chunk] = S.argmax(1)
            val[i: i + chunk] = S.max(1)
        return val, arg

    def refine(self, F: np.ndarray, p0: np.ndarray):
        """Local maximization of |F . a(n) n| over n near p0. Returns (value, point)."""
        n0 = p0 / np.linalg.norm(p0)
        n0 = n0 if F @ n0 >= 0 else -n0
        _, u, v = plane_basis(n0)

        def neg(z):
            return -(F @ ib_point(n0 + z[0] * u + z[1] * v))

        best = minimize(neg, np.zeros(2), method="Nelder-Mead",
                        options={"xatol": 1e-9, "fatol": 1e-13, "initial_simplex":
                                 np.array([[0, 0], [0.03, 0], [0, 0.03]])})
        p = ib_point(n0 + best.x[0] * u + best.x[1] * v)
        return float(F @ p), p

    def certify(self, Fs: np.ndarray, window: float = 0.02, starts: int = 3) -> float:
        """max over the rows of comass(F) = max_n |F . n| a(n), vectorized.

        Coarse maximum over the fine direction set, then for every row within ``window``
        of the overall maximum, patch searches (9 x 9 tangent grids at spacings 0.01,
        0.002, 0.0004, 0.00008 rad, recentred each level) from its ``starts`` best coarse
        directions. Duplicate rows (to 1e-7) are merged; 1e-6 is added for that rounding.
        """
        Fs = np.unique(np.round(Fs, 7), axis=0)
        val, _ = self.coarse(Fs)
        best = float(val.max())
        rows = np.flatnonzero(val > best - window)
        if not len(rows):
            return best + 1e-6
        Fr = Fs[rows]
        S = np.abs(Fr @ self.P.T)
        top = np.argsort(-S, axis=1)[:, :starts]
        Fq = np.repeat(Fr, starts, axis=0)
        nq = self.P[top.ravel()]
        nq = nq / np.linalg.norm(nq, axis=1, keepdims=True)
        g = np.arange(-4, 5)
        offs = np.array([(i, j) for i in g for j in g], float)
        for step in (0.01, 0.002, 0.0004, 0.00008):
            t = np.where(np.abs(nq[:, :1]) < 0.9, [[1.0, 0, 0]], [[0, 1.0, 0]])
            e1 = np.cross(nq, t)
            e1 /= np.linalg.norm(e1, axis=1, keepdims=True)
            e2 = np.cross(nq, e1)
            D = (nq[:, None] + step * (offs[None, :, :1] * e1[:, None]
                                      + offs[None, :, 1:] * e2[:, None]))
            D = D / np.linalg.norm(D, axis=2, keepdims=True)
            flat = D.reshape(-1, 3)
            a = np.concatenate([section_area_vec(flat[k: k + 200000])
                                for k in range(0, len(flat), 200000)])
            vals = np.abs(np.einsum("qkc,qc->qk", D, Fq)) * a.reshape(D.shape[:2])
            k = vals.argmax(1)
            nq = D[np.arange(len(D)), k]
            best = max(best, float(vals.max()))
        return best + 1e-6


# ---------------------------------------------------------------------------
# Dual: F = curl A, A in P2 on the Kuhn triangulation of an N^3 grid on [0, pi]^3
# ---------------------------------------------------------------------------

PERMS = list(itertools.permutations(range(3)))
EDGES = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]


def kuhn_vertices(perm) -> np.ndarray:
    v = np.zeros((4, 3), int)
    for k in range(3):
        v[k + 1] = v[k]
        v[k + 1, perm[k]] = 1
    return v


def p2_nodes(perm) -> np.ndarray:
    """The 10 P2 nodes of a Kuhn tet, in half-cell units (vertices then edge midpoints)."""
    v = kuhn_vertices(perm)
    return np.array([2 * v[a] for a in range(4)] + [v[a] + v[b] for a, b in EDGES])


def p2_basis(lam: np.ndarray) -> np.ndarray:
    """P2 Lagrange basis values for barycentric rows lam (m x 4) -> (m x 10)."""
    vert = lam * (2 * lam - 1)
    edge = np.stack([4 * lam[:, a] * lam[:, b] for a, b in EDGES], axis=1)
    return np.concatenate([vert, edge], axis=1)


def p2_grad_at_vertices(perm, h: float) -> np.ndarray:
    """G[c, j] = gradient of basis j at tet vertex c (physical units), shape (4, 10, 3)."""
    v = kuhn_vertices(perm).astype(float) * h
    T = (v[1:] - v[0]).T  # x = v0 + T lam[1:]
    Tinv = np.linalg.inv(T)
    gl = np.vstack([-Tinv.sum(axis=0), Tinv])  # grad lambda_a, rows a = 0..3
    G = np.zeros((4, 10, 3))
    for c in range(4):
        for a in range(4):
            G[c, a] = (4 * (a == c) - 1) * gl[a]
        for j, (a, b) in enumerate(EDGES):
            G[c, 4 + j] = 4 * ((b == c) * gl[a] + (a == c) * gl[b])
    return G


def barycentric(u: np.ndarray, perm) -> np.ndarray:
    """Barycentrics of local cell coords u (m x 3) in the Kuhn tet ``perm``."""
    s = u[:, list(perm)]
    return np.stack([1 - s[:, 0], s[:, 0] - s[:, 1], s[:, 1] - s[:, 2], s[:, 2]], axis=1)


class Grid:
    def __init__(self, N: int, lo: float = 0.0, hi: float = PI):
        self.N, self.lo, self.h = N, lo, (hi - lo) / N
        self.n_nodes = (2 * N + 1) ** 3
        self.nA = 3 * self.n_nodes
        cells = np.array(list(itertools.product(range(N), repeat=3)))
        self.cells = cells
        rows_i, rows_j, vals = [], [], []
        self.tet_vertex_pos = []
        nF = 0
        for perm in PERMS:
            nodes = p2_nodes(perm)
            G = p2_grad_at_vertices(perm, self.h)
            vtx = kuhn_vertices(perm)
            gidx = self.node_index(2 * cells[:, None, :] + nodes[None, :, :])  # (C, 10)
            for c in range(4):
                # F_c = sum_j G[c, j] x A_j ; component-wise cross product
                base = nF + 3 * np.arange(len(cells))
                for comp in range(3):
                    c1, c2 = (comp + 1) % 3, (comp + 2) % 3
                    # (g x A)_comp = g_c1 A_c2 - g_c2 A_c1
                    for j in range(10):
                        for coef, ac in ((G[c, j, c1], c2), (-G[c, j, c2], c1)):
                            if coef != 0.0:
                                rows_i.append(base + comp)
                                rows_j.append(3 * gidx[:, j] + ac)
                                vals.append(np.full(len(cells), coef))
                self.tet_vertex_pos.append(self.lo + self.h * (cells + vtx[c]))
                nF += 3 * len(cells)
        self.nF = nF
        self.curl = sp.csr_matrix((np.concatenate(vals),
                                   (np.concatenate(rows_i), np.concatenate(rows_j))),
                                  shape=(nF, self.nA))
        self.tet_vertex_pos = np.concatenate(self.tet_vertex_pos)

    def node_index(self, idx: np.ndarray) -> np.ndarray:
        m = 2 * self.N + 1
        return (idx[..., 0] * m + idx[..., 1]) * m + idx[..., 2]

    def eval_rows(self, X: np.ndarray, ref: np.ndarray | None = None):
        """Sparse (m x nA) matrices mapping A dofs to A_x, A_y, A_z at points X.

        The tet is chosen from ``ref`` (default X); P2 is continuous, so any tet whose
        closure contains the point gives the same value.
        """
        ref = X if ref is None else ref
        y = (ref - self.lo) / self.h
        cell = np.clip(np.floor(y).astype(int), 0, self.N - 1)
        uref = y - cell
        u = (X - self.lo) / self.h - cell
        order = np.argsort(-uref, axis=1, kind="stable")
        m = len(X)
        rows, cols, vals = [], [], []
        for pi_, perm in enumerate(PERMS):
            sel = np.flatnonzero((order == np.array(perm)).all(axis=1))
            if not len(sel):
                continue
            B = p2_basis(barycentric(u[sel], perm))
            nodes = self.node_index(2 * cell[sel, None, :] + p2_nodes(perm)[None])
            rows.append(np.repeat(sel, 10))
            cols.append(nodes.ravel())
            vals.append(B.ravel())
        r, c, v = map(np.concatenate, (rows, cols, vals))
        return [sp.csr_matrix((v, (r, 3 * c + k)), shape=(m, self.nA)) for k in range(3)]

    def breakpoints(self, P: np.ndarray, Q: np.ndarray) -> np.ndarray:
        """Parameters t in [0, 1] where P + t (Q - P) crosses a Kuhn tet face."""
        ts = [0.0, 1.0]
        d = Q - P
        lin = [(P[i] - self.lo, d[i]) for i in range(3)]
        lin += [(P[i] - P[j], d[i] - d[j]) for i in range(3) for j in range(i + 1, 3)]
        for a, b in lin:
            if abs(b) < 1e-15:
                continue
            k0, k1 = sorted(((a) / self.h, (a + b) / self.h))
            ks = np.arange(np.ceil(k0 - 1e-12), np.floor(k1 + 1e-12) + 1)
            ts.extend(((ks * self.h - a) / b).tolist())
        ts = np.unique(np.clip(ts, 0, 1))
        return ts[np.concatenate([[True], np.diff(ts) > 1e-13])]

    def loop_functional(self, poly: np.ndarray) -> np.ndarray:
        """Vector w with w . A = oint A . dl over the closed polygon (exact: Simpson)."""
        w = np.zeros(self.nA)
        for k in range(len(poly)):
            P, Q = poly[k], poly[(k + 1) % len(poly)]
            ts = self.breakpoints(P, Q)
            t0, t1 = ts[:-1], ts[1:]
            tm = 0.5 * (t0 + t1)
            pts = lambda t: P + t[:, None] * (Q - P)  # noqa: E731
            wt = (t1 - t0) / 6.0
            for tt, ww in ((t0, wt), (tm, 4 * wt), (t1, wt)):
                Ex = self.eval_rows(pts(tt), ref=pts(tm))
                for comp in range(3):
                    w += (Ex[comp].T @ (ww * (Q - P)[comp]))
        return w

    def linear_potential(self, F0: np.ndarray) -> np.ndarray:
        """Nodal values of A = (1/2) F0 x x, whose curl is the constant F0."""
        m = 2 * self.N + 1
        idx = np.array(list(itertools.product(range(m), repeat=3)))
        X = self.lo + 0.5 * self.h * idx
        A = 0.5 * np.cross(F0[None, :], X)
        out = np.zeros(self.nA)
        nid = self.node_index(idx)
        for k in range(3):
            out[3 * nid + k] = A[:, k]
        return out


def support_K(y: np.ndarray) -> float:
    """h_K(y) = |y| / a(y / |y|): support function of the comass-1 body K = (IC)deg."""
    r = np.linalg.norm(y)
    return r / section_area(y / r) if r > 0 else 0.0


def k_point(y: np.ndarray, eps: float = 1e-7) -> np.ndarray:
    """A point of the boundary of K exposed by y: the gradient of h_K (central differences)."""
    y = y / np.linalg.norm(y)
    g = np.array([(support_K(y + eps * e) - support_K(y - eps * e)) / (2 * eps)
                  for e in np.eye(3)])
    return g


def seed_columns() -> np.ndarray:
    """Points of K exposed by the 26 symmetric directions (+-e_i, (4/9)(+-1,+-1,+-1), ...)."""
    pts = [k_point(n) for n in symmetric_directions()]
    pts += [np.eye(3)[i] * s for i in range(3) for s in (1, -1)]
    pts += [np.array(v) * 4 / 9 for v in itertools.product((-1, 1), repeat=3)]
    P = np.unique(np.round(np.array(pts), 7), axis=0)
    return P


def solve_dual(grid: Grid, w: np.ndarray, comass: Comass, log=print, max_rounds: int = 40,
               tol: float = 1e-6, time_limit: float = 1800.0) -> dict:
    """max w.A s.t. curl A at every tet vertex lies in conv(columns) subset K.

    Every column is a point of K (comass <= 1), so any feasible A is a calibration up to the
    accuracy of the columns, which the final comass measurement removes. Columns are
    generated per vertex by exact pricing: with duals y_v on curl_v A = sum lam V and mu_v
    on sum lam <= 1, the column -grad h_K(y_v) prices out iff -h_K(y_v) < mu_v.
    """
    nV = grid.nF // 3
    nA = grid.nA
    seeds = seed_columns()
    col_v = np.repeat(np.arange(nV), len(seeds))
    col_p = np.tile(seeds, (nV, 1))
    t_start = time.time()
    history = []
    A = None
    curl = grid.curl.tocsr()
    for rnd in range(max_rounds):
        m = len(col_v)
        # equality rows: curl A - sum_k lam_k V_k = 0 (3 per vertex)
        r = 3 * np.repeat(col_v, 3) + np.tile(np.arange(3), m)
        c = nA + np.repeat(np.arange(m), 3)
        L = sp.csr_matrix((-col_p.ravel(), (r, c)), shape=(3 * nV, nA + m))
        A_eq = (sp.hstack([curl, sp.csr_matrix((3 * nV, m))]) + L).tocsr()
        A_ub = sp.csr_matrix((np.ones(m), (col_v, nA + np.arange(m))), shape=(nV, nA + m))
        cost = -np.concatenate([w, np.zeros(m)])
        bounds = [(None, None)] * nA + [(0, None)] * m
        t0 = time.time()
        res = linprog(cost, A_ub=A_ub, b_ub=np.ones(nV), A_eq=A_eq, b_eq=np.zeros(3 * nV),
                      bounds=bounds, method="highs-ipm",
                      options={"time_limit": max(60.0, time_limit - (t0 - t_start))})
        if res.status == 4:  # IPM numerical trouble near convergence: retry with simplex
            log("    IPM numerical difficulty; retrying with dual simplex")
            res = linprog(cost, A_ub=A_ub, b_ub=np.ones(nV), A_eq=A_eq,
                          b_eq=np.zeros(3 * nV), bounds=bounds, method="highs-ds",
                          options={"time_limit": max(60.0, time_limit - (t0 - t_start))})
        if res.status != 0 or res.x is None:
            log(f"    LP stopped: status {res.status} {res.message}")
            break
        A = res.x[:nA]
        lp_val = float(w @ A)
        y = res.eqlin.marginals.reshape(nV, 3)
        mu = res.ineqlin.marginals
        hy = np.array([support_K(v) if np.linalg.norm(v) > 1e-12 else 0.0 for v in y])
        viol = np.flatnonzero(-hy < mu - tol * (1 + np.abs(mu)))
        # Lagrangian upper bound on the LP over the full K: sum_v max(0, h_K(y_v) + mu_v) ...
        gap_est = float(np.maximum(0.0, hy - (-mu)).sum())
        history.append({"round": rnd, "columns": int(m), "lp_flux": lp_val,
                        "pricing_violations": int(len(viol)), "reduced_cost_sum": gap_est,
                        "lp_seconds": round(time.time() - t0, 1)})
        log(f"    LP N={grid.N} round {rnd}: cols={m} flux={lp_val:.6f} "
            f"violations={len(viol)} rc_sum={gap_est:.2e} ({time.time() - t0:.0f}s)")
        if not len(viol) or time.time() - t_start > time_limit:
            break
        # exact pricing column plus 4 nearby exposed points (faster convergence)
        new_v, new_p = [], []
        for v in viol:
            yv = y[v] / np.linalg.norm(y[v])
            _, e1, e2 = plane_basis(yv)
            for d in (np.zeros(3), 0.04 * e1, -0.04 * e1, 0.04 * e2, -0.04 * e2):
                q = k_point(yv + d)
                new_v += [v, v]
                new_p += [q, -q]
        col_v = np.concatenate([col_v, np.array(new_v)])
        col_p = np.vstack([col_p, np.array(new_p)])
    if A is None:
        raise RuntimeError("dual LP produced no solution")
    # certification: comass of every tet-vertex value of curl A, on the fine direction set
    # with Nelder-Mead refinement from the 3 best coarse directions of every vertex within
    # 0.02 of the maximum; plus the comass of every generated column (by convexity the
    # vertex values are sub-convex combinations of the columns, up to LP tolerance).
    Fv = (grid.curl @ A).reshape(-1, 3)
    vmax = comass.certify(Fv, window=0.02)
    cmax_cols = comass.certify(col_p[-min(len(col_p), 20000):], window=0.02)
    flux = float(w @ A)
    scale = max(vmax, 1.0)
    return {"N": grid.N, "h": grid.h, "lp_flux": flux, "comass_max": vmax,
            "column_comass_max": cmax_cols, "n_columns": int(len(col_v)),
            "certified_flux": flux / scale, "A": A / scale, "history": history,
            "n_vertex_values": int(nV), "n_A_dofs": int(nA)}


def flux_through_surface(grid: Grid, A: np.ndarray, pos: np.ndarray, faces: np.ndarray,
                         rng, per_face: int = 24) -> float:
    """Monte Carlo-free check: flux of curl A through a triangulated surface (midpoint rule
    on a barycentric subdivision); should match the loop integral."""
    Fv = (grid.curl @ A).reshape(-1, 3)
    # piecewise-linear F: evaluate by locating tet of each sample point
    k = per_face
    ij = [(i, j) for i in range(k) for j in range(k - i)]
    bc = np.array([((i + 1 / 3) / k, (j + 1 / 3) / k) for i, j in ij])
    bc2 = np.array([((i + 2 / 3) / k, (j + 2 / 3) / k) for i, j in ij if i + j < k - 1])
    bcs = np.vstack([bc, bc2])
    a, b, c = pos[faces[:, 0]], pos[faces[:, 1]], pos[faces[:, 2]]
    nrm = 0.5 * np.cross(b - a, c - a)  # vector area
    X = (a[:, None] + bcs[None, :, :1] * (b - a)[:, None] + bcs[None, :, 1:] * (c - a)[:, None])
    X = X.reshape(-1, 3)
    F = field_at(grid, Fv, X)
    F = F.reshape(len(faces), len(bcs), 3).mean(axis=1)
    return float((F * nrm).sum())


def field_at(grid: Grid, Fv: np.ndarray, X: np.ndarray) -> np.ndarray:
    y = np.clip((X - grid.lo) / grid.h, 0, grid.N - 1e-12)
    cell = np.clip(np.floor(y).astype(int), 0, grid.N - 1)
    u = y - cell
    order = np.argsort(-u, axis=1, kind="stable")
    C = len(grid.cells)
    cell_id = (cell[:, 0] * grid.N + cell[:, 1]) * grid.N + cell[:, 2]
    out = np.zeros_like(X)
    for pi_, perm in enumerate(PERMS):
        sel = np.flatnonzero((order == np.array(perm)).all(axis=1))
        lam = barycentric(u[sel], perm)
        for vtx in range(4):
            block = 4 * pi_ + vtx
            out[sel] += lam[:, vtx:vtx + 1] * Fv[block * C + cell_id[sel]]
    return out


# ---------------------------------------------------------------------------
# Driver
# ---------------------------------------------------------------------------


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--quick", action="store_true")
    ap.add_argument("--seed", type=int, default=0)
    ap.add_argument("--out", default=str(ROOT / "benchmarks" / "primal_dual_linf3.json"))
    args = ap.parse_args()
    rng = np.random.default_rng(args.seed)
    t_all = time.time()

    def log(msg):
        print(f"[{time.time() - t_all:7.0f}s] {msg}", flush=True)

    if args.quick:
        primal_levels = [(2, 4, 10), (4, 8, 4)]
        dual_grids = [3, 4]
        k_fine = 6000
    else:
        primal_levels = [(2, 4, 120), (4, 8, 60), (8, 12, 25), (16, 24, 4)]
        dual_grids = [3, 4, 5]
        k_fine = 20000
    comass = Comass(k_fine)
    # sanity: the constant calibration (4/9)(1,1,1) has comass 1 (CubeSectionProjection)
    c_diag = max(comass.coarse(np.array([[4 / 9, 4 / 9, 4 / 9]]))[0][0],
                 comass.refine(np.array([4 / 9] * 3), np.ones(3) / 3**0.5)[0])
    c_axis = comass.coarse(np.array([[1.0, 0, 0]]))[0][0]
    log(f"comass((4/9)(1,1,1)) = {c_diag:.6f}, comass(e1) = {c_axis:.6f}")

    rounds = []
    best_primal = {"area": np.inf}
    best_dual = {"certified_flux": -np.inf}
    prev_disk, prev_x = None, None
    n_rounds = max(len(primal_levels), len(dual_grids))
    for rd in range(n_rounds):
        log(f"=== round {rd} ===")
        entry = {"round": rd}
        if rd < len(primal_levels):
            s, R, steps = primal_levels[rd]
            disk = Disk(s, R)
            if prev_disk is None:
                starts = {"hemisphere": hemisphere_positions(ANCHORS, disk.ang, R)
                          [: disk.nfree].ravel()}
                cone = np.vstack([np.full(3, PI / 2)] + [
                    PI / 2 + (r / R) * (disk.bdry - PI / 2) for r in range(1, R)])
                starts["cone"] = cone.ravel()
            else:
                starts = {"prolonged": disk.prolong(prev_disk, prev_x)}
            res_list = []
            for name, x0 in starts.items():
                t0 = time.time()
                x, e, st = anneal(disk, x0, rng, steps=steps, local_iter=60 if s <= 4 else 40,
                                  T0=0.02 / (1 + rd), T1=1e-5, sigma0=0.05 / (1 + rd), log=log)
                res_list.append((e, x, name, st, time.time() - t0))
            e, x, name, st, secs = min(res_list, key=lambda t: t[0])
            prev_disk, prev_x = disk, x
            entry["primal"] = {"s": s, "R": R, "M": disk.M, "faces": len(disk.faces),
                               "start": name, "area": e, "sa": st, "seconds": round(secs, 1),
                               "all_starts": {r[2]: r[0] for r in res_list}}
            if e < best_primal["area"]:
                best_primal = {"area": e, "s": s, "R": R, "M": disk.M,
                               "faces": disk.faces.tolist(),
                               "positions": disk.full(x).tolist()}
        if rd < len(dual_grids):
            N = dual_grids[rd]
            t0 = time.time()
            grid = Grid(N)
            w = grid.loop_functional(HEXAGON)
            A_const = grid.linear_potential(np.array([4 / 9] * 3))
            const_flux = float(w @ A_const)
            log(f"  dual grid N={N}: constant (4/9)(1,1,1) flux {const_flux:.9f} "
                f"(16pi^2/27 = {SIXTEEN_PI_SQ_27:.9f})")
            sign = 1.0 if const_flux > 0 else -1.0
            d = solve_dual(grid, sign * w, comass, log=log,
                           max_rounds=4 if args.quick else 40,
                           time_limit=300 if args.quick else [2400, 3600, 5400][rd])
            d["seconds"] = round(time.time() - t0, 1)
            check = None
            if prev_disk is not None:
                check = sign * flux_through_surface(grid, d["A"], prev_disk.full(prev_x),
                                                    prev_disk.faces, rng)
            entry["dual"] = {k: v for k, v in d.items() if k != "A"}
            entry["dual"]["surface_flux_check"] = check
            entry["dual"]["constant_field_flux"] = abs(const_flux)
            log(f"  dual N={N}: certified {d['certified_flux']:.6f} "
                f"(lp {d['lp_flux']:.6f}, comass {d['comass_max']:.6f}); "
                f"surface flux check {check}")
            if d["certified_flux"] > best_dual["certified_flux"]:
                best_dual = {"certified_flux": d["certified_flux"], "N": N, "h": grid.h,
                             "lp_flux": d["lp_flux"], "comass_max": d["comass_max"],
                             "column_comass_max": d["column_comass_max"],
                             "orientation_sign": sign,
                             "A_nodal": np.round(d["A"], 12).tolist()}
        entry["gap"] = best_primal["area"] - best_dual["certified_flux"]
        log(f"  bracket: [{best_dual['certified_flux']:.6f}, {best_primal['area']:.6f}] "
            f"gap {entry['gap']:.6f}")
        rounds.append(entry)
        write_out(args, rounds, best_primal, best_dual, primal_levels, dual_grids, k_fine,
                  c_diag, c_axis, t_all)


def write_out(args, rounds, best_primal, best_dual, primal_levels, dual_grids, k_fine,
              c_diag, c_axis, t_all):
    out = {
        "description": "Primal-dual bracket for the minimal mu_H^2 filling of gamma_3 "
                       "(3 equidistant anchors) in L^inf_3.",
        "units": "Mathlib unnormalized mu_H^2; round hemisphere = 8",
        "curve": {"anchors": ANCHORS.tolist(), "hexagon_vertices": HEXAGON.tolist()},
        "reference": {"sixteen_pi_sq_over_27": SIXTEEN_PI_SQ_27,
                      "prior_n3_linf_ceiling": PRIOR_CEILING, "two_pi": 2 * PI,
                      "hemisphere": 8.0},
        "comass_sanity": {"diag_4_9": c_diag, "axis_e1": c_axis},
        "bracket": {"lower": best_dual["certified_flux"], "upper": best_primal["area"],
                    "gap": best_primal["area"] - best_dual["certified_flux"]},
        "rounds": rounds,
        "primal_best": best_primal,
        "dual_best": {**best_dual, "A_layout": "A_nodal[3 * node + comp], node = "
                      "(i * (2N+1) + j) * (2N+1) + k at (h/2)(i, j, k); P2 on Kuhn tets "
                      "(cell vertex order by descending local coords)"},
        "config": {"primal_levels": primal_levels, "dual_grids": dual_grids,
                   "k_fine": k_fine, "seed": args.seed, "quick": args.quick},
        "seconds": round(time.time() - t_all, 1),
    }
    Path(args.out).write_text(json.dumps(out))
    print(f"wrote {args.out}", flush=True)


if __name__ == "__main__":
    main()
