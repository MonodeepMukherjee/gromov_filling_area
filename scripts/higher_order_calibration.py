"""Non-constant (non-pair) calibrations for 3-anchor Kuratowski curves in L^inf_3.

Setting. Anchors ``a_1, a_2, a_3`` on the unit-length-2pi circle give the curve
``gamma(t) = (d(t, a_1), d(t, a_2), d(t, a_3))`` in ``[0, pi]^3`` with the sup norm.
Any filling ``M`` maps 1-Lipschitz into ``(R^3, sup)`` (and, after clamping each coordinate to
``[0, pi]``, into the cube ``Q = [0, pi]^3`` without moving ``gamma``), so for rectifiable
fillings

    mu_H^2(M) >= FillMass_phi(gamma)

where ``phi`` is the Hausdorff (Busemann) area density of ``(R^3, sup)``: for a plane with unit
normal ``nu``, ``phi(nu) = 4 / lambda(C cap nu^perp)`` per Euclidean area, ``C = [-1, 1]^3``
(Mathlib's unnormalized ``mu_H^2``: a coordinate plane has density 1).

Duality. A closed 2-form ``omega = d alpha`` with ``omega(xi) <= phi(xi)`` for every unit simple
2-vector at every point of ``Q`` gives ``int_gamma alpha = T(d alpha) <= Mass_phi(T)`` for every
filling current ``T``. With ``W = curl alpha`` the condition reads

    (W(x) . nu) * lambda(C cap nu^perp) <= 4     for all x in Q and unit nu.

Constant ``W`` are exactly the pair (constant-coefficient) calibrations, whose optimum is the
``16 pi^2 / 27`` of ``ThreeAnchorAreaBound``; polynomial ``alpha`` of degree ``D`` give a
semi-infinite LP, solved by cutting planes over ``(x, nu)``. The reported bound is
``objective / (max violation ratio on a dense check grid)``: numerical evidence, not a proof
(the check grid is finite).
"""

from __future__ import annotations

import itertools
import math

import numpy as np
from numpy.polynomial import legendre as L
from scipy.optimize import linprog, minimize

TWO_PI = 2 * np.pi

# --------------------------------------------------------------------------------------
# sections of the cube C = [-1, 1]^3
# --------------------------------------------------------------------------------------

_V = np.array(list(itertools.product((-1.0, 1.0), repeat=3)))
_E = np.array([(i, j) for i, j in itertools.combinations(range(8), 2)
               if np.sum(np.abs(_V[i] - _V[j])) == 2.0])


def section_area(nu: np.ndarray) -> np.ndarray:
    """``lambda(C cap nu^perp)`` for unit normals ``nu`` (shape (..., 3))."""
    nu = np.atleast_2d(nu)
    out = np.empty(len(nu))
    for k, v in enumerate(nu):
        s = _V @ v
        pts = []
        for i, j in _E:
            if s[i] * s[j] < 0:
                lam = s[i] / (s[i] - s[j])
                pts.append(_V[i] + lam * (_V[j] - _V[i]))
            elif abs(s[i]) < 1e-15:
                pts.append(_V[i])
        if abs(s[_E[-1][1]]) < 1e-15:
            pts.append(_V[_E[-1][1]])
        P = np.array(pts)
        # basis of the plane
        a = np.cross(v, [1.0, 0, 0] if abs(v[0]) < 0.9 else [0, 1.0, 0])
        a /= np.linalg.norm(a)
        b = np.cross(v, a)
        u = np.c_[P @ a, P @ b]
        ang = np.arctan2(u[:, 1], u[:, 0])
        u = u[np.argsort(ang)]
        x, y = u[:, 0], u[:, 1]
        out[k] = 0.5 * abs(np.dot(x, np.roll(y, -1)) - np.dot(y, np.roll(x, -1)))
    return out


def fibonacci_sphere(m: int) -> np.ndarray:
    """``m`` near-uniform unit vectors in the upper half space (antipodes are redundant)."""
    i = np.arange(m) + 0.5
    z = i / m  # (0, 1)
    r = np.sqrt(1 - z * z)
    th = np.pi * (1 + 5 ** 0.5) * i
    return np.c_[r * np.cos(th), r * np.sin(th), z]


def h_ic(W: np.ndarray, dirs: np.ndarray, rho: np.ndarray) -> tuple[np.ndarray, np.ndarray]:
    """``max_nu |W . nu| rho(nu)`` over a direction grid; returns (value, argmax index)."""
    M = np.abs(W @ dirs.T) * rho[None, :]
    k = np.argmax(M, axis=1)
    return M[np.arange(len(W)), k], k


def refine_dir(Wx: np.ndarray, nu0: np.ndarray) -> tuple[float, np.ndarray]:
    """Local maximization of ``(W . nu) rho(nu)`` over the sphere from ``nu0``."""
    sgn = np.sign(Wx @ nu0) or 1.0

    def f(p):
        v = np.array([math.sin(p[0]) * math.cos(p[1]), math.sin(p[0]) * math.sin(p[1]),
                      math.cos(p[0])])
        return -sgn * float(Wx @ v) * section_area(v)[0]

    th = math.acos(np.clip(nu0[2], -1, 1))
    ph = math.atan2(nu0[1], nu0[0])
    res = minimize(f, [th, ph], method="Nelder-Mead",
                   options={"xatol": 1e-9, "fatol": 1e-12, "maxiter": 400})
    p = res.x
    v = np.array([math.sin(p[0]) * math.cos(p[1]), math.sin(p[0]) * math.sin(p[1]),
                  math.cos(p[0])])
    return -float(res.fun), sgn * v


# --------------------------------------------------------------------------------------
# the curve
# --------------------------------------------------------------------------------------

def circ(t, a):
    d = np.abs(t - a) % TWO_PI
    return np.minimum(d, TWO_PI - d)


def curve_pieces(anchors: np.ndarray) -> list[tuple[float, float]]:
    """Maximal t-intervals on which every coordinate of gamma is linear."""
    br = np.sort(np.r_[anchors % TWO_PI, (anchors + np.pi) % TWO_PI, 0.0, TWO_PI])
    br = np.unique(np.round(br, 14))
    return [(br[i], br[i + 1]) for i in range(len(br) - 1) if br[i + 1] - br[i] > 1e-12]


def area_vector(anchors: np.ndarray) -> np.ndarray:
    """Signed areas ``(A_23, A_31, A_12) = (1/2) int x_j dx_k - x_k dx_j``."""
    out = np.zeros(3)
    for (j, k), slot in (((1, 2), 0), ((2, 0), 1), ((0, 1), 2)):
        tot = 0.0
        for lo, hi in curve_pieces(anchors):
            p, q = circ(lo, anchors), circ(hi, anchors)
            tot += 0.5 * (p[j] * q[k] - p[k] * q[j])
        out[slot] = tot
    return out


# --------------------------------------------------------------------------------------
# polynomial 1-forms alpha = sum_m c_m e_m
# --------------------------------------------------------------------------------------

class PolyForms:
    """Legendre basis ``P_a(y_1) P_b(y_2) P_c(y_3) dx_j``, ``y = 2x/pi - 1``, ``a+b+c <= D``."""

    def __init__(self, D: int):
        self.D = D
        self.mono = [(a, b, c) for a in range(D + 1) for b in range(D + 1 - a)
                     for c in range(D + 1 - a - b)]
        self.nb = 3 * len(self.mono)

    def _leg(self, y: np.ndarray, deriv: bool):
        """Table ``T[k, i, d] = P_d^{(deriv)}(y[:, i])``."""
        D = self.D
        T = np.empty((len(y), 3, D + 1))
        for d in range(D + 1):
            c = np.zeros(d + 1)
            c[d] = 1.0
            if deriv:
                c = L.legder(c) if d > 0 else np.zeros(1)
            T[:, :, d] = L.legval(y, c)
        return T

    def values(self, x: np.ndarray) -> np.ndarray:
        """``B[k, m]`` scalar value of monomial ``m`` at ``x[k]``."""
        y = 2 * x / np.pi - 1
        T = self._leg(y, False)
        return np.stack([T[:, 0, a] * T[:, 1, b] * T[:, 2, c] for a, b, c in self.mono], 1)

    def grads(self, x: np.ndarray) -> np.ndarray:
        """``G[k, m, i] = d/dx_i`` of monomial ``m`` at ``x[k]``."""
        y = 2 * x / np.pi - 1
        T = self._leg(y, False)
        dT = self._leg(y, True) * (2 / np.pi)
        cols = []
        for a, b, c in self.mono:
            cols.append(np.stack([dT[:, 0, a] * T[:, 1, b] * T[:, 2, c],
                                  T[:, 0, a] * dT[:, 1, b] * T[:, 2, c],
                                  T[:, 0, a] * T[:, 1, b] * dT[:, 2, c]], 1))
        return np.stack(cols, 1)

    def curl(self, x: np.ndarray) -> np.ndarray:
        """``C[k, :, s]``: curl of basis form ``s`` at ``x[k]`` (shape K x 3 x nb)."""
        G = self.grads(x)  # K, m, 3
        K, m = G.shape[0], G.shape[1]
        out = np.zeros((K, 3, 3 * m))
        # alpha = f dx_j: curl = grad f x e_j
        for j in range(3):
            e = np.zeros(3)
            e[j] = 1.0
            out[:, :, j * m:(j + 1) * m] = np.cross(G, e[None, None, :]).transpose(0, 2, 1)
        return out

    def line_integrals(self, anchors: np.ndarray) -> np.ndarray:
        """``int_gamma e_s`` for every basis form (exact Gauss-Legendre per linear piece)."""
        g, w = L.leggauss(self.D + 2)
        m = len(self.mono)
        out = np.zeros(3 * m)
        for lo, hi in curve_pieces(anchors):
            t = 0.5 * (hi - lo) * g + 0.5 * (hi + lo)
            x = np.stack([circ(tt, anchors) for tt in t])
            mid = 0.5 * (lo + hi)
            dx = (circ(mid + 1e-7, anchors) - circ(mid - 1e-7, anchors)) / 2e-7
            dx = np.round(dx)
            B = self.values(x) * (0.5 * (hi - lo) * w)[:, None]
            s = B.sum(0)
            for j in range(3):
                out[j * m:(j + 1) * m] += s * dx[j]
        return out


def grid(N: int) -> np.ndarray:
    g = (np.arange(N) + 0.5) * np.pi / N
    return np.stack(np.meshgrid(g, g, g, indexing="ij"), -1).reshape(-1, 3)


def corner_grid(N: int) -> np.ndarray:
    g = np.linspace(0, np.pi, N)
    return np.stack(np.meshgrid(g, g, g, indexing="ij"), -1).reshape(-1, 3)


def dual_bound(anchors, D: int, rounds: int = 60, dirs_m: int = 1500, check_N: int = 33,
               cut_N: int = 17, tol: float = 2e-4, coef_box: float = 1e4,
               deadline: float | None = None, log=print) -> dict:
    """Semi-infinite LP for the best degree-``D`` polynomial calibration of ``gamma``."""
    import time
    t0 = time.monotonic()
    anchors = np.asarray(anchors, float)
    P = PolyForms(D)
    gobj = P.line_integrals(anchors)
    dirs = fibonacci_sphere(dirs_m)
    rho = section_area(dirs)
    coarse_dirs = fibonacci_sphere(60)
    coarse_rho = section_area(coarse_dirs)
    rows = []

    def add_rows(pts, nus, rh):
        Cx = P.curl(pts)  # K, 3, nb
        for k in range(len(pts)):
            for nu, r in zip(nus[k], rh[k]):
                row = (nu @ Cx[k]) * r
                rows.append(row)
                rows.append(-row)

    seed = corner_grid(5)
    add_rows(seed, [coarse_dirs] * len(seed), [coarse_rho] * len(seed))
    cut_pts = np.r_[corner_grid(cut_N), grid(cut_N - 1)]
    Ccut = P.curl(cut_pts)
    hist = []
    c = None
    for rnd in range(rounds):
        A = np.array(rows)
        res = linprog(-gobj, A_ub=A, b_ub=np.full(len(A), 4.0),
                      bounds=[(-coef_box, coef_box)] * P.nb, method="highs")
        if res.status != 0:
            log(f"  LP status {res.status}: {res.message}")
            break
        c = res.x
        obj = -res.fun
        W = np.einsum("kis,s->ki", Ccut, c)
        val, idx = h_ic(W, dirs, rho)
        worst = np.argsort(-val)[:40]
        ratio = val.max() / 4.0
        hist.append({"round": rnd, "obj": obj, "ratio": float(ratio),
                     "bound": obj / max(ratio, 1.0), "rows": len(rows)})
        if rnd % 5 == 0 or ratio < 1 + tol:
            log(f"  D={D} rnd={rnd} obj={obj:.6f} ratio={ratio:.6f} "
                f"bound={obj / max(ratio, 1):.6f} rows={len(rows)}")
        if ratio < 1 + tol:
            break
        new_p, new_n, new_r = [], [], []
        for k in worst:
            if val[k] <= 4.0 * (1 + tol / 4):
                continue
            v, nu = refine_dir(W[k], dirs[idx[k]])
            new_p.append(cut_pts[k])
            new_n.append([nu, dirs[idx[k]]])
            new_r.append([section_area(nu)[0], rho[idx[k]]])
        if not new_p:
            break
        add_rows(np.array(new_p), new_n, new_r)
        if deadline and time.monotonic() > deadline:
            log("  deadline")
            break
    # dense certification (grid + direction refinement at the worst points)
    chk = np.r_[corner_grid(check_N), grid(check_N - 1)]
    vals = []
    for s in range(0, len(chk), 4000):
        W = np.einsum("kis,s->ki", P.curl(chk[s:s + 4000]), c)
        vals.append(h_ic(W, dirs, rho)[0])
    vals = np.concatenate(vals)
    worst = np.argsort(-vals)[:30]
    Wb = np.einsum("kis,s->ki", P.curl(chk[worst]), c)
    ref = max(refine_dir(Wb[i], dirs[h_ic(Wb[i:i + 1], dirs, rho)[1][0]])[0]
              for i in range(len(worst)))
    vmax = max(vals.max(), ref)
    obj = float(gobj @ c)
    return {"D": D, "anchors": anchors.tolist(), "objective": obj,
            "check_ratio": float(vmax / 4.0), "bound": obj / max(vmax / 4.0, 1.0),
            "rounds": len(hist), "rows": len(rows), "history": hist[-3:],
            "seconds": time.monotonic() - t0, "coef": c.tolist()}


def constant_bound(anchors) -> float:
    """Best constant-W calibration: ``max W . A`` s.t. ``h_IC(W) <= 4`` (pairs, n = 3)."""
    A = area_vector(np.asarray(anchors, float))
    dirs = fibonacci_sphere(20000)
    rho = section_area(dirs)
    # LP over W
    rows = np.r_[dirs * rho[:, None], -dirs * rho[:, None]]
    res = linprog(-A, A_ub=rows, b_ub=np.full(len(rows), 4.0), bounds=[(None, None)] * 3,
                  method="highs")
    return -res.fun


def section_area_fast(nu: np.ndarray) -> np.ndarray:
    """Vectorized ``lambda(C cap nu^perp)`` for unit normals ``nu`` (K x 3), generic ``nu``."""
    nu = np.atleast_2d(nu)
    # a cube vertex on the plane (e.g. nu = (1, 1, 0) / sqrt 2) breaks the edge-crossing
    # test; the area is continuous in nu, so nudge to a generic direction
    nu = nu + 1e-11 * np.array([0.5772, 0.6931, 0.4142])
    nu = nu / np.linalg.norm(nu, axis=1, keepdims=True)
    s = nu @ _V.T  # K, 8
    si, sj = s[:, _E[:, 0]], s[:, _E[:, 1]]
    cut = si * sj < 0
    lam = np.where(cut, si / np.where(cut, si - sj, 1.0), 0.0)
    P = _V[_E[:, 0]][None] + lam[..., None] * (_V[_E[:, 1]] - _V[_E[:, 0]])[None]
    ref = np.where(np.abs(nu[:, :1]) < 0.9, np.array([[1.0, 0, 0]]), np.array([[0, 1.0, 0]]))
    a = np.cross(nu, ref)
    a /= np.linalg.norm(a, axis=1, keepdims=True)
    b = np.cross(nu, a)
    u = np.einsum("kei,ki->ke", P, a)
    v = np.einsum("kei,ki->ke", P, b)
    ang = np.where(cut, np.arctan2(v, u), np.inf)
    order = np.argsort(ang, axis=1)
    u = np.take_along_axis(u, order, 1)
    v = np.take_along_axis(v, order, 1)
    ok = np.take_along_axis(cut, order, 1)
    u = np.where(ok, u, u[:, :1])
    v = np.where(ok, v, v[:, :1])
    return 0.5 * np.abs(np.sum(u * np.roll(v, -1, 1) - v * np.roll(u, -1, 1), axis=1))


def canon_gaps(g) -> tuple[int, int, int]:
    """Dihedral canonical form of a cyclic gap triple."""
    g = tuple(int(x) for x in g)
    rots = [g[i:] + g[:i] for i in range(3)]
    rots += [tuple(reversed(r)) for r in rots]
    return min(rots)


def triples_of(n: int):
    """All index triples with their canonical gap (anchors k * 2pi / n)."""
    out = []
    for t in itertools.combinations(range(n), 3):
        i, j, k = t
        out.append((t, canon_gaps((j - i, k - j, n - k + i))))
    return out


def ball_area_n(a: np.ndarray, b: np.ndarray) -> float:
    import discover_extremal_bound as deb
    return deb.ball_area(a, b)


def mixed_ratio(v, n, w_pair, pairs, w_tri, tris):
    """``(sum pair + triple densities) / (4 / lambda(B_P))`` for the plane spanned by ``v``."""
    X = v.reshape(2, n)
    q, _ = np.linalg.qr(X.T)
    a, b = q[:, 0], q[:, 1]
    tot = 0.0
    if len(pairs):
        i, j = pairs[:, 0], pairs[:, 1]
        tot += float(w_pair @ np.abs(a[i] * b[j] - a[j] * b[i]))
    if len(tris):
        Q = np.cross(a[tris], b[tris])  # T, 3
        nq = np.linalg.norm(Q, axis=1)
        keep = nq > 1e-13
        dens = np.zeros(len(tris))
        dens[keep] = 4 * nq[keep] / section_area_fast(Q[keep] / nq[keep, None])
        tot += float(w_tri @ dens)
    return tot * ball_area_n(a, b) / 4.0


def mixed_lp(n: int, tri_value: dict | None, rng, rounds: int = 200, starts: int = 16,
             log=print, deadline: float | None = None) -> dict:
    """Semi-infinite LP: pair columns ``2 phi (pi - phi)`` plus triple columns ``F(gaps)``."""
    import time
    anchors = TWO_PI * np.arange(n) / n
    pairs, pv = [], []
    for i, j in itertools.combinations(range(n), 2):
        phi = circ(anchors[i], anchors[j])
        if 1e-9 < phi < np.pi - 1e-9:
            pairs.append((i, j))
            pv.append(2 * phi * (np.pi - phi))
    pairs, pv = np.array(pairs), np.array(pv)
    tris, tv = [], []
    if tri_value:
        for t, g in triples_of(n):
            if g in tri_value:
                tris.append(t)
                tv.append(tri_value[g])
    tris = np.array(tris, int).reshape(-1, 3)
    tv = np.array(tv)
    mp_, mt = len(pairs), len(tris)
    values = np.r_[pv, tv]
    cuts = []

    def cut_row(v):
        X = v.reshape(2, n)
        q, _ = np.linalg.qr(X.T)
        a, b = q[:, 0], q[:, 1]
        lam = ball_area_n(a, b) / 4.0
        i, j = pairs[:, 0], pairs[:, 1]
        rp = np.abs(a[i] * b[j] - a[j] * b[i]) * lam
        rt = np.zeros(mt)
        if mt:
            Q = np.cross(a[tris], b[tris])
            nq = np.linalg.norm(Q, axis=1)
            keep = nq > 1e-13
            rt[keep] = 4 * nq[keep] / section_area_fast(Q[keep] / nq[keep, None]) * lam
        return np.r_[rp, rt]

    for i, j in itertools.combinations(range(n), 2):
        v = np.zeros(2 * n)
        v[i], v[n + j] = 1.0, 1.0
        cuts.append(cut_row(v))
    for _ in range(8 * n):
        cuts.append(cut_row(rng.standard_normal(2 * n)))
    worst, hist = [], []
    t0 = time.monotonic()
    for rnd in range(rounds):
        res = linprog(-values, A_ub=np.array(cuts), b_ub=np.ones(len(cuts)),
                      bounds=[(0, None)] * (mp_ + mt), method="highs")
        w = res.x
        wp, wt = w[:mp_], w[mp_:]
        f = lambda v: -mixed_ratio(v, n, wp, pairs, wt, tris)  # noqa: E731
        pool = rng.standard_normal((30 * starts, 2 * n))
        sc = np.array([-f(v) for v in pool])
        best_r, best_v = -np.inf, None
        for v0 in list(pool[np.argsort(-sc)[:starts]]) + worst[-6:]:
            r = minimize(f, v0, method="Nelder-Mead",
                         options={"maxiter": 150 * n, "xatol": 1e-9, "fatol": 1e-12,
                                  "adaptive": True})
            if -r.fun > best_r:
                best_r, best_v = -r.fun, r.x
        lpv = float(-res.fun)
        hist.append({"round": rnd, "lp": lpv, "ratio": best_r, "bound": lpv / max(1, best_r)})
        if rnd % 10 == 0:
            log(f"  n={n} rnd={rnd} lp={lpv:.5f} ratio={best_r:.6f} "
                f"bound={lpv / max(1, best_r):.5f} cuts={len(cuts)}")
        if best_r <= 1 + 1e-6:
            break
        cuts.append(cut_row(best_v))
        worst.append(best_v)
        if deadline and time.monotonic() > deadline:
            break
    lpv = float(-res.fun)
    tri_w = {}
    for (t, wv) in zip(tris.tolist(), wt):
        if wv > 1e-9:
            g = canon_gaps(((t[1] - t[0]), (t[2] - t[1]), n - t[2] + t[0]))
            tri_w[str(g)] = tri_w.get(str(g), 0.0) + float(wv)
    # Dual prices of the final (relaxed) LP. With y = -marginals >= 0, column j has price
    # sum_c y_c A[c, j] >= value_j. Raising any triple values up to their prices leaves y dual
    # feasible, so the LP optimum does not move: a triple class whose best conceivable value
    # (its exact sup-norm filling area) is below its price cannot improve the bound.
    A = np.array(cuts)[:len(res.ineqlin.marginals)]
    y = -np.asarray(res.ineqlin.marginals)
    price = y @ A
    tri_price = {}
    for t, p in zip(tris.tolist(), price[mp_:]):
        g = str(canon_gaps(((t[1] - t[0]), (t[2] - t[1]), n - t[2] + t[0])))
        tri_price[g] = min(tri_price.get(g, np.inf), float(p))
    return {"n": n, "lp_value": lpv, "max_ratio": float(best_r),
            "bound": lpv / max(1.0, best_r), "rounds": len(hist),
            "pair_weight_total": float(wp.sum()), "triple_weight_by_gaps": tri_w,
            "triple_price_by_gaps": tri_price,
            "pair_min_reduced_cost": float((price[:mp_] - pv).min()) if mp_ else None,
            "converged": bool(best_r <= 1 + 1e-6), "seconds": time.monotonic() - t0}
