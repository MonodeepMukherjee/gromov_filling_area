"""Vectorised Busemann-Hausdorff density in l_inf^4 (sup norm in f-coordinates, see dim4.py).

For a 2-plane P with orthonormal basis Q (4 x 2, f-coordinates), the section of the unit ball
{|x|_inf <= 1} is the polygon {y in R^2 : |Q_i . y| <= 1 for the four coordinates i}. Its
vertices are the pairwise intersections of the eight lines that are feasible; the area is the
shoelace sum over the vertices in angular order. Everything is batched over planes.
"""
import itertools

import numpy as np

L = np.array([[1, -1, 0, 0], [0, 1, -1, 0], [0, 0, 1, -1], [1, 0, 0, 1]], float)
LINV = np.linalg.inv(L)
S = np.pi / 4
PAIRS = list(itertools.combinations(range(8), 2))


def section_area(Q):
    """Area of the section by the planes Q (K x 4 x 2, orthonormal columns)."""
    A = np.concatenate([Q, -Q], axis=1)              # (K, 8, 2): |a . y| <= 1 for each row
    I, J = np.array(PAIRS).T
    a, b = A[:, I], A[:, J]                          # (K, 28, 2)
    det = a[..., 0] * b[..., 1] - a[..., 1] * b[..., 0]
    ok_det = np.abs(det) > 1e-12
    det_s = np.where(ok_det, det, 1.0)
    # solve a . y = 1, b . y = 1
    y0 = (b[..., 1] - a[..., 1]) / det_s
    y1 = (a[..., 0] - b[..., 0]) / det_s
    P = np.stack([y0, y1], -1)                       # (K, 28, 2)
    feas = ok_det & (np.einsum("kmi,kpi->kpm", A, P) <= 1 + 1e-9).all(-1)
    cnt = feas.sum(1)
    cen = (P * feas[..., None]).sum(1) / np.maximum(cnt, 1)[:, None]
    ang = np.arctan2(P[..., 1] - cen[:, None, 1], P[..., 0] - cen[:, None, 0])
    ang = np.where(feas, ang, np.inf)
    order = np.argsort(ang, axis=1)
    Ps = np.take_along_axis(P, order[..., None], 1)
    m = np.arange(P.shape[1])[None, :]
    nxt_i = (m + 1) % np.maximum(cnt, 1)[:, None]            # closing edge wraps to the first
    nxt = np.take_along_axis(Ps, nxt_i[..., None], 1)
    cr = Ps[..., 0] * nxt[..., 1] - Ps[..., 1] * nxt[..., 0]
    area = 0.5 * np.where(m < cnt[:, None], cr, 0).sum(1)
    return area


def bh_f(Uf, Vf):
    """Parallelogram BH area for f-vectors, batched (K x 4)."""
    G = np.stack([np.stack([(Uf * Uf).sum(1), (Uf * Vf).sum(1)], 1),
                  np.stack([(Uf * Vf).sum(1), (Vf * Vf).sum(1)], 1)], 1)
    eucl = np.sqrt(np.clip(np.linalg.det(G), 0, None))
    Q, _ = np.linalg.qr(np.stack([Uf, Vf], 2))
    return eucl * np.pi / section_area(Q)


def bh_z(U, V):
    """Physical BH area of the parallelogram spanned by S U, S V (l = S z is the physical
    coordinate). A form given in z-coordinates satisfies comass <= 1 iff
    |omega_z(U, V)| <= bh_z(U, V); no extra factor of S^2 appears."""
    Uf = (LINV @ (S * U).T).T
    Vf = (LINV @ (S * V).T).T
    return bh_f(Uf, Vf)
