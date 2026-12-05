#!/usr/bin/env python3
"""Position-dependent (nonlinear) pair calibrations in l^inf_n for Kuratowski curves.

Units: Mathlib's unnormalized ``mu_H^2`` (round hemisphere = 8; 2 pi^2/3 ~ 6.5797 is the
supremum of *constant* unsigned pair calibrations, ``NAnchorBound.lean``).

Family. For anchors ``theta_k = 2 pi k / n`` the clamped anchor map
``q(x) = (min(d(x, iota theta_k), pi))_k`` is 1-Lipschitz into ``l^inf_n`` and takes values in

    R_n = {y in [0, pi]^n : |y_u - y_v| <= d_uv <= y_u + y_v}.

A 2-form ``omega = sum_{u<v} w_uv(y_u, y_v) dy_u ^ dy_v`` whose coefficient of the pair
``(u, v)`` depends only on ``(y_u, y_v)`` is closed for *every* choice of the functions
``w_uv``: it is genuinely nonlinear and not a constant pair calibration. With ``w_uv >= 0`` the
unoriented covering argument of ``NAnchorBound`` extends formally (no Stokes, no orientation):
the projection ``pi_uv(q(M))`` covers the anchor rectangle ``rect_uv``, so

    sum_{u<v} int_{rect_uv} w_uv  <=  sum_{u<v} int_{pi_uv(q M)} w_uv  <=  mu_H^2(M)

provided the pointwise comass condition holds at every ``y`` in ``R_n``:

    sum_{u<v} w_uv(y_u, y_v) |p_uv(P)| * lambda(B_P) / 4 <= 1   for every 2-plane P,

(``p`` = Pluecker coordinates of an orthonormal frame, ``B_P`` = unit ball of the sup norm on P).
Constant ``w`` recovers the NAnchor LP. Here ``w_g`` (one function per gap ``g``, by rotation
symmetry) is piecewise constant on a ``K x K`` grid of ``[0, pi]^2``; the semi-infinite LP is
solved by cutting planes over sample points ``y in R_n`` and a pool of planes, and the reported
``bound = LP value / max violation ratio`` on fresh, denser samples is numerical evidence, not
a proof.

Usage: ``python3 scripts/discover_nonplanar_calibration.py --ns 3 5 7 --grids 1 4 8``
(``--workers`` defaults to ``min(2, os.cpu_count())``: the 8 GB host panicked
when more workers ran beside a Lean build).
"""

from __future__ import annotations

import os

for _v in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS",
           "VECLIB_MAXIMUM_THREADS"):
    os.environ.setdefault(_v, "1")

import argparse  # noqa: E402
import itertools  # noqa: E402
import json  # noqa: E402
import time  # noqa: E402
from concurrent.futures import ProcessPoolExecutor, as_completed  # noqa: E402
from datetime import datetime, timezone  # noqa: E402
from pathlib import Path  # noqa: E402

import numpy as np  # noqa: E402
from scipy.optimize import linprog  # noqa: E402
from scipy.spatial import ConvexHull  # noqa: E402

PI = np.pi
BLOCK_BYTES = 64 << 20  # cap on each block of the point-by-plane ratio matrix
REF = {"16pi^2/27": 16 * PI ** 2 / 27, "2pi^2/3": 2 * PI ** 2 / 3,
       "14zeta(3)/pi in muH": 56 * 1.2020569031595942 / PI ** 2, "hemisphere": 8.0}


def log(msg: str) -> None:
    ts = datetime.now(timezone.utc).isoformat(timespec="seconds")
    print(f"[{ts}] {msg}", flush=True)


# ---------------------------------------------------------------- geometry of l^inf_n planes

def ball_area(a: np.ndarray) -> float:
    """Area of ``{u in R^2 : |a_i . u| <= 1}`` for rows ``a_i`` (polar of conv(+-a_i))."""
    pts = np.vstack([a, -a])
    hull = ConvexHull(pts)
    verts = []
    for eq in hull.equations:  # n . x + c <= 0 on the hull, c < 0
        nrm, c = eq[:2], eq[2]
        verts.append(nrm / (-c))
    v = np.array(verts)
    ang = np.arctan2(v[:, 1], v[:, 0])
    v = v[np.argsort(ang)]
    x, y = v[:, 0], v[:, 1]
    return 0.5 * abs(np.dot(x, np.roll(y, -1)) - np.dot(y, np.roll(x, -1)))


def plane_data(frames: np.ndarray, pairs: list[tuple[int, int]]):
    """For orthonormal frames (K, n, 2): |Pluecker| (K, #pairs) and lambda(B_P) / 4 (K,)."""
    K = len(frames)
    pl = np.empty((K, len(pairs)))
    lam = np.empty(K)
    for k, A in enumerate(frames):
        for j, (u, v) in enumerate(pairs):
            pl[k, j] = abs(A[u, 0] * A[v, 1] - A[v, 0] * A[u, 1])
        lam[k] = ball_area(A) / 4.0
    return pl, lam


def random_frames(K: int, n: int, rng) -> np.ndarray:
    G = rng.standard_normal((K, n, 2))
    Q, _ = np.linalg.qr(G)
    return Q[:, :, :2]


def structured_frames(n: int) -> np.ndarray:
    """Coordinate planes and planes through sign vectors (where cube sections are extremal)."""
    out = []
    for u, v in itertools.combinations(range(n), 2):
        A = np.zeros((n, 2))
        A[u, 0] = A[v, 1] = 1
        out.append(A)
    rng = np.random.default_rng(7)
    for _ in range(400):
        s = rng.choice([-1.0, 0.0, 1.0], size=(n, 2))
        if np.linalg.matrix_rank(s) == 2:
            Q, _ = np.linalg.qr(s)
            out.append(Q[:, :2])
    # regular configurations a_k = (cos, sin)(pi k j / n): equality cases of the zonotope bound
    for j in range(1, n):
        t = PI * j * np.arange(n) / n
        A = np.c_[np.cos(t), np.sin(t)]
        Q, _ = np.linalg.qr(A)
        out.append(Q[:, :2])
    return np.array(out)


# ---------------------------------------------------------------- the anchor curve and region

def circ(a, b):
    d = np.abs(a - b) % (2 * PI)
    return np.minimum(d, 2 * PI - d)


def setup(n: int):
    anchors = 2 * PI * np.arange(n) / n
    pairs = list(itertools.combinations(range(n), 2))
    gaps = [min((v - u) % n, (u - v) % n) for u, v in pairs]
    dmat = circ(anchors[:, None], anchors[None, :])
    return anchors, pairs, gaps, dmat


def in_region(Y: np.ndarray, dmat: np.ndarray, pairs) -> np.ndarray:
    ok = np.all((Y >= 0) & (Y <= PI), axis=1)
    for u, v in pairs:
        d = dmat[u, v]
        ok &= (np.abs(Y[:, u] - Y[:, v]) <= d + 1e-12) & (Y[:, u] + Y[:, v] >= d - 1e-12)
    return ok


def sample_region(m: int, n: int, dmat, pairs, anchors, rng) -> np.ndarray:
    """Points of R_n: boundary-curve points, the hemisphere-like interior, and random points."""
    pts = []
    th = rng.uniform(0, 2 * PI, m // 4)
    curve = circ(th[:, None], anchors[None, :])
    pts.append(curve)
    # pull curve points toward the centre (pi/2, ..., pi/2) and toward the corner pi
    t = rng.uniform(0, 1, (m // 4, 1))
    pts.append((1 - t) * curve[: m // 4] + t * (PI / 2))
    t = rng.uniform(0, 1, (m // 8, 1))
    pts.append(np.minimum((1 - t) * curve[: m // 8] + t * PI, PI))
    while sum(len(p) for p in pts) < m:
        Y = rng.uniform(0, PI, (4 * m, n))
        pts.append(Y[in_region(Y, dmat, pairs)][: m])
    Y = np.vstack(pts)[:m]
    return Y[in_region(Y, dmat, pairs)]


def _clip(poly, a, b, c):
    """Sutherland-Hodgman clip of a polygon to the half plane ``a x + b y <= c``."""
    out = []
    for k in range(len(poly)):
        p, q = poly[k], poly[(k + 1) % len(poly)]
        fp, fq = a * p[0] + b * p[1] - c, a * q[0] + b * q[1] - c
        if fp <= 0:
            out.append(p)
        if fp * fq < 0:
            t = fp / (fp - fq)
            out.append((p[0] + t * (q[0] - p[0]), p[1] + t * (q[1] - p[1])))
    return out


def _area(poly) -> float:
    if len(poly) < 3:
        return 0.0
    x = np.array([p[0] for p in poly])
    y = np.array([p[1] for p in poly])
    return 0.5 * abs(np.dot(x, np.roll(y, -1)) - np.dot(y, np.roll(x, -1)))


def rect_fraction(d: float, K: int) -> np.ndarray:
    """Exact area of ``rect_d cap cell`` for the K x K grid on [0, pi]^2, where
    ``rect_d = {|a - b| <= d, d <= a + b <= 2 pi - d}`` (the anchor rectangle)."""
    h = PI / K
    out = np.zeros((K, K))
    for i in range(K):
        for j in range(K):
            poly = [(i * h, j * h), ((i + 1) * h, j * h), ((i + 1) * h, (j + 1) * h),
                    (i * h, (j + 1) * h)]
            for a, b, c in ((1, -1, d), (-1, 1, d), (-1, -1, -d), (1, 1, 2 * PI - d)):
                poly = _clip(poly, a, b, c)
                if not poly:
                    break
            out[i, j] = _area(poly)
    return out


# ---------------------------------------------------------------- one LP job

def lp_job(spec: dict) -> dict:
    n, K, seed, cap = spec["n"], spec["K"], spec["seed"], spec["cap"]
    rng = np.random.default_rng(seed)
    t0 = time.time()
    anchors, pairs, gaps, dmat = setup(n)
    m = n // 2
    G = sorted(set(gaps))
    nv = len(G) * K * K
    gidx = {g: k for k, g in enumerate(G)}
    c = np.zeros(nv)
    for g in G:
        cnt = sum(1 for x in gaps if x == g)
        frac = rect_fraction(2 * PI * g / n, K)
        c[gidx[g] * K * K:(gidx[g] + 1) * K * K] = cnt * frac.ravel()

    frames = np.vstack([structured_frames(n), random_frames(spec["pool"], n, rng)])
    PL, LAM = plane_data(frames, pairs)

    def var_index(Y):
        cells = np.minimum((Y / (PI / K)).astype(int), K - 1)
        idx = np.empty((len(Y), len(pairs)), dtype=int)
        for j, (u, v) in enumerate(pairs):
            idx[:, j] = gidx[gaps[j]] * K * K + cells[:, u] * K + cells[:, v]
        return idx

    def worst(x, Y, top):
        """Max ratio over the plane pool at each point; returns rows of the top violations."""
        idx = var_index(Y)
        W = x[idx]                               # (npts, #pairs)
        # The full (npts, nplanes) ratio matrix reached ~5 GB per worker in the verification
        # pass (4x points, 4x planes) and panicked the 8 GB host; build it in row blocks of
        # at most ~BLOCK_BYTES instead. Same r and k, bounded memory.
        step = max(1, BLOCK_BYTES // (8 * max(1, len(PL))))
        k = np.empty(len(Y), dtype=int)
        r = np.empty(len(Y))
        for lo in range(0, len(Y), step):
            R = (W[lo:lo + step] @ PL.T) * LAM[None, :]
            k[lo:lo + step] = np.argmax(R, axis=1)
            r[lo:lo + step] = R[np.arange(len(R)), k[lo:lo + step]]
        order = np.argsort(-r)[:top]
        rows = []
        for i in order:
            row = np.zeros(nv)
            np.add.at(row, idx[i], PL[k[i]] * LAM[k[i]])
            rows.append(row)
        return r, order, rows

    Y = sample_region(spec["pts"], n, dmat, pairs, anchors, rng)
    A_rows, x = [], np.full(nv, 1e-3)
    _, _, rows = worst(np.ones(nv), Y, min(len(Y), 4 * nv))
    A_rows.extend(rows)
    value, it = 0.0, 0
    while time.time() - t0 < cap and it < spec["rounds"]:
        it += 1
        res = linprog(-c, A_ub=np.array(A_rows), b_ub=np.ones(len(A_rows)),
                      bounds=[(0, spec["wmax"])] * nv, method="highs")
        if res.status != 0:
            break
        x, value = res.x, -res.fun
        r, order, rows = worst(x, Y, 200)
        if r[order[0]] <= 1 + 1e-7:
            Y = np.vstack([Y, sample_region(spec["pts"], n, dmat, pairs, anchors, rng)])
            r, order, rows = worst(x, Y, 200)
            if r[order[0]] <= 1 + 1e-7:
                break
        A_rows.extend(rows[: int(np.sum(r[order] > 1 + 1e-7))])

    # verification on fresh points and a fresh, larger plane pool
    vr = np.random.default_rng(seed + 1000)
    Yv = sample_region(4 * spec["pts"], n, dmat, pairs, anchors, vr)
    fr = np.vstack([structured_frames(n), random_frames(4 * spec["pool"], n, vr)])
    PL, LAM = plane_data(fr, pairs)
    r, order, _ = worst(x, Yv, 1)
    ratio = max(1.0, float(r[order[0]]))
    const = None
    if K == 1:
        const = value
    return {"n": n, "K": K, "seed": seed, "lp_value": value, "rounds": it,
            "verify_ratio": ratio, "bound": value / ratio, "constraints": len(A_rows),
            "seconds": round(time.time() - t0, 1), "constant_lp": const,
            "weights": x.reshape(len(G), K, K).round(5).tolist() if K <= 8 else None}


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--ns", type=int, nargs="+", default=[3, 5, 7])
    ap.add_argument("--grids", type=int, nargs="+", default=[1, 4, 8])
    ap.add_argument("--seeds", type=int, default=1)
    ap.add_argument("--workers", type=int, default=min(2, os.cpu_count() or 1))
    ap.add_argument("--cap", type=float, default=1800.0)
    ap.add_argument("--rounds", type=int, default=200)
    ap.add_argument("--pts", type=int, default=3000)
    ap.add_argument("--pool", type=int, default=1500)
    ap.add_argument("--wmax", type=float, default=4.0)
    ap.add_argument("--out", default="benchmarks/nonplanar_calibration.json")
    a = ap.parse_args()
    specs = [{"n": n, "K": K, "seed": 2026 + s, "cap": a.cap, "rounds": a.rounds,
              "pts": a.pts, "pool": a.pool, "wmax": a.wmax}
             for n in a.ns for K in a.grids for s in range(a.seeds)]
    log(f"{len(specs)} jobs on {a.workers} workers; references {REF}")
    out = []
    with ProcessPoolExecutor(max_workers=a.workers) as ex:
        futs = {ex.submit(lp_job, s): s for s in specs}
        for f in as_completed(futs):
            try:
                r = f.result()
            except Exception as e:  # keep the campaign going
                r = {"spec": futs[f], "error": repr(e)}
            out.append(r)
            if "error" not in r:
                log(f"n={r['n']} K={r['K']} LP={r['lp_value']:.5f} ratio={r['verify_ratio']:.5f}"
                    f" bound={r['bound']:.5f} rounds={r['rounds']} {r['seconds']}s")
            else:
                log(f"error {r}")
            Path(a.out).write_text(json.dumps({"references": REF, "results": out}, indent=1))
    best = max((r for r in out if "bound" in r), key=lambda r: r["bound"], default=None)
    if best:
        log(f"best verified bound {best['bound']:.5f} (n={best['n']}, K={best['K']}); "
            f"2pi^2/3 = {REF['2pi^2/3']:.5f}")


if __name__ == "__main__":
    main()
