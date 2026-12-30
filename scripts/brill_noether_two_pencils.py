#!/usr/bin/env python3
"""Both g^1_3's of a genus-4 ovalless real curve (genus-2 fillings), signature (4,0).

X = {F(z,w) = 0} in P^1 x P^1 has bidegree (3,3) and is invariant under the antipodal map on
both factors; its two projections are the two antipodal degree-3 maps.  The coefficients satisfy
a[3-i,3-j] = (-1)^(i+j) conj(a[i,j]): 16 real parameters, 9 real moduli.  For each projection the
branch data are found by root tracking and passed to brill_noether_monodromy.LineCover.
"""
import argparse
import itertools
import json
import math
from multiprocessing import Pool

import brill_noether_monodromy as bn  # sets the BLAS thread limits before numpy
import numpy as np

PERMS = np.array(list(itertools.permutations(range(3))))
S = np.sqrt([1.0, 3.0, 3.0, 1.0])
SIGN = (-1.0) ** np.add.outer(np.arange(4), np.arange(4))


def real_form(g):
    """32 Gaussians -> SU(2)xSU(2)-invariant random real form."""
    a = (g[:16] + 1j * g[16:]).reshape(4, 4)
    a = a + (SIGN * a.conj())[::-1, ::-1]
    return a * np.outer(S, S) / np.linalg.norm(a)


def to_sphere(p, q):
    """Point p/q of CP^1 as a unit vector; the antipode is -1/conj."""
    n = np.abs(p) ** 2 + np.abs(q) ** 2
    m = 2 * p * np.conj(q)
    return np.stack([m.real, m.imag, np.abs(p) ** 2 - np.abs(q) ** 2], -1) / n[..., None]


def homog(x):
    """Unit vector -> (p, q) with p/q its stereographic coordinate."""
    up = x[:, 2] > 0
    c = x[:, 0] + 1j * x[:, 1]
    return np.where(up, 1 + x[:, 2], c), np.where(up, c.conj(), 1 - x[:, 2])


def fibres(a, x):
    """The three w-points over each base point x, as unit vectors (n, 3, 3)."""
    p, q = homog(x)
    c = np.stack([p ** i * q ** (3 - i) for i in range(4)], 1) @ a  # ascending in w
    flip = np.abs(c[:, 0]) > np.abs(c[:, 3])  # solve for 1/w when that is better conditioned
    c = np.where(flip[:, None], c[:, ::-1], c)
    M = np.zeros((len(c), 3, 3), complex)
    M[:, 1, 0] = M[:, 2, 1] = 1
    M[:, :, 2] = -c[:, :3] / c[:, 3:]
    r = np.linalg.eigvals(M)
    one = np.ones_like(r)
    f = flip[:, None]
    return to_sphere(np.where(f, one, r), np.where(f, r, one))


def match(u, v):
    """Best matching u[s] ~ v[perm[s]] and its reliability (largest step / smallest gap)."""
    D = np.linalg.norm(u[:, :, None] - v[:, None], axis=-1)
    cost = np.stack([D[:, range(3), p].max(1) for p in PERMS], 1)
    b = cost.argmin(1)
    gap = np.min([np.linalg.norm(u[:, i] - u[:, j], axis=1) for i, j in ((0, 1), (0, 2), (1, 2))],
                 0)
    return PERMS[b], cost.min(1) / gap


def transport(a, path):
    """Permutation from the fibre over path[0] to that over path[-1] (each in `fibres` order)."""
    x = path / np.linalg.norm(path, axis=1)[:, None]
    f = fibres(a, x)
    for _ in range(40):
        P, bad = match(f[:-1], f[1:])
        k = np.flatnonzero(bad > 0.3)
        if not len(k):
            break
        mid = x[k] + x[k + 1]
        mid /= np.linalg.norm(mid, axis=1)[:, None]
        x, f = np.insert(x, k + 1, mid, 0), np.insert(f, k + 1, fibres(a, mid), 0)
    else:
        raise ArithmeticError("path too close to a branch point")
    s = np.arange(3)
    for p in P:
        s = p[s]
    return s, f[0], f[-1]


def branch_points(a):
    t = np.exp(2j * np.pi * np.arange(16) / 16)
    d, c, b, e = (np.stack([t ** i for i in range(4)], 1) @ a).T  # d + c w + b w^2 + e w^3
    disc = 18 * e * b * c * d - 4 * b ** 3 * d + b * b * c * c - 4 * e * c ** 3 - 27 * (e * d) ** 2
    co = np.fft.fft(disc)[:13] / 16
    r = np.roots(co[::-1])
    return to_sphere(r, np.ones_like(r))


def rotate_base(a, rng):
    """Random SU(2) change z = (al z' + be)/(-be* z' + al*); returns the form and the change."""
    v = rng.normal(size=4)
    v /= np.linalg.norm(v)
    al, be = complex(v[0], v[1]), complex(v[2], v[3])
    out = np.zeros_like(a)
    for i in range(4):
        q = np.array([1.0 + 0j])  # (al z + be)^i (-be* z + al*)^(3-i), ascending
        for k in range(3):
            q = np.convolve(q, [be, al] if k < i else [al.conjugate(), -be.conjugate()])
        out += np.outer(q, a[i])
    return out, (al, be)


def seg(p, q, n=24):
    t = np.linspace(0, 1, n)[:, None]
    p, q = np.array(p, float), np.array(q, float)
    return (1 - t) * p / np.linalg.norm(p) + t * q / np.linalg.norm(q)


def line_cover(a, rng, tries=6):
    """Monodromy of the projection to z, in the conventions of LineCover."""
    for _ in range(tries):
        try:
            b, u = rotate_base(a, rng)
            c = _line_cover(b)
            c.form, c.su2 = b, u
            return c
        except ArithmeticError:
            continue
    raise ArithmeticError("tracking failed in every chart")


def _line_cover(a):
    v = branch_points(a)
    if np.abs(np.linalg.norm(v[:, None] + v[None], axis=-1)).min(1).max() > 1e-4:
        raise ArithmeticError("branch points not antipodally paired")
    v = v[v[:, 2] > 0]
    if len(v) != 6 or v[:, 2].min() < 0.02:
        raise ArithmeticError("branch point near the line at infinity")
    x, y = v[:, 0] / v[:, 2], v[:, 1] / v[:, 2]
    o = np.argsort(x)
    x, y, v = x[o], y[o], v[o]
    low = y.min() - 1 - np.ptp(y)
    cols = np.r_[x[0] - 1, (x[1:] + x[:-1]) / 2, x[-1] + 1]
    P0 = [-1.0, 0, 0]
    ends = [P0] + [[c, low, 1] for c in cols]
    along, s = [], np.arange(3)
    for p, q in zip(ends[:-1], ends[1:]):
        s = transport(a, seg(p, q))[0][s]
        along.append(s)  # label -> fibre index at the foot of each column
    s = transport(a, seg(ends[-1], [1.0, 0, 0]))[0][s]
    f0 = fibres(a, np.array([P0]))
    f1 = fibres(a, np.array([[1.0, 0, 0]]))
    back, bad = match(-f1, f0)
    if bad[0] > 1e-3:
        raise ArithmeticError("fibre at infinity not tau-invariant")
    A = back[0][s]
    ts = []
    for i in range(6):
        top = y[i] + 1 + 0.5 * abs(y[i])
        c = [[cols[i], low, 1], [cols[i], top, 1], [cols[i + 1], top, 1], [cols[i + 1], low, 1]]
        path = np.concatenate([seg(p, q) for p, q in zip(c[:-1], c[1:])])
        path = path[np.r_[True, np.linalg.norm(np.diff(path, axis=0), axis=1) > 1e-12]]
        m = transport(a, path)[0][along[i]]
        inv = np.argsort(along[i + 1])
        ts.append(inv[m])
    prod = np.arange(3)
    for t in ts:
        if sorted(bn.cycle_type(tuple(t))) != [1, 2]:
            raise ArithmeticError("local monodromy is not a transposition")
        prod = t[prod]
    if (A[A[prod]] != np.arange(3)).any():
        raise ArithmeticError("a^2 t_1...t_6 != 1")
    c = bn.LineCover(v, np.array(ts), A)
    c.cols, c.low, c.along = cols, low, along
    return c


def label(c, x, target):
    """Sheet label of the point of the curve over x (upper hemisphere) nearest to `target`."""
    X, Y = x[:2] / x[2]
    i = min(max(int(np.searchsorted(c.cols, X)) - 1, 0), 5) if X > c.cols[0] else 0
    lo = min(c.low, Y - 1)
    path = np.concatenate([seg([c.cols[i], c.low, 1], [X, lo, 1], 12), seg([X, lo, 1], x)[1:]])
    m, _, f = transport(c.form, path)
    pos = f[m[c.along[i]]]  # position of each label
    D = np.linalg.norm(pos[:, None] - target[None], axis=-1)
    return D.argmin(0)


def move(x, su2, inverse=False):
    """The rotation of S^2 given by z = (al z' + be)/(-be* z' + al*), applied to unit vectors."""
    al, be = su2
    if inverse:
        al, be = al.conjugate(), -be
    p, q = homog(x)
    return to_sphere(al * p + be * q, -be.conjugate() * p + al.conjugate() * q)


def stretch(a, z, w):
    """Ratio (round length in w)/(round length in z) along the curve at (z, w)."""
    pz, qz = homog(z)
    pw, qw = homog(w)
    i = np.arange(4)

    def mono(p, q):
        v = np.stack([p ** k * q ** (3 - k) for k in i], 1)
        # derivative along the unit-speed SU(2) direction (p, q) -> (-conj q, conj p)
        dp = np.stack([k * p ** max(k - 1, 0) * q ** (3 - k) for k in i], 1)
        dq = np.stack([(3 - k) * p ** k * q ** max(2 - k, 0) for k in i], 1)
        n = np.sqrt(np.abs(p) ** 2 + np.abs(q) ** 2)[:, None]
        return v, (-q.conj()[:, None] * dp + p.conj()[:, None] * dq) / n

    vz, dz = mono(pz, qz)
    vw, dw = mono(pw, qw)
    vz, dz = (m / np.linalg.norm(np.stack([pz, qz]), axis=0)[:, None] ** k
              for m, k in ((vz, 3), (dz, 2)))
    vw, dw = (m / np.linalg.norm(np.stack([pw, qw]), axis=0)[:, None] ** k
              for m, k in ((vw, 3), (dw, 2)))
    return (np.abs(np.einsum("ni,ij,nj->n", dz, a, vw))
            / np.abs(np.einsum("ni,ij,nj->n", vz, a, dw)))


def joint_rows(a, C, n, ids, rng):
    """Rows of the joint quadratic form at 6n points of Sigma (3n drawn from each pencil).

    With dA_i the two pulled-back round areas and q_i the sampling densities, the points have
    density n(q_1 dA_1 + q_2 dA_2); pencil i contributes sqrt(dA_i/density) * class weights.
    """
    parts, lens = [], [None, None]
    for first in (0, 1):
        c, o, form = C[first], C[1 - first], (a, a.T)[first]
        x, qx = c.sample(n, rng)
        fib = fibres(c.form, x)  # points of the other factor, original coordinate
        lab = np.array([label(c, x[k], fib[k]) for k in range(n)])
        y = move(fib.reshape(-1, 3), o.su2, inverse=True)
        z = np.repeat(move(x, c.su2), 3, 0)
        lam = stretch(form, z, fib.reshape(-1, 3)) ** 2
        sg = np.sign(y[:, 2:])
        y, zt = y * sg, z * sg  # tau-translate into the upper hemisphere
        lab2 = np.array([label(o, y[k], zt[k:k + 1])[0] for k in range(3 * n)])
        M1, ids[first], lens[first] = c.rows(x, ids[first])
        M2, ids[1 - first], lens[1 - first] = o.rows(y, ids[1 - first])
        dens = n * (np.repeat(qx, 3) + o.density(y) * lam)
        own = (M1[np.repeat(np.arange(n), 3), lab.ravel()], 1 / dens)
        oth = (M2[np.arange(3 * n), lab2], lam / dens)
        parts.append((own, oth) if first == 0 else (oth, own))
    R, V = [], []
    for i in (0, 1):
        M, wt = (np.concatenate([p[i][j] for p in parts]) for j in (0, 1))
        R.append(M * np.sqrt(wt)[:, None])
        V.append(wt @ M / lens[i])  # same points for cost and mass, so rare classes stay honest
    return R, V


def joint_bound(a, seed=0, n=400):
    """Bounds from pencil 1, pencil 2 and both together, on the same samples (fit, then score)."""
    rng = np.random.default_rng(seed)
    C = [line_cover(m, rng) for m in (a, a.T)]
    ids = [c.rows(c.sample(20000, rng)[0])[1] for c in C]
    fit, sc = (joint_rows(a, C, n, ids, rng) for _ in range(2))
    out = []
    for pick in ((0,), (1,), (0, 1)):
        (R, v), (Rs, vs) = ((np.hstack([d[0][i] for i in pick]),
                             np.concatenate([d[1][i] for i in pick])) for d in (fit, sc))
        out.append(bn.score(Rs, vs, bn.best_weights(R, v)))
    return out


def bounds(a, seed=0, npts=1200):
    """[(B, N, N_opt) for each of the two pencils]."""
    out = []
    for m in (a, a.T):
        rng = np.random.default_rng(seed)
        c = line_cover(m, rng)
        out.append((c.B(3000)[0], *c.N(npts, rng)))
    return out


def survey_job(seed):
    rng, rows, fail = np.random.default_rng(seed), [], 0
    while len(rows) < 25:
        a = real_form(rng.normal(size=32))
        try:
            b = bounds(a)
            if min(b[0][2], b[1][2]) < 1.15:
                b = bounds(a, 1, 6000)
            rows.append(b)
        except ArithmeticError:
            fail += 1
    return rows, fail


def attack_job(job):
    """Local search for a curve on which BOTH pencils give a small bound."""
    seed, steps = job
    rng = np.random.default_rng(seed)
    best, g, step, hist = math.inf, rng.normal(size=32), 0.5, []
    for k in range(steps):
        q = rng.normal(size=32) if k < 15 else g + step * rng.normal(size=32)
        try:
            v = max(b[2] for b in bounds(real_form(q)))
        except ArithmeticError:
            v = math.inf
        if v < best:
            best, g, step = v, q * math.sqrt(32) / np.linalg.norm(q), min(1.0, step * 1.5)
        elif k >= 15:
            step *= 0.93
        hist.append(best)
    return dict(seed=seed, g=g.tolist(), history=hist, final=bounds(real_form(g), 9, 10000))


def joint_attack_job(job):
    """Continue a search from g, now against the joint bound; score the end point afresh."""
    g, seed, steps = job
    rng = np.random.default_rng(1000 + seed)
    g = np.array(g)
    best, step, hist = joint_bound(real_form(g), 0, 120)[2], 0.3, []
    for _ in range(steps):
        q = g + step * rng.normal(size=32)
        try:
            v = joint_bound(real_form(q), 0, 120)[2]
        except ArithmeticError:
            v = math.inf
        if v < best:
            best, g, step = v, q * math.sqrt(32) / np.linalg.norm(q), min(1.0, step * 1.5)
        else:
            step *= 0.9
        hist.append(best)
    a = real_form(g)
    return dict(seed=seed, g=g.tolist(), history=hist, single=bounds(a, 9, 10000),
                joint=[joint_bound(a, s, 1000) for s in (1, 2)])


def weak_job(g):
    return joint_bound(real_form(np.array(g)), 3, 800)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("stage", choices=("survey", "joint"))
    ap.add_argument("--batches", type=int, default=16)
    ap.add_argument("--steps", type=int, default=90)
    ap.add_argument("--workers", type=int, default=2)
    a = ap.parse_args()
    f = bn.OUT / "two_pencils.json"
    with Pool(a.workers) as pool:
        if a.stage == "survey":
            sv = pool.map_async(survey_job, range(100, 100 + a.batches), 1)
            at = pool.map_async(attack_job, [(s, a.steps) for s in range(6)], 1)
            res = summary(sv.get())
            res["attacks"] = at.get()
            joint = pool.map(weak_job, [t["g"] for t in res["attacks"]], 1)
            for t, j in zip(res["attacks"], joint):
                t["joint"] = j
        else:
            res = json.load(open(f))
            res["joint_attacks"] = pool.map(
                joint_attack_job, [(t["g"], t["seed"], a.steps) for t in res["attacks"]], 1)
    json.dump(res, open(f, "w"))
    if a.stage == "survey":
        print({k: v for k, v in res.items() if k not in ("attacks", "samples")})
    for t in res["attacks" if a.stage == "survey" else "joint_attacks"]:
        print(t["seed"], np.round(t.get("final", t.get("single")), 3).tolist(),
              np.round(t["joint"], 3).tolist())


def summary(parts):
    s = np.array([r for p in parts for r in p[0]])
    m, one = s.max(1), s[:, 0]
    names = ("B", "N", "N_opt")
    return dict(count=len(s), tracking_failures=sum(p[1] for p in parts),
                one_pencil={k: float((one[:, i] >= 1).mean()) for i, k in enumerate(names)},
                best_of_two={k: float((m[:, i] >= 1).mean()) for i, k in enumerate(names)},
                median_B=float(np.median(one[:, 0])),
                corr_B=float(np.corrcoef(s[:, 0, 0], s[:, 1, 0])[0, 1]),
                min_best_N_opt=float(m[:, 2].min()), min_single_N_opt=float(s[:, :, 2].min()),
                samples=np.round(s, 4).tolist())


if __name__ == "__main__":
    main()
