#!/usr/bin/env python3
"""Strategy C (Brill-Noether pencils on the antipodal double cover): audit and repair.

M is an isometric filling of the circle of length 2*pi, Sigma = M/(antipodal boundary points)
and f: Sigma -> RP^2 is a branched conformal map of odd degree d (the quotient of a holomorphic
map X -> CP^1 that intertwines tau with the antipodal map).  For a projective line l let
sigma_l in S_d be its monodromy.  The monodromy inequality (results/brill_noether/README.md) is

    Area(M) >= 2 pi B(f),   B(f) = E_l [ sum over odd cycles c of sigma_l of 1/|c| ],

and its sharper form is Area(M) >= 2 pi N(f), N(f) = B^2 / (mean over x of sum_s w(x,s)^2).

Covers are encoded by branch points p_1..p_n in the affine chart (ordered by abscissa), a
transposition t_i for each (cut: vertical ray above p_i) and the monodromy a of the line at
infinity, subject to a^2 t_1...t_n = 1.

    python3 scripts/brill_noether_monodromy.py            # everything, about a minute, 2 workers
"""
import argparse
import itertools
import json
import math
import os
from collections import Counter
from fractions import Fraction
from multiprocessing import Pool
from pathlib import Path

os.environ.setdefault("OMP_NUM_THREADS", "1")
os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
import numpy as np  # noqa: E402

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / "results" / "brill_noether"
R_UNIT = 12.3358  # area optimum of the round sphere on the level-3 mesh (calib_L3.json)


# ------------------------------------------------------------------ exact averages over covers
def partitions(n, m=None):
    m = n if m is None else m
    if n == 0:
        yield ()
        return
    for k in range(min(n, m), 0, -1):
        for rest in partitions(n - k, k):
            yield (k,) + rest


def cycle_type(p):
    seen, out = set(), []
    for s in range(len(p)):
        k = 0
        while s not in seen:
            seen.add(s)
            s = p[s]
            k += 1
        if k:
            out.append(k)
    return tuple(sorted(out, reverse=True))


def odd_weight(lam):
    return sum((Fraction(1, k) for k in lam if k % 2), Fraction(0))


def class_size(lam):
    z = 1
    for k, m in Counter(lam).items():
        z *= k ** m * math.factorial(m)
    return math.factorial(sum(lam)) // z


def square_type(lam):
    return tuple(sorted((j for k in lam for j in ((k,) if k % 2 else (k // 2, k // 2))),
                        reverse=True))


def rep_sums(d, nmax):
    """H[n] = #{(a, t_1..t_n) : a^2 t_1...t_n = 1} in S_d, S[n] = sum of odd_weight(a)."""
    parts = list(partitions(d))
    step = {}
    for lam in parts:
        p, s = [], 0
        for k in lam:
            p += [s + (j + 1) % k for j in range(k)]
            s += k
        c = Counter()
        for i, j in itertools.combinations(range(d), 2):
            q = list(p)
            q[i], q[j] = q[j], q[i]
            c[cycle_type(q)] += 1
        step[lam] = c
    N = {lam: int(lam == (1,) * d) for lam in parts}
    H, S = [], []
    for _ in range(nmax + 1):
        w = {lam: class_size(lam) * N[square_type(lam)] for lam in parts}
        H.append(Fraction(sum(w.values())))
        S.append(sum((w[lam] * odd_weight(lam) for lam in parts), Fraction(0)))
        N = {lam: sum(m * N[mu] for mu, m in step[lam].items()) for lam in parts}
    return H, S


def connected_averages(dmax, nmax):
    """Mean of B over connected degree-d covers with n simple branch points, exactly.

    B is additive over components, so the labelled sums satisfy H = exp(C), S = C_S * H.
    """
    H = {0: [Fraction(int(n == 0)) for n in range(nmax + 1)]}
    S = {}
    for d in range(1, dmax + 1):
        H[d], S[d] = rep_sums(d, nmax)
    C, CS = {}, {}
    b = math.comb
    for d in range(1, dmax + 1):
        C[d], CS[d] = [], []
        for n in range(nmax + 1):
            c, s = H[d][n], S[d][n]
            for e in range(1, d):
                for k in range(n + 1):
                    m = b(n, k) * H[d - e][n - k]
                    c -= b(d - 1, e - 1) * m * C[e][k]
                    s -= b(d, e) * m * CS[e][k]
            C[d].append(c)
            CS[d].append(s)
    return C, CS


# ------------------------------------------------------------------ one cover, by sampling lines
def fibonacci(n):
    k = np.arange(n) + 0.5
    z = 1 - k / n  # hemisphere: uniform on RP^2
    t = math.pi * (1 + 5 ** 0.5) * k
    r = np.sqrt(1 - z * z)
    return np.stack([r * np.cos(t), r * np.sin(t), z], 1)


def flag_normals(npts, ndir, rng):
    x = random_points(npts, rng)
    x *= np.sign(x[:, 2:3])
    e = np.cross(x, [0.3, 0.5, 0.81])
    e /= np.linalg.norm(e, axis=1)[:, None]
    g = np.cross(x, e)
    th = (np.arange(ndir)[None, :] + rng.random((npts, 1))) * math.pi / ndir
    u = np.cos(th)[..., None] * e[:, None] + np.sin(th)[..., None] * g[:, None]
    return x, u.reshape(-1, 3), np.cross(u, x[:, None]).reshape(-1, 3)


def cycle_lengths(sig):
    """sig: (L, d) permutations; returns the length of the cycle through each sheet."""
    L, d = sig.shape
    out = np.zeros((L, d), int)
    cur = np.tile(np.arange(d), (L, 1))
    for k in range(1, d + 1):
        cur = np.take_along_axis(sig, cur, 1)
        out[(out == 0) & (cur == np.arange(d))] = k
    return out


class LineCover:
    """Connected or not, degree-d simple cover of RP^2 given by (points, transpositions, a)."""

    def __init__(self, pts, ts, a):
        pts = np.asarray(pts, float)
        pts = pts * np.sign(pts[:, 2:3])
        o = np.argsort(pts[:, 0] / pts[:, 2])
        self.pts, self.ts, self.a = pts[o], np.asarray(ts), np.asarray(a)  # ts already in x-order
        self.d = len(a)

    def sigma(self, normals, start=None):
        """Monodromy of the lines n.x = 0, read left to right from abscissa `start`."""
        n = normals * np.where(normals[:, 1:2] >= 0, 1.0, -1.0)
        below = n @ self.pts.T < 0
        px = self.pts[:, 0] / self.pts[:, 2]
        s = np.tile(np.arange(self.d), (len(n), 1))
        right = np.ones_like(below) if start is None else px[None, :] > start[:, None]
        for i, t in enumerate(self.ts):
            m = below[:, i] & right[:, i]
            s[m] = t[s[m]]
        s = self.a[s]
        for i, t in enumerate(self.ts):
            m = below[:, i] & ~right[:, i]
            s[m] = t[s[m]]
        return s

    def B(self, nlines=4000):
        k = cycle_lengths(self.sigma(fibonacci(nlines)))
        x = np.where(k % 2 == 1, 1.0 / k ** 2, 0).sum(1)  # sum over odd cycles of 1/length
        return float(x.mean()), k

    def sample(self, n, rng):
        """Points of RP^2 and their density: half uniform, half scale-free around branch points."""
        x = random_points(n, rng)
        eps = 1e-8
        m = len(self.pts)
        if m:
            k = np.flatnonzero(rng.random(n) < 0.5)
            p = self.pts[rng.integers(m, size=len(k))]
            u = eps ** rng.random(len(k))  # 1 - cos(distance), log-uniform on [eps, 1]
            e = np.cross(p, random_points(len(k), rng))
            e /= np.linalg.norm(e, axis=1)[:, None]
            x[k] = (1 - u)[:, None] * p + np.sqrt(u * (2 - u))[:, None] * e
        x *= np.where(x[:, 2:] >= 0, 1.0, -1.0)
        return x, self.density(x)

    def density(self, x):
        if not len(self.pts):
            return np.ones(len(x))
        eps = 1e-8
        # stable 1 - |cos|, from chords
        y = x[:, None]
        d2 = np.minimum(((y - self.pts) ** 2).sum(2), ((y + self.pts) ** 2).sum(2))
        u = np.maximum(d2 / 2, 1e-300)
        return 0.5 + 0.5 * np.where(u > eps, 1 / (u * -math.log(eps)), 0).mean(1)

    def flags(self, x):
        """Lines through each x: the directions split into arcs of constant monodromy.  Returns
        arc widths (n, arcs) and per (n, arcs, sheet) the cycle length and a class id
        (cut pattern of the line, component)."""
        m = max(1, len(self.pts))
        e = np.cross(x, [0.3, 0.5, 0.81])
        e /= np.linalg.norm(e, axis=1)[:, None]
        g = np.cross(x, e)
        vert = np.array([[0.0, 1.0, 0.0]])  # the chart's vertical direction also splits classes
        q = np.concatenate([self.pts, vert])
        th = np.sort(np.arctan2(g @ q.T, e @ q.T) % math.pi, 1)
        width = np.diff(np.c_[th, th[:, :1] + math.pi], axis=1)
        mid = th + width / 2
        m += len(self.pts) > 0
        u = np.cos(mid)[..., None] * e[:, None] + np.sin(mid)[..., None] * g[:, None]
        nn = np.cross(u, x[:, None]).reshape(-1, 3)
        start = np.repeat(x[:, 0] / x[:, 2], m)
        k = cycle_lengths(self.sigma(nn, start))
        n = nn * np.where(nn[:, 1:2] >= 0, 1.0, -1.0)
        below = n @ self.pts.T < 0
        right = (self.pts[:, 0] / self.pts[:, 2])[None, :] > start[:, None]
        s = np.tile(np.arange(self.d), (len(nn), 1))  # transport the sheet to the left end
        for i, t in enumerate(self.ts):
            c = below[:, i] & right[:, i]
            s[c] = t[s[c]]
        s = self.a[s]
        ref, lab = self.sigma(nn), s.copy()
        for _ in range(self.d):
            s = np.take_along_axis(ref, s, 1)
            lab = np.minimum(lab, s)
        cls = (below @ (1 << np.arange(len(self.ts))))[:, None] * self.d + lab
        shape = (len(x), m, self.d)
        return width / math.pi, k.reshape(shape), cls.reshape(shape)

    def rows(self, x, ids=None):
        """Class weights w of every (point, sheet): M[n, d, class], with the class list."""
        width, k, cls = self.flags(x)
        ids = np.unique(cls[k % 2 == 1]) if ids is None else ids
        j = np.searchsorted(ids, cls).clip(0, len(ids) - 1)
        ok = (k % 2 == 1) & (ids[j] == cls)
        M = np.zeros((len(x), self.d, len(ids)))
        P, A, S = np.nonzero(ok)
        np.add.at(M, (P, S, j[ok]), width[P, A])
        length = np.ones(len(ids))
        length[j[ok]] = k[ok]
        return M, ids, length

    def N(self, npts=1200, rng=None):
        """(sharp bound for weights 1/|c|, bound for optimised weights scored on fresh data)."""
        rng = np.random.default_rng(0) if rng is None else rng
        ids, data = None, []
        for _ in range(2):
            x, q = self.sample(npts, rng)
            M, ids, ln = self.rows(x, ids)
            wt = 1 / (q * npts)
            v = np.einsum("n,nsj->j", wt, M) / ln
            data.append(((M * np.sqrt(wt)[:, None, None]).reshape(-1, len(ids)), v))
            if len(data) == 1:
                c0 = 1 / ln
        c = best_weights(*data[0])
        return score(*data[1], c0), score(*data[1], c)


def best_weights(R, v):
    """min |Rc|^2 with v.c = 1, c >= 0 (penalty form; any c >= 0 gives a valid bound)."""
    from scipy.optimize import nnls
    big = 1e3
    return nnls(np.vstack([R, big * v]), np.r_[np.zeros(len(R)), big])[0]


def score(R, v, c):
    return float((v @ c) ** 2 / ((R @ c) ** 2).sum())


def weighted_bounds(samples):
    """samples: two independent (k, cls) arrays (points, directions, sheets); fit, then score."""
    from scipy.optimize import nnls
    k, cls = samples[0]
    ids = np.unique(cls[k % 2 == 1])
    data = []
    for k, cls in samples:
        npts, ndir, d = k.shape
        j = np.searchsorted(ids, cls).clip(0, len(ids) - 1)
        odd = k % 2 == 1
        ok = odd & (ids[j] == cls)
        M = np.zeros((npts, d, len(ids)))  # fraction of directions in each class
        P, _, S = np.nonzero(ok)
        np.add.at(M, (P, S, j[ok]), 1 / ndir)
        v = np.bincount(j[ok], weights=1 / k[ok], minlength=len(ids)) / (npts * ndir)
        w = np.where(odd, 1.0 / k, 0)
        plain = float((w ** 2).sum(2).mean() ** 2 / (w.mean(1) ** 2).sum(1).mean())
        data.append((M.reshape(-1, len(ids)), v, plain))
    # min |Mc|^2 with v.c = 1, c >= 0 (penalty form; any c >= 0 gives a valid bound)
    M, v, _ = data[0]
    big = 1e3
    c = nnls(np.vstack([M / math.sqrt(npts), big * v]), np.r_[np.zeros(len(M)), big])[0]
    M, v, plain = data[1]
    return plain, float((v @ c) ** 2 / (((M @ c) ** 2).sum() / npts))


def transitive(ts, a):
    d = len(a)
    seen, stack = {0}, [0]
    while stack:
        s = stack.pop()
        for p in itertools.chain(ts, [a]):
            if p[s] not in seen:
                seen.add(p[s])
                stack.append(p[s])
    return len(seen) == d


class Sampler:
    """Uniform connected tuples (t_1..t_n, a) with a^2 t_1...t_n = 1 (paths read left to right)."""

    def __init__(self, d, n):
        self.d, self.n = d, n
        self.tr = []
        for i, j in itertools.combinations(range(d), 2):
            t = list(range(d))
            t[i], t[j] = j, i
            self.tr.append(tuple(t))
        self.root = {}
        for a in itertools.permutations(range(d)):
            self.root.setdefault(tuple(a[a[s]] for s in range(d)), []).append(a)
        self.mx = max(map(len, self.root.values()))

    def __call__(self, rng):
        while True:
            ts = [self.tr[i] for i in rng.integers(len(self.tr), size=self.n)]
            p = list(range(self.d))
            for t in ts:
                p = [t[s] for s in p]
            inv = [0] * self.d
            for s, q in enumerate(p):
                inv[q] = s
            r = self.root.get(tuple(inv), [])
            if rng.random() * self.mx < len(r):
                a = r[rng.integers(len(r))]
                if transitive(ts, a):
                    return ts, a


def random_points(n, rng):
    v = rng.normal(size=(n, 3))
    return v / np.linalg.norm(v, axis=1)[:, None]


def survey(d, g, count, seed):
    rng = np.random.default_rng(seed)
    n = d + 2 * g - 1
    draw, rows = Sampler(d, n), []
    for _ in range(count):
        ts, a = draw(rng)
        c = LineCover(random_points(n, rng), ts, a)
        b, k = c.B(2000)
        plain, opt = c.N(rng=rng)
        if opt < 1.15:  # thin cells overfit at this size: settle near-threshold covers properly
            plain, opt = c.N(6000, rng)
        row = [b, plain, opt]
        if d == 3:
            row += [float((k == 1).all(1).mean()), float((k == 3).all(1).mean())]
        rows.append(row)
    return np.array(rows)


def survey_job(job):
    return survey(*job)


def cluster_job(job):
    """All 6 branch points in a cap of radius r, the far line having cycle type `kind`."""
    kind, r, seed = job
    rng = np.random.default_rng(seed)
    draw, out = Sampler(3, 6), []
    want = {"identity": (1, 1, 1), "transposition": (2, 1), "3-cycle": (3,)}[kind]
    while len(out) < 8:
        ts, a = draw(rng)
        if cycle_type(a) != want:
            continue
        z = 1 - rng.random(6) * (1 - math.cos(r))
        t = rng.random(6) * 2 * math.pi
        q = np.sqrt(1 - z * z)
        c = LineCover(np.stack([q * np.cos(t), q * np.sin(t), z], 1), ts, a)
        out.append([c.B()[0], *c.N(3000, rng)])
    return kind, r, np.array(out).mean(0).tolist(), np.array(out).min(0).tolist()


# ------------------------------------------------------------------ independent mesh cross-check
def half_circle(x, u, segs, th):
    """Cuts met by cos(t)x + sin(t)u, 0 < t < pi, as (time, index) lists per line."""
    A, C = np.array([s[0] for s in segs]), np.array([s[1] for s in segs])
    n = np.cross(x, u)
    sa, sc = n @ A.T, n @ C.T
    hit = sa * sc < 0
    lam = sa / np.where(hit, sa - sc, 1)
    X = A[None] + lam[..., None] * (C - A)[None]
    ang = np.arctan2(np.einsum("lsk,lk->ls", X, u), np.einsum("lsk,lk->ls", X, x))
    on = hit & (ang > 0)
    return [sorted((ang[l, i], i) for i in np.flatnonzero(on[l])) for l in range(len(x))]


def mesh_job(r):
    """Near-ties (N_opt within 2% of R on this mesh) are resampled with 6 times the lines."""
    q = mesh_curve(r)
    return mesh_curve(r, 1500, 40) if q["N_opt"] > 0.98 * q["R_hi"] / R_UNIT else q


def mesh_curve(r, npts=400, ndir=24):
    """Monodromy bounds of a curve given by cuts and tau = (antipode, theta), as in
    scripts/real_gonal_systole.py; none of the chart code above is used."""
    import sys
    sys.path.insert(0, str(ROOT / "scripts"))
    from real_gonal_systole import icosphere
    V, F = icosphere(3)
    cen = V[F].sum(1)
    cen /= np.linalg.norm(cen, axis=1)[:, None]
    th, segs = np.array(r.get("theta") or [0, 1, 2]), []
    for ci, (path, t) in enumerate(r["cuts"]):
        t = np.array(t)
        for sgn, p in ((1, t), (-1, th[t[th]])):
            q = sgn * cen[path]
            segs += [(q[i], q[i + 1], p, sgn * (ci + 1)) for i in range(len(q) - 1)]
    rng, samples, code = np.random.default_rng(5), [], {}
    for _ in range(2):
        x, n, u = flag_normals(npts, ndir, rng)
        x = np.repeat(x, ndir, 0)
        top = np.array([0.02, 0.03, 1.0])  # reference point of the line: nearest to `top`
        ref = top - (n @ top)[:, None] * n
        ref /= np.linalg.norm(ref, axis=1)[:, None]
        # orient the line through ref canonically, and flip the flag to match
        ru = np.cross(n, ref)
        flip = np.where(ru[:, :1] >= 0, 1.0, -1.0)
        n, u, ru = n * flip, u * flip, ru * flip
        tref = np.arctan2((ref * u).sum(1), (ref * x).sum(1))
        anti = tref < 0  # ref is behind x: run on to -ref and come back with tau
        fx, fr = half_circle(x, u, segs, th), half_circle(ref, ru, segs, th)
        k = np.zeros((len(x), 3), int)
        cls = np.zeros((len(x), 3), int)
        for l in range(len(x)):
            s = np.arange(3)
            at = None
            stop = tref[l] + (math.pi if anti[l] else 0)
            for ang, i in fx[l]:
                if at is None and ang > stop:
                    at = s.copy()
                s = segs[i][2][s]
            at = s.copy() if at is None else at
            k[l] = cycle_lengths(th[s][None])[0]
            if anti[l]:
                at = th[at]
            sr, word = np.arange(3), []
            for _, i in fr[l]:
                sr = segs[i][2][sr]
                word.append(segs[i][3])
                if len(word) > 1 and word[-1] == word[-2]:
                    word = word[:-2]
            sr = th[sr]
            lab = at.copy()
            for _ in range(3):
                at = sr[at]
                lab = np.minimum(lab, at)
            cls[l] = 3 * code.setdefault(tuple(word), len(code)) + lab
        samples.append((k.reshape(npts, ndir, 3), cls.reshape(npts, ndir, 3)))
    k = samples[1][0]
    b = float(np.where(k % 2 == 1, 1.0 / k ** 2, 0).sum(2).mean())
    plain, opt = weighted_bounds(samples)
    return dict(tag=r.get("tag"), genus=r.get("genus"), kept=bool((th == np.arange(3)).all()),
                B=b, N=plain, N_opt=opt, R_lo=r["lb"], R_hi=r["ub"])


def mesh_curves():
    src = ROOT / "results" / "real_gonal_systole"
    rows = [json.loads(q) for f in ("sweep_L3.jsonl", "degen_L3.jsonl", "adversary_L3.jsonl")
            for q in open(src / f)]
    return [{k: r.get(k) for k in ("tag", "genus", "cuts", "theta", "lb", "ub")}
            for r in rows if "cuts" in r and "lb" in r]


# ------------------------------------------------------------------ audit computations
def entropy_cutoff(target):
    """Least x with: area/sys^2 >= target for every closed orientable genus > 1 + x.

    Katz-Sabourau (math/0410312, Cor. 3.5): log^2(2 a^2 SR)/SR >= 4 pi b^2 (genus - 1) whenever
    4a + b < 1/2, SR = sys^2/area.  The left side decreases in SR while 2 a^2 SR < 1.
    """
    a = np.linspace(1e-4, 0.1249, 200001)
    sr = 1 / target
    return float((np.log(2 * a * a * sr) ** 2 / sr / (4 * math.pi * (0.5 - 4 * a) ** 2)).min())


def handle_filling(r):
    """Round hemisphere, polar cap of radius r replaced by a cylinder and a flat top with
    g tiny handles.  Returns the area up to the (arbitrarily small) handles."""
    s = math.sin(r)
    return 2 * math.pi * math.cos(r) + 2 * math.pi * s * (math.pi * s / 2) + math.pi * s * s


def swapped_ruling_example():
    """Smoothness mod p of {-x0^2+x1^2+x2^2+x3^2 = 0 = 4x0^3+x1^3+2x2^3+3x3^3} (genus 4)."""
    import sympy as sp
    x = sp.symbols("x0:4")
    q = -x[0] ** 2 + x[1] ** 2 + x[2] ** 2 + x[3] ** 2
    c = 4 * x[0] ** 3 + x[1] ** 3 + 2 * x[2] ** 3 + 3 * x[3] ** 3
    J = sp.Matrix([[sp.diff(h, v) for v in x] for h in (q, c)])
    eqs = [q, c] + [J[:, list(p)].det() for p in itertools.combinations(range(4), 2)]
    for p in (101, 103, 107):
        ok = all(sp.groebner([h.subs(v, 1) for h in eqs], *[u for u in x if u != v],
                             modulus=p, order="grevlex").exprs == [1] for v in x)
        if ok:
            return p
    return None


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--count", type=int, default=2000)
    ap.add_argument("--workers", type=int, default=2)
    a = ap.parse_args()
    OUT.mkdir(parents=True, exist_ok=True)
    res = {}

    C, CS = connected_averages(9, 9 + 2 * 12 - 1)
    res["averages"] = [dict(g=g, d=d, n=d + 2 * g - 1, exact=str(CS[d][n] / C[d][n]),
                            value=float(CS[d][n] / C[d][n]))
                       for d in (3, 5, 7, 9) for g in range(1, 13) for n in [d + 2 * g - 1]]
    res["entropy_cutoff"] = {k: entropy_cutoff(v) for k, v in
                             (("loewner", 3 ** 0.5 / 2), ("four_over_pi", 4 / math.pi))}
    res["handles"] = [dict(r=r, area_over_2pi=handle_filling(r) / (2 * math.pi))
                      for r in (0.3, 0.1, 0.03, 0.01, 0.001)]
    res["swapped_ruling_smooth_mod_p"] = swapped_ruling_example()

    plan = ((3, 2, a.count), (5, 2, a.count // 4), (3, 3, a.count // 4), (5, 3, a.count // 4))
    jobs = [(d, g, 100, 10000 * d + 1000 * g + i) for d, g, c in plan for i in range(c // 100)]
    radii = (0.1, 0.2, 0.4, 0.6, 0.8, 1.0, 1.25, 1.5)
    kinds = ("identity", "transposition", "3-cycle")
    with Pool(a.workers) as pool:
        parts = pool.map(survey_job, jobs, chunksize=1)
        res["clusters"] = pool.map(cluster_job, [(k, r, 7) for k in kinds for r in radii], 1)
        rows = pool.map(mesh_job, mesh_curves(), chunksize=2)
    surveys = {}
    for d, g, _ in plan:
        s = np.concatenate([p for p, j in zip(parts, jobs) if j[:2] == (d, g)])
        surveys[f"d{d}_g{g}"] = s
        res[f"survey_d{d}_g{g}"] = r = dict(count=len(s), mean_B=float(s[:, 0].mean()))
        for i, name in enumerate(("B", "N", "N_opt")):
            r[f"min_{name}"] = float(s[:, i].min())
            r[f"frac_{name}"] = float((s[:, i] >= 1).mean())
    np.savez_compressed(OUT / "surveys.npz", **{k: v.astype(np.float32)
                                                for k, v in surveys.items()})
    sph = json.load(open(ROOT / "results/real_gonal_systole/calib_L3.json"))
    for r in rows:
        r["R_lo"], r["R_hi"] = r["R_lo"] / sph["ub"], r["R_hi"] / sph["lb"]
    res["mesh_crosscheck"] = rows
    json.dump(res, open(OUT / "results.json", "w"), indent=1)
    for k, v in res.items():
        if k not in ("averages", "mesh_crosscheck", "clusters"):
            print(k, v)
    for kind, r, mean, low in res["clusters"]:
        print(kind, r, [round(v, 3) for v in mean + low])
    for key in ("B", "N", "N_opt"):
        print(len(rows), f"curves; min R_hi - {key} =", min(r["R_hi"] - r[key] for r in rows))


if __name__ == "__main__":
    main()
