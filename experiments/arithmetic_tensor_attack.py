#!/usr/bin/env python3
"""Arithmetic tensor attack: cyclic-invariant closed polynomial 2-forms on Q^n.

Anchors s_j = pi j/n give f_j(x) = (d(x,s_j) - d(x,s_j+pi))/2, each 1-Lipschitz on a filling M.
A polynomial 1-form L = sum P_j df_j of degree d modulo exact forms is a tensor in the Schur
module S_(d,1)(Q^n).  Stokes on an ORIENTED filling of any genus gives
        Area(M) >= (loop integral of L over the rim) / comass(dL),
comass = sup over f in K, |g_i| <= 1 of sum_{i<j} W_ij(f) g_i x g_j,  W_ij = d_i P_j - d_j P_i.
Averaging over the order-4n dihedral symmetry loses nothing, so only invariants are needed.

    cyclotomic      degree 1 exactly: closed form, Galois conjugates, minimal polynomials
    schur N D       best invariant form of degrees 1,3..D for n = N (cutting planes), then a
                    Bernstein branch-and-bound upper bound on its comass (n <= 4)
Run under scripts/memguard.py.  Results: benchmarks/arithmetic_tensor_*.json
"""
import argparse, itertools, json, math, sys, time
from pathlib import Path
import numpy as np

OUT = Path(__file__).resolve().parents[1] / "benchmarks"


def save(name, data):
    (OUT / f"arithmetic_tensor_{name}.json").write_text(json.dumps(data, indent=1))


# ------------------------------------------------------------------ degree 1, exact
def cyclotomic():
    """B_n/pi^2 = (2/n^3) sum_{k odd < n} cot csc^2(pi k/2n), an element of Q(zeta_4n).
    sigma_a sends u_k = cot csc^2(pi k/2n) to chi_4(a) u_{ak}."""
    import sympy as sp
    from mpmath import mp, mpf, pi, cot, csc, zeta, nint
    from scipy.optimize import linprog
    mp.dps = 120
    x, rows = sp.symbols("x"), []
    lim = 14 * zeta(3) / pi
    for n in range(2, 25):
        u = lambda k: cot(pi * k / (2 * n)) * csc(pi * k / (2 * n)) ** 2
        ks = range(1, n, 2)
        conj = [(1 if a % 4 == 1 else -1) * sum(u(a * k) for k in ks) * 2 / mpf(n) ** 3
                for a in range(1, 4 * n) if math.gcd(a, 4 * n) == 1]
        distinct = []
        for c in conj:
            if all(abs(c - e) > mpf(10) ** -60 for e in distinct):
                distinct.append(c)
        # n^3/2 * value is a sum of cot csc^2; scaling by 2^j n^3 clears denominators
        coeffs = [mpf(1)]
        for c in distinct:
            coeffs = [p - c * q for p, q in zip(coeffs + [0], [0] + coeffs)]
        poly, err = [], mpf(0)
        for i, c in enumerate(coeffs):
            s = mpf(4 * n ** 3) ** i
            err = max(err, abs(c * s - nint(c * s)))
            poly.append(sp.Rational(int(nint(c * s)), (4 * n ** 3) ** i))
        P = sp.Poly(poly, x)
        B = pi ** 2 * conj[0]
        # independent check: LP in the weights with the winding planes as constraints
        l = np.arange(1, n)
        S = np.array([[math.sin(math.pi * k * j / n) for j in l] for k in ks])
        lp = linprog(-2 * math.pi ** 2 * l * (n - l) / n ** 2, A_ub=np.r_[S, -S],
                     b_ub=np.ones(2 * len(S)), A_eq=np.eye(n - 1) - np.eye(n - 1)[::-1],
                     b_eq=np.zeros(n - 1), bounds=(None, None))
        rows.append(dict(n=n, bound=float(B), lp=-lp.fun, gap_to_limit=float(lim - B),
                         degree=len(distinct), irreducible=bool(P.is_irreducible),
                         rounding_error=float(err), minpoly=str(P.as_expr()),
                         conjugates=[float(c * pi ** 2) for c in distinct]))
        print(n, float(B), -lp.fun, len(distinct), P.is_irreducible, float(err), flush=True)
    save("cyclotomic", dict(limit=float(lim), two_pi=2 * math.pi, rows=rows))


# ------------------------------------------------------------------ invariant tensors
class Forms:
    """Invariant forms; f is rescaled so that the rim has f in [-1, 1] (unit pi/2)."""

    def __init__(s, n, D):
        s.n, s.D = n, D
        s.pairs = list(itertools.combinations(range(n), 2))
        seen, s.basis = set(), []
        for d in range(1, D + 1, 2):
            for al in itertools.product(range(d + 1), repeat=n):
                if sum(al) != d:
                    continue
                for j in range(n):
                    if (al, j) in seen:
                        continue
                    form = {}
                    for refl in (0, 1):
                        a, i, sg = (al[::-1], n - 1 - j, -1) if refl else (al, j, 1)
                        for _ in range(2 * n):
                            form[a, i] = form.get((a, i), 0) + sg
                            # f_i -> f_{i+1}, f_n -> -f_1
                            sg *= (-1) ** (a[-1] + (i == n - 1))
                            a, i = (a[-1],) + a[:-1], (i + 1) % n
                    seen |= set(form)
                    form = {k: v for k, v in form.items() if v}
                    if form:
                        s.basis.append(form)
        # W_p = sum over monomials: table (basis, pair, monomial)
        mons, ent = {}, []
        for b, form in enumerate(s.basis):
            for (a, j), v in form.items():
                for i in range(n):
                    if i != j and a[i]:
                        m = a[:i] + (a[i] - 1,) + a[i + 1:]
                        p, sg = (s.pairs.index((i, j)), 1) if i < j else (s.pairs.index((j, i)), -1)
                        ent.append((b, p, mons.setdefault(m, len(mons)), sg * v * a[i]))
        s.mons = np.array(list(mons))
        T = np.zeros((len(s.basis), len(s.pairs), len(mons)))
        for b, p, m, v in ent:
            T[b, p, m] += v
        flux = np.array([s.flux(f) for f in s.basis])
        # drop exact forms: keep a row basis of T (they have zero flux as well)
        import scipy.linalg as la
        _, R, piv = la.qr(T.reshape(len(T), -1).T, pivoting=True, mode="economic")
        r = int((abs(np.diag(R)) > 1e-9 * abs(R[0, 0])).sum())
        keep = np.sort(piv[:r])
        flux *= np.pi ** 2 / 4            # back to area units
        s.T, s.V, s.basis = T[keep], flux[keep], [s.basis[k] for k in keep]

    def rim(s, t):
        d = (t[:, None] - np.pi * np.arange(s.n) / s.n) % (2 * np.pi)
        return 1 - np.minimum(d, 2 * np.pi - d) * 2 / np.pi

    def flux(s, form):
        x, w = np.polynomial.legendre.leggauss(s.D + 2)
        h, tot = np.pi / s.n, 0.0
        for c in range(2 * s.n):
            f = s.rim((c + (x + 1) / 2) * h)
            df = (s.rim(np.array([(c + .75) * h])) - s.rim(np.array([(c + .25) * h])))[0] * 2
            for (a, j), v in form.items():
                tot += v * df[j] * (w / 2 * np.prod(f ** np.array(a), axis=1)).sum()
        return tot

    def W(s, c, f):
        """pair components at points f (..., n)"""
        mon = np.ones(f.shape[:-1] + (len(s.mons),))
        for i in range(s.n):
            mon *= (f[..., i, None] ** np.arange(s.D))[..., s.mons[:, i]]
        return mon @ np.tensordot(c, s.T, 1).T if c is not None else mon

    def halfspaces(s):
        A, b = [], []
        for i in range(s.n):
            e = np.eye(s.n)[i]
            A += [e, -e]; b += [1, 1]
        for i, j in s.pairs:
            e, g = np.eye(s.n)[i], np.eye(s.n)[j]
            l = 2 * (j - i) / s.n
            A += [e - g, g - e, e + g, -e - g]; b += [l, l, 2 - l, 2 - l]
        return np.array(A), np.array(b)

    def sample(s, m, rng):
        """points of K: hit-and-run from rim/hemisphere points"""
        A, b = s.halfspaces()
        t, r = rng.uniform(0, 2 * np.pi, m), rng.uniform(0, 1, m)
        an = np.pi * np.arange(s.n) / s.n
        hemi = np.arcsin(r[:, None] * np.cos(t[:, None] - an)) * 2 / np.pi
        f = np.where(rng.random((m, 1)) < .3, s.rim(t), hemi) * .9999
        for _ in range(6):
            d = rng.normal(size=f.shape)
            q, sl = d @ A.T, b - f @ A.T
            hi = np.where(q > 1e-12, sl / np.where(q > 1e-12, q, 1), np.inf).min(1)
            lo = np.where(q < -1e-12, sl / np.where(q < -1e-12, q, -1), -np.inf).max(1)
            g = f + (lo + (hi - lo) * rng.random(m))[:, None] * d
            f = np.where(rng.random((m, 1)) < .6, g, f)
        return f


def herm(W, n, pairs):
    H = np.zeros(W.shape[:-1] + (n, n), complex)
    for p, (i, j) in enumerate(pairs):
        H[..., i, j], H[..., j, i] = -1j * W[..., p], 1j * W[..., p]
    return H


def phases(W, n, pairs, u=None, it=40, rng=None):
    """lower bound for the pointwise comass, by block ascent over unit vectors"""
    H = herm(W, n, pairs)
    if u is None:
        u = np.linalg.eigh(H)[1][..., -1]
        u = u + 1e-9
        u /= abs(u)
    for _ in range(it):
        for i in range(n):
            v = (H[..., i, :] * u).sum(-1)
            a = abs(v)
            u[..., i] = np.where(a > 1e-14, v / np.where(a > 1e-14, a, 1), u[..., i])
    Hu = (H @ u[..., None])[..., 0]
    return (u.conj() * Hu).real.sum(-1) / 2, u, H, Hu


def upper(W, n, pairs, it=40):
    """dual upper bound: diag(d) - H + s I >= 0 gives comass <= (sum d + n s)/2"""
    val, u, H, Hu = phases(W, n, pairs, it=it)
    d = (u.conj() * Hu).real
    M = -H
    M[..., range(n), range(n)] += d
    s = np.maximum(0, -np.linalg.eigvalsh(M)[..., 0])
    return (d.sum(-1) + n * s) / 2


def tighten(W, n, pairs, goal, steps=60):
    """min over d of lambda_max(D^-1/2 H D^-1/2) sum(d)/2, each value a valid upper bound"""
    H, best = herm(W, n, pairs), np.full(len(W), np.inf)
    d = np.full((len(W), n), 1 / n)
    live = np.arange(len(W))
    for k in range(steps):
        r = 1 / np.sqrt(d[live])
        lam, x = np.linalg.eigh(H[live] * r[:, :, None] * r[:, None, :])
        best[live] = np.minimum(best[live], lam[:, -1] / 2)
        e = d[live] * (abs(x[..., -1]) ** 2 / d[live] + 1e-6) ** (1 / (1 + .2 * k))
        d[live] = np.maximum(e / e.sum(1, keepdims=True), 1e-5)
        d[live] /= d[live].sum(1, keepdims=True)
        live = live[best[live] > goal]
        if not len(live):
            break
    return best


def grid_upper4(W, goal):
    """n = 4: u_1 = 1, u_2 and u_3 on a grid of G phases, u_4 optimal.  Moving the maximiser to
    the grid (shift <= e = pi/G, zero first-order term) loses at most
    e^2/2 (|W12| + |W13| + 4|W23| + |W24| + |W34|), which is added back."""
    out = np.full(len(W), np.inf)
    live = np.arange(len(W))
    for G in (16, 64):
        z = np.exp(2j * np.pi * np.arange(G) / G)
        u2, u3 = (a.ravel() for a in np.meshgrid(z, z))
        M = np.stack([u2.imag, u3.imag, (u2.conj() * u3).imag], 1)
        for part in np.array_split(live, max(1, len(live) * G * G // 1000000)):
            w = W[part]                                  # pairs 12 13 14 23 24 34
            val = w[:, [0, 1, 3]] @ M.T
            val += abs(w[:, 2, None] + w[:, 4, None] * u2 + w[:, 5, None] * u3)
            loss = (np.pi / G) ** 2 / 2 * (abs(w) @ np.array([1, 1, 0, 4, 1, 1]))
            out[part] = val.max(1) + loss
        live = live[out[live] > goal]
    return out


def search(F, c, rng, m, rounds):
    """largest comass found: random start, then contraction moves that stay in K"""
    f = F.sample(m, rng)
    v, u, _, _ = phases(F.W(c, f), F.n, F.pairs, it=6)
    k = np.argsort(-v)[:m // 8]
    f, v, u = f[k], v[k], u[k]
    eps = .3

    def restart():                        # the phase ascent has local maxima
        for _ in range(8):
            z = np.exp(2j * np.pi * rng.random(u.shape))
            w, z, _, _ = phases(F.W(c, f), F.n, F.pairs, u=z, it=8)
            b = w > v
            v[b], u[b] = w[b], z[b]
    restart()
    for _ in range(rounds):
        g = f + eps * rng.random((len(f), 1)) * (F.sample(len(f), rng) - f)
        w, z, _, _ = phases(F.W(c, g), F.n, F.pairs, it=4)
        b = w > v
        f[b], v[b], u[b] = g[b], w[b], z[b]
        eps *= .93
    restart()
    return f, v, u


def optimise(F, budget, seed=0):
    from scipy.optimize import linprog
    rng, t0, rows = np.random.default_rng(seed), time.time(), []

    def add(f, u):
        mon = F.W(None, f)
        comp = np.stack([(u[:, i].conj() * u[:, j]).imag for i, j in F.pairs], 1)
        rows.append(np.einsum("bpm,xp,xm->xb", F.T, comp, mon, optimize=True))

    f = F.sample(600, rng)
    for k in range(1, 2 * F.n, 2):        # winding planes
        add(f, np.exp(1j * np.pi * k * np.arange(F.n) / F.n)[None].repeat(len(f), 0))
    best, hist = (0, None), []
    while time.time() - t0 < budget:
        A = np.concatenate(rows)
        r = linprog(-F.V, A_ub=A, b_ub=np.ones(len(A)), bounds=(-300, 300), method="highs")
        c = r.x
        f, v, u = search(F, c, rng, 4000, 30)
        hist.append((-r.fun, -r.fun / v.max()))
        if hist[-1][1] > best[0]:
            best = (hist[-1][1], c)
        if v.max() < 1 + 2e-5:
            break
        k = np.argsort(-v)[:250]
        add(f[k], u[k])
        if len(rows) > 12:                # keep only near-active old cuts
            A = np.concatenate(rows)
            rows[:] = [A[A @ c > .9]]
    return best[1], hist


def certify(F, c, target, budget):
    """Bernstein branch and bound: on a box W lies in the hull of its control values and the
    comass is convex.  Returns a verified upper bound (floating point, no exact arithmetic)."""
    n, q, t0 = F.n, F.D, time.time()      # per-variable degree of W is <= D-1
    nodes = np.linspace(0, 1, q) if q > 1 else np.array([.5])
    B = np.array([[math.comb(q - 1, k) * x ** k * (1 - x) ** (q - 1 - k) for k in range(q)]
                  for x in nodes])
    Bi = np.linalg.inv(B)
    grid = np.array(list(itertools.product(nodes, repeat=n)))
    A, b = F.halfspaces()
    for i in range(1, n):                 # fundamental domain f_1 >= |f_i| of the cyclic action
        e = np.eye(n)
        A = np.vstack([A, e[i] - e[0], -e[i] - e[0]])
        b = np.r_[b, 0, 0]
    k = 4
    ax = (np.arange(k) * 2 + 1) / k - 1
    todo = np.array(list(itertools.product(ax, repeat=n)))
    h, done, count = 1 / k, 0.0, 0
    while len(todo):
        todo = todo[(todo @ A.T - h * abs(A).sum(1) <= b + 1e-12).all(1)]
        nxt = []
        for chunk in np.array_split(todo, max(1, len(todo) * q ** n // 60000)):
            W = F.W(c, chunk[:, None] + h * (2 * grid - 1)[None])
            W = W.reshape((len(chunk),) + (q,) * n + (-1,))
            for a in range(n):
                W = np.moveaxis(np.tensordot(Bi, W, (1, a + 1)), 0, a + 1)
            W = W.reshape(len(chunk), -1, W.shape[-1])
            flat = W.reshape(-1, W.shape[-1])
            ub = upper(flat, n, F.pairs, it=12)
            # a box is hopeless if some control value has comass above the target
            bad = np.flatnonzero(ub > target)
            if len(bad):
                low = phases(flat[bad], n, F.pairs, it=12)[0]
                dead = np.zeros(len(chunk), bool)
                dead[bad[low > target] // (q ** n)] = True
                bad = bad[~dead[bad // q ** n]]
                ub[bad] = np.minimum(ub[bad], grid_upper4(flat[bad], target) if n == 4
                                     else tighten(flat[bad], n, F.pairs, target))
            ub = ub.reshape(len(chunk), -1).max(1)
            count += len(chunk)
            ok = ub <= target
            done = max(done, ub[ok].max(initial=0))
            nxt.append((chunk[~ok], ub[~ok]))
        rest, ubs = (np.concatenate([x[i] for x in nxt]) for i in (0, 1))
        print("   boxes", len(todo), "open", len(rest), "max", ubs.max(initial=done), flush=True)
        if len(rest) == 0:
            return done, count, True
        if time.time() - t0 > budget or len(rest) * 2 ** n > 3e6:
            return float(ubs.max()), count, False
        h /= 2
        todo = (rest[:, None] + h * np.array(list(itertools.product((-1, 1), repeat=n)))).reshape(-1, n)
    return done, count, True


def hemisphere_check(F, c, N=900):
    """integral of dL over the round hemisphere; Stokes says it equals the rim integral"""
    r = (np.arange(N) + .5) / N * np.pi / 2
    t = (np.arange(2 * N) + .5) / N * np.pi
    tot, an = 0.0, np.pi * np.arange(F.n) / F.n
    for x in r:
        q = t[:, None] - an
        z = np.sin(x) * np.cos(q)
        f, g = np.arcsin(z) * 2 / np.pi, 1 / np.sqrt(1 - z * z)
        fr, ft = np.cos(x) * np.cos(q) * g, -np.sin(x) * np.sin(q) * g
        w = F.W(c, f)
        tot += sum((w[:, p] * (fr[:, i] * ft[:, j] - fr[:, j] * ft[:, i])).sum()
                   for p, (i, j) in enumerate(F.pairs))
    return float(tot * (np.pi / 2 / N) * (np.pi / N))


def schur(n, D, budget, cert):
    F = Forms(n, D)
    c, hist = optimise(F, budget)
    f, v, _ = search(F, c, np.random.default_rng(99), 40000, 60)
    V = float(F.V @ c)
    res = dict(n=n, D=D, invariants=len(F.T), lp_upper=min(h[0] for h in hist),
               rate=V / v.max(), rounds=len(hist), history=hist, coefficients=c.tolist(),
               basis=[[[list(a), j, x] for (a, j), x in b.items()] for b in F.basis])
    print({k: res[k] for k in ("n", "D", "invariants", "lp_upper", "rate", "rounds")}, flush=True)
    res["hemisphere"] = hemisphere_check(F, c)
    print("  hemisphere integral / flux", res["hemisphere"] / V, flush=True)
    if cert:
        for tol in ((.01, .003) if n == 3 else (.02,)):
            C, boxes, closed = certify(F, c, v.max() * (1 + tol), cert)
            if closed and V / C > res.get("verified", 0):
                res.update(verified=V / C, boxes=boxes, closed=closed)
        print("  verified", res.get("verified"), flush=True)
    save(f"schur_n{n}_d{D}", res)


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("cmd"); p.add_argument("n", type=int, nargs="?"); p.add_argument("D", type=int, nargs="?")
    p.add_argument("--budget", type=float, default=40); p.add_argument("--cert", type=float, default=0)
    a = p.parse_args()
    cyclotomic() if a.cmd == "cyclotomic" else schur(a.n, a.D, a.budget, a.cert)
