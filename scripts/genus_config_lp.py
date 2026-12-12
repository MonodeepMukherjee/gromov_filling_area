"""Genus-aware configuration LP for filling-area lower bounds.

Setting.  M is an oriented filling of S^1 = R/2piZ, f_i = d_M(., p_i) for the N
equally spaced boundary points p_i = 2 pi i / N.  For circulant weights e_d
(d = 1..N/2-1) put  omega = sum_d e_d sum_i df_i ^ df_{i+d}  (indices mod N).
  Stokes:     int_M omega = N sum_d e_d A(2 pi d / N),  A(s) = 2 s (pi - s) on [0, pi].
  Pointwise:  omega = V(theta_x; e) dA,  V = sum_d e_d sum_i sin(th_{i+d} - th_i),
              theta_x(i) = angle of grad f_i(x)  (unit vectors a.e.).
So Area(M) >= int omega / sup_{theta in K} V for any class K holding every theta_x.

Which configurations occur.  At a.e. x, minimizing paths from x to boundary points
with different directions meet only at x (if they met, f_p would have two initial
directions at x, contradicting differentiability).  Together with dM they form a
ribbon graph inside M, so the cyclic order sigma of the directions has ribbon genus
<= genus(M):
    K_g = { theta : theta non-decreasing along some sigma of genus <= g, one turn }.

Genus 0.  sigma is the boundary order, so the nearest-neighbour form gives
    sum_i sin(th_{i+1} - th_i) <= N sin(2 pi / N)      (Jensen on the gaps),
hence Area >= A(2pi/N) / sin(2pi/N) -> A'(0) = 2 pi.  A sharp genus-0 proof; this
monotonicity is, as far as I know, the mechanism of S. Ivanov's 2-disc arguments.
For genus >= 1 sigma can swap blocks of the boundary and that form fails.

The LP maximises int omega subject to V <= 1 on a growing cut set drawn from K_g
(one-sided, since M is oriented).  Its value is an UPPER bound on what any weights
on these N points can certify against K_g: the cut set is a subset of the class.
For g >= 1 the cuts use block-swap permutations, still a subset of K_g.  The
"certified" column divides by a multistart estimate of sup V: not rigorous.

Usage:  python3 scripts/genus_config_lp.py --genus 0 --N 8 16 32
        python3 scripts/genus_config_lp.py --genus any --N 8   (reproduces B_N)
"""

import argparse
import time

import numpy as np
from scipy.optimize import linprog, minimize

TWO_PI = 2 * np.pi
CLZ = 14 * 1.2020569031595942 / np.pi


def area_pair(s):
    """A(s) = oint f_0 df_s for the round boundary (odd, 2pi-periodic)."""
    s = np.mod(s, TWO_PI)
    return np.where(s <= np.pi, 2 * s * (np.pi - s), -2 * (TWO_PI - s) * (s - np.pi))


def ribbon_genus(sigma):
    """Genus of (star x -> z_i) + boundary cycle when the directions at x run in
    ccw order sigma.  Darts: i: x->z_i, N+i: z_i->x, 2N+i: z_i->z_{i+1},
    3N+i: z_{i+1}->z_i.  Faces are the cycles of rho o alpha."""
    N = len(sigma)
    i = np.arange(N)
    alpha = np.concatenate([i + N, i, i + 3 * N, i + 2 * N])
    rho = np.empty(4 * N, dtype=int)
    rho[sigma] = np.roll(sigma, -1)
    rho[2 * N + i] = N + i
    rho[N + i] = 3 * N + (i - 1) % N
    rho[3 * N + (i - 1) % N] = 2 * N + i
    phi = rho[alpha]
    seen = np.zeros(4 * N, dtype=bool)
    faces = 0
    for start in range(4 * N):
        if seen[start]:
            continue
        faces += 1
        d = start
        while not seen[d]:
            seen[d] = True
            d = phi[d]
    two_g = 2 - (N + 1) + 2 * N - faces
    assert two_g >= 0 and two_g % 2 == 0
    return two_g // 2


def sample_sigma(genus, N, rng):
    """Random direction order from the class: identity (planar) or a block swap."""
    ident = np.arange(N)
    if genus is None:
        return rng.permutation(N)
    if genus == 0 or rng.random() < 0.15:
        return ident
    kmax = min(N, 2 * genus + 2)
    for _ in range(200):
        k = int(rng.integers(3, kmax + 1))
        cuts = np.sort(rng.choice(np.arange(1, N), k - 1, replace=False))
        blocks = np.split(ident, cuts)
        order = np.concatenate([[0], 1 + rng.permutation(k - 1)])
        sigma = np.concatenate([blocks[j] for j in order])
        if ribbon_genus(sigma) <= genus:
            return sigma
    return ident


class Problem:
    def __init__(self, N, genus):
        self.N, self.genus = N, genus
        self.D = N // 2 - 1
        d = np.arange(1, self.D + 1)
        self.idx = (np.arange(N)[None, :] + d[:, None]) % N
        self.obj = N * area_pair(TWO_PI * d / N)

    def features(self, th):
        return np.sin(th[self.idx] - th[None, :]).sum(1)

    def value_grad(self, th, e):
        diff = th[self.idx] - th[None, :]
        val = float((e[:, None] * np.sin(diff)).sum())
        cs = e[:, None] * np.cos(diff)
        grad = -cs.sum(0) + np.bincount(self.idx.ravel(), cs.ravel(), self.N)
        return val, grad

    def theta(self, sigma, g):
        th = np.empty(self.N)
        th[sigma] = np.concatenate(([0.0], np.cumsum(g[:-1])))
        return th

    def ascend(self, sigma, e, g0):
        """Maximise V over the gap simplex along the direction order sigma."""
        N = self.N

        def negf(g):
            v, gr = self.value_grad(self.theta(sigma, g), e)
            suf = np.cumsum(gr[sigma][::-1])[::-1]
            dg = np.zeros(N)
            dg[:-1] = suf[1:]
            return -v, -dg

        cons = {"type": "eq", "fun": lambda g: g.sum() - TWO_PI,
                "jac": lambda g: np.ones(N)}
        r = minimize(negf, g0, jac=True, method="SLSQP", bounds=[(0, TWO_PI)] * N,
                     constraints=[cons], options={"maxiter": 400, "ftol": 1e-12})
        g = np.clip(r.x, 0, None)
        g *= TWO_PI / g.sum()
        th = self.theta(sigma, g)
        return self.value_grad(th, e)[0], th, sigma, g

    def random_start(self, rng):
        sigma = sample_sigma(self.genus, self.N, rng)
        conc = rng.choice([0.2, 0.5, 1.0, 3.0])
        return sigma, TWO_PI * rng.dirichlet(np.full(self.N, conc))

    def oracle(self, e, pool, rng, n_random):
        starts = list(pool[-25:]) + [self.random_start(rng) for _ in range(n_random)]
        best = (-np.inf, None, None, None)
        for sigma, g0 in starts:
            cand = self.ascend(sigma, e, g0)
            if cand[0] > best[0]:
                best = cand
        return best


def solve(N, genus, iters, n_random, seed, box=50.0):
    rng = np.random.default_rng(seed)
    P = Problem(N, genus)
    pool, cuts = [], []
    lin = np.full(N, TWO_PI / N)
    pool.append((np.arange(N), lin))
    cuts.append(P.features(P.theta(np.arange(N), lin)))
    for _ in range(3 * N):
        sigma, g = P.random_start(rng)
        cuts.append(P.features(P.theta(sigma, g)))
    if genus is None:  # wrapped modes theta_i = k p_i, the extremals of the free class
        for k in range(1, N, 2):
            cuts.append(P.features(k * TWO_PI * np.arange(N) / N))
    it = 0
    for it in range(iters):
        res = linprog(-P.obj, A_ub=np.array(cuts), b_ub=np.ones(len(cuts)),
                      bounds=[(-box, box)] * P.D, method="highs")
        e, lp = res.x, -res.fun
        v, th, sigma, g = P.oracle(e, pool, rng, n_random)
        if v <= 1 + 1e-7:
            v, th, sigma, g = P.oracle(e, pool, rng, 4 * n_random)
            if v <= 1 + 1e-7:
                break
        cuts.append(P.features(th))
        pool.append((sigma, g))
    C = max(1.0, P.oracle(e, pool, rng, 8 * n_random)[0])
    hit_box = bool(np.max(np.abs(e)) > 0.99 * box)
    return lp, float(P.obj @ e) / C, it + 1, hit_box


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--genus", default="0", help="0, 1, 2, ... or 'any'")
    ap.add_argument("--N", type=int, nargs="+", default=[8, 16])
    ap.add_argument("--iters", type=int, default=400)
    ap.add_argument("--random", type=int, default=12, help="random starts per oracle")
    ap.add_argument("--seed", type=int, default=0)
    args = ap.parse_args()
    genus = None if args.genus == "any" else int(args.genus)

    assert ribbon_genus(np.arange(12)) == 0
    acb = np.concatenate([np.arange(0, 4), np.arange(8, 12), np.arange(4, 8)])
    assert ribbon_genus(acb) == 1

    print(f"class genus={args.genus}   2pi = {TWO_PI:.5f}   14 zeta(3)/pi = {CLZ:.5f}")
    for N in args.N:
        t0 = time.time()
        lp, cert, its, hit = solve(N, genus, args.iters, args.random, args.seed)
        line = (f"N={N:3d}  LP upper {lp:.5f}  certified est {cert:.5f}"
                f"  iters {its:3d}  {time.time() - t0:6.1f}s")
        if genus == 0:
            s = TWO_PI / N
            line += f"  nearest-nbr rigorous {area_pair(s) / np.sin(s):.5f}"
        if hit:
            line += "  [weights hit box: LP value unreliable]"
        print(line, flush=True)


if __name__ == "__main__":
    main()
