#!/usr/bin/env python3
"""Constrained area minimisation over shapes AND left-invariant metrics.

minimise  Area(V; l2, l3)  subject to  d_M(p, q) >= d_circle(p, q)  for boundary pairs.

Vertices are quaternions (normalised inside the objective, so gimbal lock never appears).  The
distance constraint is a quadratic penalty on the shortest paths of a Steiner graph; by the
envelope theorem the path is held fixed inside a gradient step and recomputed between rounds.
Inner solver: L-BFGS-B with exact JAX gradients.  The reported number is rho = A / (2 pi m^2)
after refinement, which charges for any constraint violation that is left.

    python3 scripts/memguard.py --max-gb 3 -- python3 scripts/euler_angles/optimize.py --shard 0/2
"""
import argparse
import json
import os
import time

os.environ.setdefault("XLA_FLAGS", "--xla_cpu_multi_thread_eigen=false")
import jax
import jax.numpy as jnp
import numpy as np
from scipy.optimize import minimize

from core import (R, RES, Steiner, TWO_PI, areas, arc, evaluate, normalize, save_json, surface,
                  topology)

jax.config.update("jax_enable_x64", True)
RJ = jnp.asarray(R)
LOG_BOX = np.log(3.)       # l2, l3 stay in [1/3, 3]


def _frame(c, e):
    return jnp.einsum("ni,mij,nj->nm", e, RJ, c)


def objective(x, V0, free, F, lam0, metric_free, dirich, sliver, cap, D, T, P, W, target, mu):
    nf = free.shape[0]
    V = V0.at[free].set(x[:4 * nf].reshape(-1, 4))
    V = V / jnp.linalg.norm(V, axis=1, keepdims=True)
    lam = jnp.where(metric_free, jnp.concatenate([jnp.ones(1), jnp.exp(x[4 * nf:])]), lam0)
    A = V[F]
    c = A.sum(1)
    c = c / jnp.linalg.norm(c, axis=1, keepdims=True)
    u, v = _frame(c, A[:, 1] - A[:, 0]) * lam, _frame(c, A[:, 2] - A[:, 0]) * lam
    uu, vv, uv = (u * u).sum(1), (v * v).sum(1), (u * v).sum(1)
    ta = .5 * jnp.sqrt(jnp.maximum(uu * vv - uv * uv, 0) + 1e-14)
    area = ta.sum()
    # Dirichlet energy of the triangles >= area: a small weight keeps the mesh healthy
    td = (uu + vv + (uu + vv - 2 * uv)) / (4 * np.sqrt(3))
    dir_ = td.sum()
    # slivers fool the shortest-path graph (see false_positive.py): charge for td / ta > 1.7
    thin = sliver * jnp.maximum(td - 1.7 * ta, 0).sum()
    # long chords undercut the sphere: keep every edge below 0.4
    e2 = jnp.stack([((A[:, i] - A[:, i - 1]) ** 2).sum(1) for i in range(3)])
    long_ = cap * (jnp.maximum(e2 - .16, 0) ** 2).sum()
    e = jnp.einsum("nc,nci->ni", D, A[T])
    s = jnp.sqrt((( _frame(c[T], e) * lam) ** 2).sum(1) + 1e-16) * W
    d = jax.ops.segment_sum(s, P, target.shape[0])
    gap = jnp.maximum(target - d, 0)
    return (1 - dirich) * area + dirich * dir_ + thin + long_ + mu * (gap ** 2).sum()


VG = jax.jit(jax.value_and_grad(objective))


def solve(V, F, rim, lam, free_metric=False, rounds=14, inner=60, constrained=True, k=2,
          snapshots=None, sliver=3., weak=False, first=0):
    """`weak` restores the first version of this solver, for false_positive.py only.

    Returns the best vertices, weights and the history of (area, worst d/arc)."""
    V = normalize(V)
    lam = np.asarray(lam, float)
    if not free_metric and lam.min() >= lam[0]:
        # metric >= round metric, so d_M >= d_circle for EVERY surface: nothing to constrain,
        # and handles may pinch through slivers without harm
        constrained, sliver = False, .02
    is_rim = np.zeros(len(V), bool)
    is_rim[rim] = True
    free = np.where(~is_rim)[0]
    S = Steiner(V, F, k)
    n = len(rim)
    src = np.arange(0, n, max(1, n // 24))
    tgt = arc(n)[np.ix_(src, src)] * (n / np.pi * np.sin(np.pi / n))   # polygon lengths
    pairs = [(i, j) for i in range(len(src)) for j in range(i) if tgt[i, j] > .4]
    keep, hist, best = [], [], (np.inf, V, lam)
    cap = 16384
    for it in range(first, first + rounds):
        d, pred = S.distances(V, lam, rim[src], pred=True)
        dd = d[:, rim[src]]
        bad = [(i, j) for i, j in pairs if dd[i, j] < tgt[i, j] * 1.03] if constrained else []
        paths = [(tgt[i, j], S.path_edges(pred[i], rim[src[i]], rim[src[j]])) for i, j in bad]
        keep = (keep + [paths])[-3:]
        ratio = min(1., min(dd[i, j] / tgt[i, j] for i, j in pairs))
        hist.append((float(areas(V, F, lam).sum()), float(ratio)))
        if snapshots is not None:
            snapshots.append((V.copy(), lam.copy()))
        allp = [p for ps in keep for p in ps]
        m = sum(len(p[1]) for p in allp)
        while m > cap or len(allp) > cap // 8:
            cap *= 2
        E, Pi, W = np.zeros(cap, int), np.zeros(cap, int), np.zeros(cap)
        t = np.full(cap // 8, -1.)
        if allp:
            E[:m] = np.concatenate([p[1] for p in allp])
            Pi[:m] = np.repeat(np.arange(len(allp)), [len(p[1]) for p in allp])
            W[:m] = 1
            t[:len(allp)] = [p[0] for p in allp]
        mu = (3. if weak else 10.) * 1.6 ** it
        dirich = max(.02 if constrained else .001, .2 * .7 ** it)
        if weak:
            dirich = max(.004, .08 * .7 ** it)
        moving = free_metric and (weak or it >= 3)
        args = [jnp.asarray(z) for z in (V, free, F, lam)] + [moving, dirich, sliver, 0. if weak else 50.] + [
            jnp.asarray(z) for z in (S.D[E], S.T[E], Pi, W, t)] + [mu]

        def fun(x):
            f, g = VG(jnp.asarray(x), *args)
            return float(f), np.asarray(g)

        x0 = np.concatenate([V[free].ravel(), np.log(lam[1:])])
        bnd = [(None, None)] * (4 * len(free)) + [(-LOG_BOX, LOG_BOX)] * 2
        r = minimize(fun, x0, jac=True, method="L-BFGS-B", bounds=bnd,
                     options=dict(maxiter=inner, maxcor=15))
        V = V.copy()
        V[free] = r.x[:-2].reshape(-1, 4)
        V = normalize(V)
        if moving:
            lam = np.r_[1., np.exp(r.x[-2:])]
        rho = evaluate(V, F, rim, lam, times=1, k=3, step=6)["rho"]
        if rho < best[0]:
            best = (rho, V, lam)
    # without the sliver penalty rho is not trustworthy, so return the last iterate instead
    return (V, lam, hist) if sliver < 1 else (best[1], best[2], hist)


METRICS = {"round": ((1, 1, 1), False), "stretched": ((1, 1.4, 1.2), False),
           "squashed-2": ((1, .7, 1), False), "squashed-23": ((1, .75, .75), False),
           "mixed": ((1, .6, 1.5), False), "free-a": ((1, .6, .8), True),
           "free-b": ((1, 1.5, .6), True)}
KINDS = ["disk", "handle1", "handle2", "handle3", "torus1", "torus2", "klein", "crosscap"]


def run(kind, metric, n=12):
    lam, fm = METRICS[metric]
    t0 = time.time()
    V, F, rim = surface(kind, n)
    if metric != "round":                 # break the symmetry of the start
        rng = np.random.default_rng(KINDS.index(kind))
        inner = np.setdiff1d(np.arange(len(V)), rim)
        a, b = rng.normal(size=(2, 4))
        V[inner] = normalize(V[inner] + .12 * np.sin(2 * V[inner] @ a)[:, None] * b)
    top = topology(F, rim)
    start = evaluate(V, F, rim, lam, times=1)
    V, lam, hist = solve(V, F, rim, lam, fm)
    fine = evaluate(V, F, rim, lam, times=2, k=5)
    out = dict(kind=kind, metric=metric, **top, lam=[float(x) for x in lam], start=start,
               final=fine, coarse=evaluate(V, F, rim, lam, times=2, k=2), history=hist, seconds=time.time() - t0)
    np.savez_compressed(os.path.join(RES, "meshes", f"{kind}_{metric}.npz"),
                        V=V.astype(np.float32), F=F.astype(np.int32), rim=rim, lam=lam)
    print(f"{kind:9s}{metric:12s} lam={np.round(lam, 3)} rho {start['rho']:.4f} -> "
          f"{fine['rho']:.5f} (k=2: {out['coarse']['rho']:.5f})  A/2pi={out['final']['area'] / TWO_PI:.5f} "
          f"m={out['final']['m']:.4f}  {out['seconds']:.0f}s", flush=True)
    return out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--shard", default="0/1")
    ap.add_argument("--only", default="")
    ap.add_argument("--merge", type=int, default=0, help="join this many finished shards")
    a = ap.parse_args()
    if a.merge:
        out = []
        for i in range(a.merge):
            with open(os.path.join(RES, f"optimize_shard{i}.json")) as f:
                out += json.load(f)
        save_json("optimize", out)
        return
    i, m = map(int, a.shard.split("/"))
    os.makedirs(os.path.join(RES, "meshes"), exist_ok=True)
    # all topologies where the constraint is automatic, genus 0-3 where it is not
    jobs = [(k, q) for q in METRICS for k in KINDS if a.only in f"{k}_{q}_" and
            (q in ("round", "stretched") or k in KINDS[:4])]
    out = [run(*j) for j in jobs[i::m]]
    if not a.only:
        save_json(f"optimize_shard{i}", out)


if __name__ == "__main__":
    main()
