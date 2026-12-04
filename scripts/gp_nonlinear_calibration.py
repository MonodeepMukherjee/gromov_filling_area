"""Tree-based genetic programming for nonlinear Kuratowski 2-forms on the 212 certified meshes.

Search space (n = 16 boundary anchors b_0 .. b_{n-1}, Kuratowski coordinates x_i = d(., b_i)):

    omega(x) = sum_{i<j} f(x_i, x_j, delta(x), e_ij(x)) dx_i ^ dx_j,

    delta(x) = min_k x_k                                (depth),
    e_ij(x)  = (e_i + e_j) / 2,  e_k = x_k + x_{k+n/2} - pi   (pair antipodal excess),

with f an expression tree over {+, -, *, protected /, min, max, neg, sin, cos, exp, tanh, sq,
abs, gauss} and terminals {a = x_i, b = x_j, d = delta, e = e_ij, constants}. With
``--angle-terminals`` the pair constants s = sin(theta_j - theta_i), c = cos(theta_j - theta_i)
are added too. They are constant on each pair, so they keep closedness, and they let the trees
express rotation-equivariant circulant weights like the exact LP form of
``conjecture_discovery.py``.

Meshes: exactly the 12 certified extremal metrics + 200 strictly feasible perturbations of
``conjecture_discovery.py``, rebuilt from the same seeds by ``regenerate_meshes``. Each area is
checked against ``per_mesh`` of ``benchmarks/conjecture_discovery.json``. Per face: PL
gradients g_i of the Kuratowski coordinates (k = 16 Steiner distances) and
det(g_i, g_j); the form's coefficient is evaluated at the barycentric quadrature points of
each face (``--quad-level``; level 1 is the centroid).

    Phi(M) = s * sum_f A_f mean_q sum_{i<j} f(x_q) det(g_i, g_j)_f / C,

with the global orientation sign s chosen so the values are positive. C is the normalization
(``--normalize sampled``: the comass estimate on a fixed training set of states).

Comass. Coordinate gradients satisfy |g_i| <= 1 for 1-Lipschitz x_i, so (as in
``conjecture_discovery.comass_estimate``) the pointwise comass at a state x is
c(x) = max_phi sum_{i<j} W_ij(x) sin(phi_j - phi_i), i.e. tangent planes are phase vectors.
It is estimated from ``--planes`` random tangent planes per state, each refined by
``--ascent-steps`` gradient-ascent steps. That gives a LOWER estimate. The sound upper bound
(n/2) lambda_max(-i W(x)) is reported for the logged functionals.

Hard penalties (fitness = -1e3 - violation size) whenever
  * Phi(M) > Area(M) on any of the 212 meshes, or
  * the comass, normalized, exceeds 1 + ``--comass-tol`` on an independent validation set
    (fresh mesh states, jittered states, round-hemisphere profiles and fresh random planes).
Feasible fitness: min_M Phi(M) minus a small parsimony term.

Read the logged results with care:
  * Closedness. d(f dx_i ^ dx_j) = 0 if f depends only on (a, b, s, c). Then int_M omega is
    a boundary term (Stokes), the same for every filling, and a value > 14 zeta(3)/pi would
    be a candidate calibration (subject to the comass bound on the whole Kuratowski image,
    which sampling cannot certify). Trees that use d or e are NOT closed. For them int_M
    omega depends on M, and Phi(M) <= Area(M) on these 212 meshes says nothing about other
    fillings. Every constant <= min Area ~ 6.357 passes the area filter.
  * The PL gradients of the discrete Kuratowski map exceed 1 on much of the area (max 14.25,
    see conjecture_discovery.json checks). So comass <= 1 does not imply Phi <= Area on these
    meshes. The area check is empirical and is enforced separately.

Usage:  .venv/bin/python3 scripts/gp_nonlinear_calibration.py --generations 50
"""

from __future__ import annotations

import argparse
import json
import os
import sys
import time
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path

import numpy as np

SCRIPTS = Path(__file__).resolve().parent
sys.path.insert(0, str(SCRIPTS))
from conjecture_discovery import (  # noqa: E402
    FOURTEEN_ZETA3_OVER_PI, continuum_pair_invariants, kuratowski_matrix, pl_gradients)
from explore_genus2 import FillingProblem, build_mesh  # noqa: E402
from nonlinear_calibration_search import regenerate_meshes  # noqa: E402

TWO_PI = 2 * np.pi
PENALTY = 1e3
CLOSED_VARS = {"a", "b", "s", "c"}


# ---------------------------------------------------------------------------
# Mesh data
# ---------------------------------------------------------------------------


def sub_centroids(level: int) -> np.ndarray:
    """Barycentric centroids of the level^2 congruent sub-triangles (equal weights)."""
    L = level

    def P(i, j):
        return np.array([i / L, j / L, 1 - (i + j) / L])

    pts = []
    for i in range(L):
        for j in range(L - i):
            pts.append((P(i, j) + P(i + 1, j) + P(i, j + 1)) / 3)
            if i + j <= L - 2:
                pts.append((P(i + 1, j) + P(i, j + 1) + P(i + 1, j + 1)) / 3)
    return np.array(pts)


def mesh_job(args) -> dict:
    item, n_b, quad_level = args
    mesh = build_mesh(item["genus"], n_b=n_b)
    prob = FillingProblem(mesh)
    ell = np.asarray(item["lengths"], float)
    D = kuratowski_matrix(prob, ell)
    gx, gy, area_f = pl_gradients(mesh, ell, D)
    I_pair = (gx * area_f[:, None]).T @ gy - (gy * area_f[:, None]).T @ gx
    J0 = continuum_pair_invariants(n_b)
    sign = 1.0 if float((I_pair * J0).sum()) >= 0 else -1.0
    bary = sub_centroids(quad_level)
    q = len(bary)
    X = np.einsum("qk,fkn->fqn", bary, D[mesh.faces]).reshape(-1, n_b)
    fidx = np.repeat(np.arange(len(mesh.faces)), q)
    iu, ju = np.triu_indices(n_b, 1)
    det = gx[:, iu] * gy[:, ju] - gy[:, iu] * gx[:, ju]  # (F, P)
    DW = (sign * area_f / q)[fidx, None] * det[fidx]  # (Q, P): weight of f at each point
    return {"label": item["label"], "genus": int(item["genus"]), "area": float(area_f.sum()),
            "X": X, "DW": DW, "stokes_err": float(np.abs(sign * I_pair - J0).max()),
            "max_pl_grad": float(np.hypot(gx, gy).max())}


def load_meshes(args) -> dict:
    cache = Path(args.cache_dir) / f"gp_meshes_q{args.quad_level}.npz"
    if cache.exists() and not args.rebuild_cache:
        z = np.load(cache, allow_pickle=False)
        data = {k: z[k] for k in z.files}
        data["labels"] = json.loads(str(data["labels"]))
        print(f"loaded mesh cache {cache}", flush=True)
        return data
    t0 = time.time()
    items, n_b = regenerate_meshes(args.input, args.n_perturb, args.strict_tol, args.seed_meshes,
                                   args.workers)
    print(f"regenerated {len(items)} meshes ({time.time() - t0:.0f} s)", flush=True)
    jobs = [(it, n_b, args.quad_level) for it in items]
    with ProcessPoolExecutor(args.workers) as ex:
        res = list(ex.map(mesh_job, jobs, chunksize=4))
    print(f"features for {len(res)} meshes ({time.time() - t0:.0f} s)", flush=True)
    data = {
        "n_b": np.array(n_b),
        "X": np.concatenate([r["X"] for r in res]),
        "DW": np.concatenate([r["DW"] for r in res]),
        "mesh_id": np.concatenate([np.full(len(r["X"]), k, np.int32)
                                   for k, r in enumerate(res)]),
        "area": np.array([r["area"] for r in res]),
        "genus": np.array([r["genus"] for r in res]),
        "stokes_err": np.array([r["stokes_err"] for r in res]),
        "max_pl_grad": np.array([r["max_pl_grad"] for r in res]),
        "labels": json.dumps([r["label"] for r in res]),
    }
    cache.parent.mkdir(parents=True, exist_ok=True)
    np.savez(cache, **data)
    data["labels"] = json.loads(data["labels"])
    return data


def hemisphere_states(n: int, n_lat: int, n_lon: int) -> np.ndarray:
    """Kuratowski profiles of the round hemisphere (the conjectured extremal filling)."""
    th = TWO_PI * np.arange(n) / n
    beta = np.linspace(0, np.pi / 2, n_lat + 1)
    lon = TWO_PI * (np.arange(n_lon) + 0.5) / n_lon
    bb, ll = np.meshgrid(beta, lon, indexing="ij")
    c = np.sin(bb.ravel())[:, None] * np.cos(ll.ravel()[:, None] - th[None, :])
    return np.arccos(np.clip(c, -1, 1))


def state_set(X: np.ndarray, rng, n_mesh: int, n_jit: int, n_hemi: int, n: int,
              exclude=None) -> tuple[np.ndarray, np.ndarray]:
    pool = np.arange(len(X)) if exclude is None else np.setdiff1d(np.arange(len(X)), exclude)
    idx = rng.choice(pool, size=min(n_mesh, len(pool)), replace=False)
    jit = X[rng.choice(len(X), size=n_jit)]
    jit = np.maximum(jit + rng.normal(0, 0.05, jit.shape), 0.0)
    parts = [X[idx], jit]
    if n_hemi:
        H = hemisphere_states(n, 8, 24)
        parts.append(H[rng.choice(len(H), size=min(n_hemi, len(H)), replace=False)])
    return np.concatenate(parts), idx


def pair_env(X: np.ndarray, n: int, angle: bool) -> dict:
    iu, ju = np.triu_indices(n, 1)
    e = X + np.roll(X, -(n // 2), axis=1) - np.pi
    env = {"a": X[:, iu], "b": X[:, ju], "d": X.min(1, keepdims=True),
           "e": 0.5 * (e[:, iu] + e[:, ju])}
    if angle:
        th = TWO_PI * (ju - iu) / n
        env["s"] = np.sin(th)[None, :]
        env["c"] = np.cos(th)[None, :]
    env["_shape"] = (len(X), len(iu))
    return env


# ---------------------------------------------------------------------------
# Expression trees: ("v", name) | ("k", value) | (op, child[, child])
# ---------------------------------------------------------------------------


def pdiv(x, y):
    y = np.asarray(y, float)
    ok = np.abs(y) > 1e-6
    return np.where(ok, np.asarray(x) / np.where(ok, y, 1.0), 1.0)


BIN = {"add": np.add, "sub": np.subtract, "mul": np.multiply, "div": pdiv,
       "min": np.minimum, "max": np.maximum}
UN = {"neg": np.negative, "sin": np.sin, "cos": np.cos, "tanh": np.tanh, "abs": np.abs,
      "exp": lambda x: np.exp(np.clip(x, -50, 50)), "sq": lambda x: x * x,
      "gauss": lambda x: np.exp(-np.minimum(x * x, 700))}
INFIX = {"add": "+", "sub": "-", "mul": "*", "div": "/"}


def ev(t, env):
    op = t[0]
    if op == "v":
        return env[t[1]]
    if op == "k":
        return t[1]
    if op in UN:
        return UN[op](ev(t[1], env))
    return BIN[op](ev(t[1], env), ev(t[2], env))


def ev_full(t, env) -> np.ndarray:
    with np.errstate(all="ignore"):
        return np.broadcast_to(np.asarray(ev(t, env), float), env["_shape"])


def to_str(t) -> str:
    op = t[0]
    if op == "v":
        return t[1]
    if op == "k":
        return "pi" if t[1] == np.pi else f"{t[1]:.4g}"
    if op in UN:
        return f"{op}({to_str(t[1])})"
    if op in INFIX:
        return f"({to_str(t[1])} {INFIX[op]} {to_str(t[2])})"
    return f"{op}({to_str(t[1])}, {to_str(t[2])})"


def children(t):
    return t[1:] if t[0] in UN or t[0] in BIN else ()


def size(t) -> int:
    return 1 + sum(size(c) for c in children(t))


def depth(t) -> int:
    return 1 + max((depth(c) for c in children(t)), default=0)


def variables(t) -> set:
    if t[0] == "v":
        return {t[1]}
    return set().union(*[variables(c) for c in children(t)]) if children(t) else set()


def paths(t, p=()):
    yield p
    for k, c in enumerate(children(t)):
        yield from paths(c, p + (k,))


def get(t, p):
    for k in p:
        t = t[k + 1]
    return t


def put(t, p, sub):
    if not p:
        return sub
    lst = list(t)
    lst[p[0] + 1] = put(t[p[0] + 1], p[1:], sub)
    return tuple(lst)


class Gen:
    def __init__(self, rng, var_names, max_depth):
        self.rng, self.vars, self.max_depth = rng, list(var_names), max_depth
        self.bin, self.un = list(BIN), list(UN)

    def leaf(self):
        r = self.rng.random()
        if r < 0.65:
            return ("v", str(self.rng.choice(self.vars)))
        if r < 0.75:
            return ("k", float(self.rng.choice([np.pi, 1.0, 0.5, 2.0])))
        return ("k", round(float(self.rng.uniform(-2, 2)), 3))

    def tree(self, d, method="grow"):
        if d <= 1 or (method == "grow" and self.rng.random() < 0.3):
            return self.leaf()
        if self.rng.random() < 0.3:
            return (str(self.rng.choice(self.un)), self.tree(d - 1, method))
        return (str(self.rng.choice(self.bin)), self.tree(d - 1, method),
                self.tree(d - 1, method))

    def ramped(self, count):
        out = []
        for k in range(count):
            d = 2 + k % (self.max_depth - 1)
            out.append(self.tree(d, "full" if k % 2 else "grow"))
        return out

    def crossover(self, t1, t2):
        p1 = list(paths(t1))
        p2 = list(paths(t2))
        a = p1[self.rng.integers(len(p1))]
        b = p2[self.rng.integers(len(p2))]
        return put(t1, a, get(t2, b))

    def subtree_mutation(self, t):
        ps = list(paths(t))
        return put(t, ps[self.rng.integers(len(ps))], self.tree(int(self.rng.integers(1, 4))))

    def point_mutation(self, t):
        ps = list(paths(t))
        p = ps[self.rng.integers(len(ps))]
        node = get(t, p)
        if node[0] in BIN:
            new = (str(self.rng.choice(self.bin)),) + node[1:]
        elif node[0] in UN:
            new = (str(self.rng.choice(self.un)),) + node[1:]
        else:
            new = self.leaf()
        return put(t, p, new)

    def constant_mutation(self, t):
        if t[0] == "k":
            return ("k", round(t[1] + float(self.rng.normal(0, 0.2)) * max(1, abs(t[1])), 4))
        if t[0] == "v":
            return t
        return (t[0],) + tuple(self.constant_mutation(c) for c in children(t))


# ---------------------------------------------------------------------------
# Comass on random tangent planes
# ---------------------------------------------------------------------------


def antisym(F: np.ndarray, n: int) -> np.ndarray:
    iu, ju = np.triu_indices(n, 1)
    W = np.zeros((len(F), n, n))
    W[:, iu, ju] = F
    return W - W.transpose(0, 2, 1)


def comass_planes(W: np.ndarray, phi0: np.ndarray, steps: int) -> np.ndarray:
    """Per state: max over tangent planes of sum_{i<j} W_ij sin(phi_j - phi_i).

    phi0 (P, n) are random starting planes (phase vectors). Each is refined by gradient
    ascent: dF/dphi_j = sum_i W_ij cos(phi_j - phi_i). Lower estimate of the comass.
    """
    S = len(W)
    phi = np.broadcast_to(phi0, (S,) + phi0.shape).copy()
    eta = (0.5 / np.maximum(np.abs(W).sum(2).max(1), 1e-12))[:, None, None]
    for _ in range(steps):
        d = phi[..., None, :] - phi[..., :, None]
        phi += eta * np.einsum("sij,spij->spj", W, np.cos(d))
    d = phi[..., None, :] - phi[..., :, None]
    return 0.5 * np.einsum("sij,spij->sp", W, np.sin(d)).max(1)


def comass_spectral(W: np.ndarray) -> np.ndarray:
    """Sound upper bound (n/2) lambda_max(-i W) per state."""
    return 0.5 * W.shape[1] * np.linalg.eigvalsh(-1j * W)[:, -1]


# ---------------------------------------------------------------------------
# Fitness
# ---------------------------------------------------------------------------


class Evaluator:
    def __init__(self, data: dict, args, rng):
        self.args = args
        n = int(data["n_b"])
        self.n = n
        self.area = data["area"]
        self.mesh_id = data["mesh_id"]
        self.n_mesh = len(self.area)
        self.DW = data["DW"]
        self.env_mesh = pair_env(data["X"], n, args.angle_terminals)
        Xtr, idx = state_set(data["X"], rng, args.train_states, args.train_states // 4, 0, n)
        Xva, _ = state_set(data["X"], rng, args.val_states, args.val_states // 4,
                           args.val_states // 4, n, exclude=idx)
        self.env_tr = pair_env(Xtr, n, args.angle_terminals)
        self.env_va = pair_env(Xva, n, args.angle_terminals)
        self.phi_tr = rng.uniform(0, TWO_PI, (args.planes, n))
        self.phi_va = rng.uniform(0, TWO_PI, (args.planes, n))
        self.X_all = data["X"]
        self.cache: dict[str, dict] = {}

    def integrals(self, t) -> np.ndarray:
        f = ev_full(t, self.env_mesh)
        with np.errstate(all="ignore"):
            return np.bincount(self.mesh_id, weights=(f * self.DW).sum(1),
                               minlength=self.n_mesh)

    def comass(self, t, env, phi, steps) -> tuple[float, np.ndarray]:
        W = antisym(ev_full(t, env), self.n)
        if not np.isfinite(W).all():
            return np.inf, W
        return float(comass_planes(W, phi, steps).max()), W

    def __call__(self, t) -> dict:
        key = to_str(t)
        if key in self.cache:
            return self.cache[key]
        a = self.args
        r = {"expr": key, "size": size(t), "depth": depth(t),
             "closed": variables(t) <= CLOSED_VARS, "vars": sorted(variables(t))}
        I = self.integrals(t)
        c_tr, _ = self.comass(t, self.env_tr, self.phi_tr, a.ascent_steps)
        if not (np.isfinite(I).all() and np.isfinite(c_tr)) or c_tr <= 1e-9:
            r.update(fitness=-1e9, feasible=False, reason="non-finite or zero form")
            self.cache[key] = r
            return r
        scale = 1.0 / c_tr if a.normalize == "sampled" else 1.0
        sgn = 1.0 if I.sum() >= 0 else -1.0
        Phi = sgn * scale * I
        c_va, _ = self.comass(t, self.env_va, self.phi_va, a.ascent_steps)
        c_va *= scale
        c_tr_n = c_tr * scale
        area_excess = np.maximum(Phi - self.area * (1 + 1e-9), 0)
        n_area = int((area_excess > 0).sum())
        comass_excess = max(c_va - 1, c_tr_n - 1, 0.0) if np.isfinite(c_va) else np.inf
        comass_bad = comass_excess > a.comass_tol
        r.update(min_phi=float(Phi.min()), max_phi=float(Phi.max()),
                 worst_mesh=int(np.argmin(Phi)), max_phi_over_area=float((Phi / self.area).max()),
                 area_violations=n_area, comass_train=float(c_tr_n), comass_val=float(c_va),
                 scale=float(scale), sign=sgn)
        if n_area or comass_bad:
            v = float(area_excess.sum()) + (comass_excess if comass_bad else 0.0)
            why = ("Phi > Area " if n_area else "") + ("comass > 1" if comass_bad else "")
            r.update(fitness=-PENALTY - min(v, 1e6), feasible=False, reason=why.strip())
        else:
            r.update(fitness=float(Phi.min()) - a.parsimony * r["size"], feasible=True)
        self.cache[key] = r
        return r

    def dense_check(self, t, rng) -> dict:
        """Verification on many more states and planes, plus the sound spectral bound."""
        a = self.args
        X, _ = state_set(self.X_all, rng, a.dense_states, a.dense_states // 4, 0, self.n)
        H = hemisphere_states(self.n, 16, 48)
        out = {}
        I = self.integrals(t)
        sgn = 1.0 if I.sum() >= 0 else -1.0
        phi = rng.uniform(0, TWO_PI, (2 * a.planes, self.n))
        for name, S in (("mesh_and_jitter", X), ("hemisphere", H)):
            cs, sp = [], []
            for k in range(0, len(S), 512):
                W = antisym(ev_full(t, pair_env(S[k:k + 512], self.n, a.angle_terminals)),
                            self.n)
                cs.append(comass_planes(W, phi, 2 * a.ascent_steps))
                sp.append(comass_spectral(W))
            out[name] = {"states": int(len(S)), "comass_planes": float(np.concatenate(cs).max()),
                         "comass_spectral_upper": float(np.concatenate(sp).max())}
        c_lo = max(v["comass_planes"] for v in out.values())
        c_hi = max(v["comass_spectral_upper"] for v in out.values())
        raw = sgn * I
        return {"comass_dense": out, "comass_lower_estimate": c_lo, "comass_upper_bound": c_hi,
                "min_phi_dense_normalized": float(raw.min() / c_lo),
                "min_phi_spectral_normalized": float(raw.min() / c_hi),
                "phi_spread_over_meshes": float(np.ptp(raw) / max(abs(raw).mean(), 1e-300))}


# ---------------------------------------------------------------------------
# GP driver
# ---------------------------------------------------------------------------


def tournament(rng, pop, fits, k):
    idx = rng.integers(len(pop), size=k)
    return pop[int(idx[np.argmax(fits[idx])])]


def status_note(r: dict) -> str:
    if r["closed"]:
        return ("closed form (depends on x_i, x_j and pair constants only): int_M omega is a "
                "boundary term, the same for every filling up to quadrature. Comass <= 1 is "
                "only sampled (see bracket), so this is a candidate, not a certified bound.")
    return ("NOT closed (uses depth/excess): int_M omega depends on the filling. "
            "Phi(M) <= Area(M) on these 212 meshes is empirical and gives no lower bound "
            "for other fillings.")


def main():
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--input", default="benchmarks/extremal_discovery.json")
    ap.add_argument("--reference", default="benchmarks/conjecture_discovery.json")
    ap.add_argument("--n-perturb", type=int, default=200)
    ap.add_argument("--strict-tol", type=float, default=1e-10)
    ap.add_argument("--seed-meshes", type=int, default=2026)
    ap.add_argument("--quad-level", type=int, default=1)
    ap.add_argument("--cache-dir", default="benchmarks/.gp_cache")
    ap.add_argument("--rebuild-cache", action="store_true")
    ap.add_argument("--workers", type=int, default=min(os.cpu_count() or 1, 8))
    ap.add_argument("--generations", type=int, default=50)
    ap.add_argument("--pop", type=int, default=150)
    ap.add_argument("--tournament", type=int, default=5)
    ap.add_argument("--elite", type=int, default=4)
    ap.add_argument("--max-depth", type=int, default=6)
    ap.add_argument("--max-size", type=int, default=40)
    ap.add_argument("--p-cross", type=float, default=0.6)
    ap.add_argument("--p-subtree", type=float, default=0.15)
    ap.add_argument("--p-point", type=float, default=0.1)
    ap.add_argument("--p-const", type=float, default=0.1)
    ap.add_argument("--parsimony", type=float, default=1e-4)
    ap.add_argument("--angle-terminals", action="store_true",
                    help="add pair constants s = sin(theta_j - theta_i), c = cos(...)")
    ap.add_argument("--normalize", choices=("sampled", "none"), default="sampled")
    ap.add_argument("--comass-tol", type=float, default=1e-3)
    ap.add_argument("--train-states", type=int, default=128)
    ap.add_argument("--val-states", type=int, default=128)
    ap.add_argument("--dense-states", type=int, default=2048)
    ap.add_argument("--planes", type=int, default=16)
    ap.add_argument("--ascent-steps", type=int, default=30)
    ap.add_argument("--threshold", type=float, default=FOURTEEN_ZETA3_OVER_PI)
    ap.add_argument("--top", type=int, default=20)
    ap.add_argument("--seed", type=int, default=7)
    ap.add_argument("--out", default="benchmarks/gp_calibration_results.json")
    args = ap.parse_args()
    t0 = time.time()

    data = load_meshes(args)
    n_mesh = len(data["area"])
    ref = json.loads(Path(args.reference).read_text())
    ref_area = np.array([m["area"] for m in ref["per_mesh"]])
    area_diff = (float(np.abs(ref_area - data["area"]).max())
                 if len(ref_area) == n_mesh else float("nan"))
    print(f"{n_mesh} meshes, {len(data['X'])} quadrature points; max |area - reference| = "
          f"{area_diff:.2e}; Stokes max err {data['stokes_err'].max():.2e}", flush=True)
    if not area_diff < 1e-6:
        raise SystemExit("regenerated meshes do not match conjecture_discovery.json per_mesh")

    rng = np.random.default_rng(args.seed)
    ev_ = Evaluator(data, args, rng)
    var_names = ["a", "b", "d", "e"] + (["s", "c"] if args.angle_terminals else [])
    gen = Gen(rng, var_names, args.max_depth)
    seeds = [("k", 1.0), ("sub", ("v", "b"), ("v", "a")), ("v", "e"), ("v", "d")]
    if args.angle_terminals:
        seeds += [("v", "s"), ("mul", ("v", "s"), ("gauss", ("sub", ("add", ("v", "a"),
                                                                     ("v", "b")), ("k", np.pi))))]
    pop = seeds + gen.ramped(args.pop - len(seeds))
    history, hof = [], {}

    def ok(t):
        return depth(t) <= args.max_depth and size(t) <= args.max_size

    for g in range(args.generations + 1):
        tg = time.time()
        recs = [ev_(t) for t in pop]
        fits = np.array([r["fitness"] for r in recs])
        for t, r in zip(pop, recs):
            if r["feasible"]:
                hof.setdefault(r["expr"], (t, r))
        feas = [r for r in recs if r["feasible"]]
        best = recs[int(np.argmax(fits))]
        h = {"generation": g, "best_fitness": float(fits.max()),
             "best_min_phi": best.get("min_phi"), "best_expr": best["expr"],
             "best_closed": best["closed"], "feasible_fraction": len(feas) / len(pop),
             "median_feasible_min_phi": (float(np.median([r["min_phi"] for r in feas]))
                                         if feas else None),
             "best_closed_min_phi": max((r["min_phi"] for r in feas if r["closed"]),
                                        default=None),
             "beating_threshold_so_far": sum(r["min_phi"] > args.threshold
                                             for _, r in hof.values()),
             "unique_evaluated": len(ev_.cache), "seconds": round(time.time() - tg, 2)}
        history.append(h)
        bc = h["best_closed_min_phi"]
        kind = "closed" if best["closed"] else "open"
        bc = None if bc is None else round(bc, 5)
        print(f"gen {g:3d}  best {h['best_fitness']:.5f} ({kind})  best closed {bc}  feasible "
              f"{h['feasible_fraction']:.2f}  >thr {h['beating_threshold_so_far']}  "
              f"{h['seconds']:.1f}s  {best['expr'][:70]}", flush=True)
        if g == args.generations:
            break
        order = np.argsort(fits)[::-1]
        nxt = [pop[i] for i in order[:args.elite]]
        while len(nxt) < args.pop:
            p1 = tournament(rng, pop, fits, args.tournament)
            u = rng.random()
            if u < args.p_cross:
                child = gen.crossover(p1, tournament(rng, pop, fits, args.tournament))
            elif u < args.p_cross + args.p_subtree:
                child = gen.subtree_mutation(p1)
            elif u < args.p_cross + args.p_subtree + args.p_point:
                child = gen.point_mutation(p1)
            elif u < args.p_cross + args.p_subtree + args.p_point + args.p_const:
                child = gen.constant_mutation(p1)
            else:
                child = p1
            nxt.append(child if ok(child) else p1)
        pop = nxt

    # verification of the logged functionals
    labels = data["labels"]
    ranked = sorted(hof.values(), key=lambda tr: -tr[1]["min_phi"])
    beating = [tr for tr in ranked if tr[1]["min_phi"] > args.threshold][:args.top]
    closed_best = [tr for tr in ranked if tr[1]["closed"]][:5]
    vrng = np.random.default_rng(args.seed + 1)

    def report(tr):
        t, r = tr
        out = dict(r)
        out["worst_mesh"] = labels[r["worst_mesh"]]
        out["beats_14zeta3_over_pi_by"] = r["min_phi"] - args.threshold
        out["min_phi_over_2pi"] = r["min_phi"] / TWO_PI
        out["verification"] = ev_.dense_check(t, vrng)
        out["status"] = status_note(r)
        return out

    top = [report(tr) for tr in beating]
    closed_rep = [report(tr) for tr in closed_best]
    n_beat = sum(r["min_phi"] > args.threshold for _, r in hof.values())
    print(f"\n{len(hof)} feasible functionals; {n_beat} beat {args.threshold:.4f}; "
          f"logging {len(top)}")
    for r in top[:10]:
        v = r["verification"]
        print(f"  {r['min_phi']:.4f} {'closed' if r['closed'] else 'OPEN  '} comass "
              f"[{v['comass_lower_estimate']:.3f}, {v['comass_upper_bound']:.3f}] "
              f"{r['expr'][:60]}")
    for r in closed_rep[:3]:
        print(f"  best closed: {r['min_phi']:.4f} {r['expr'][:70]}")

    out = {
        "description": "Tree-based GP over nonlinear Kuratowski 2-forms omega = sum_{i<j} "
                       "f(x_i, x_j, depth, excess) dx_i ^ dx_j on the 212 certified meshes of "
                       "conjecture_discovery.json, with hard penalties for Phi(M) > Area(M) "
                       "and sampled comass > 1.",
        "config": vars(args),
        "caveats": [
            "Comass on random tangent planes (+ ascent) is a lower estimate; the spectral "
            "upper bound is reported per logged functional.",
            "Only trees in (a, b[, s, c]) are closed. For non-closed forms Phi(M) <= Area(M) "
            "on these meshes implies nothing about other fillings, and every constant "
            "<= min Area passes the area filter.",
            "Discrete Kuratowski PL gradients exceed 1 on these meshes, so the area check is "
            "empirical, not a consequence of comass <= 1.",
            "Constant-coefficient forms at n = 16 cannot exceed the exact LP value "
            f"{ref['calibration_search']['lp']['value']:.6f} < 14 zeta(3)/pi.",
        ],
        "reference": {"fourteen_zeta3_over_pi": FOURTEEN_ZETA3_OVER_PI, "two_pi": TWO_PI,
                      "lp_n16": ref["calibration_search"]["lp"]["value"],
                      "min_area": float(data["area"].min())},
        "meshes": {"count": n_mesh, "quadrature_points": int(len(data["X"])),
                   "max_abs_area_diff_vs_reference": area_diff,
                   "stokes_max_abs_error": float(data["stokes_err"].max()),
                   "max_pl_gradient_norm": float(data["max_pl_grad"].max()),
                   "by_genus": {str(gg): int((data["genus"] == gg).sum())
                                for gg in sorted(set(data["genus"].tolist()))}},
        "summary": {"feasible_functionals": len(hof),
                    "beating_threshold": sum(r["min_phi"] > args.threshold
                                             for _, r in hof.values()),
                    "beating_threshold_closed": sum(r["min_phi"] > args.threshold and r["closed"]
                                                    for _, r in hof.values()),
                    "best_min_phi": ranked[0][1]["min_phi"] if ranked else None,
                    "best_closed_min_phi": closed_rep[0]["min_phi"] if closed_rep else None,
                    "unique_evaluated": len(ev_.cache)},
        "top_functionals": top,
        "best_closed_functionals": closed_rep,
        "history": history,
        "total_seconds": round(time.time() - t0, 2),
    }
    Path(args.out).write_text(json.dumps(out, indent=2, default=float) + "\n")
    print(f"\nSaved {args.out} ({out['total_seconds']} s)")


if __name__ == "__main__":
    main()
