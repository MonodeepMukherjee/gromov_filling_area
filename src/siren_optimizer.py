"""SIREN neural implicit conformal metric on D^2, optimized against boundary-distance constraints.

Setting. A conformal metric g = e^{2u} (dx^2 + dy^2) on the closed unit disk D^2 fills the
round circle of length 2 pi if d_g(p, q) >= d_{S^1}(p, q) for all p, q on the boundary. Here u
is a SIREN (sine-activated MLP, Sitzmann et al. 2020) plus a fixed base and a learnable
constant:

    u(x) = u_base(x) + c0 + SIREN_theta(x) + basis(x),
    u_base in {0 (flat), log(2 / (1 + |x|^2)) (hemisphere)},
    basis(x) = sum_k a_k r^{2k} + sum_n r^n (b_n cos n th + c_n sin n th)   (optional).

The objective is a penalty method on

    Area(g) = iint_{D^2} e^{2u} dx dy                        (polar Gauss-Legendre quadrature)
    pen(g)  = mean_{p != q} relu(1 - d_g(p, q) / d_{S^1}(p, q))^2,
    loss    = Area(g) + mu * pen(g),    mu ramped geometrically from mu0 to mu1.

Distances: grid Dijkstra with Danskin gradients. Nodes are a square lattice (spacing h)
inside the disk plus n_b nodes on S^1. Every pair of nodes within rho * h is joined by a
straight edge with g-length |q - p| * int_0^1 e^{u(p + t(q - p))} dt (Gauss-Legendre in t).
scipy's Dijkstra gives the shortest paths for the current u. With those paths held fixed,
their lengths are re-evaluated in JAX as a segment sum over edge lengths. Since
d = min over paths, the gradient of the minimizing path's length is a valid (Danskin)
gradient of d wherever the minimizer is unique. Paths are recomputed every ``refresh``
steps.

Reported score. Scaling g by lambda^2 multiplies distances by lambda and area by lambda^2.
So the smallest feasible rescaling of the current metric has area

    A_norm = Area(g) * lambda^2,   lambda = max_{p != q} d_{S^1}(p, q) / d_g(p, q).

This is scale invariant and needs no penalty weight, so it is the number to compare
against 2 pi. All areas are Riemannian; Mathlib's mu_H[2] used in the Lean library is
(4 / pi) * area, so 2 pi corresponds to mu_H[2] = 8.

Caveat (read before trusting a result). Disk fillings are settled: the round hemisphere,
of area 2 pi, is the minimizer (Ivanov). So this optimizer cannot find a disk filling
below 2 pi. Any A_norm < 2 pi is a discretization artifact. Graph paths are polygonal, so
the graph overestimates interior geodesics (by about 1-3% at moderate resolution; see
``calibrate`` and scripts/conformal_disk_sanity.py). That makes the constraint too easy to
satisfy, and an expressive u can exploit it. Use this module as a calibrated testbed and
cross-check every candidate with an exact solver before drawing conclusions.

Usage:
    python src/siren_optimizer.py --steps 2000 --n-grid 64 --base flat --plot
"""

from __future__ import annotations

import argparse
import json
import time
from dataclasses import asdict, dataclass, field
from pathlib import Path

import jax
import jax.numpy as jnp
import numpy as np
import optax
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import dijkstra
from scipy.spatial import cKDTree

TWO_PI = 2.0 * np.pi
ROOT = Path(__file__).resolve().parent.parent


# ---------------------------------------------------------------- SIREN

def init_siren(key: jax.Array, hidden: int = 64, depth: int = 3,
               out_scale: float = 1e-2) -> dict:
    """SIREN weights with Sitzmann initialization; the last layer is scaled by out_scale.

    out_scale = 0 makes the network output exactly zero, i.e. u = u_base + c0.
    """
    dims = [2] + [hidden] * depth + [1]
    keys = jax.random.split(key, 2 * (len(dims) - 1))
    layers = []
    for k, (din, dout) in enumerate(zip(dims[:-1], dims[1:])):
        bound = 1.0 / din if k == 0 else np.sqrt(6.0 / din)
        w = jax.random.uniform(keys[2 * k], (din, dout), minval=-bound, maxval=bound)
        bb = 1.0 / np.sqrt(din)
        b = jax.random.uniform(keys[2 * k + 1], (dout,), minval=-bb, maxval=bb)
        if k == len(dims) - 2:
            w, b = w * out_scale, jnp.zeros((dout,))
        layers.append({"W": w, "b": b})
    return {"layers": layers, "c0": jnp.zeros(())}


def siren_apply(params: dict, x: jax.Array, w0: float) -> jax.Array:
    """Network output (without base) at points x of shape (..., 2)."""
    *hidden, last = params["layers"]
    h = x
    for i, layer in enumerate(hidden):
        z = h @ layer["W"] + layer["b"]
        h = jnp.sin(w0 * z if i == 0 else z)
    return (h @ last["W"] + last["b"])[..., 0] + params["c0"]


def u_base(x: jax.Array, base: str) -> jax.Array:
    if base == "flat":
        return jnp.zeros(x.shape[:-1])
    if base == "hemisphere":
        return jnp.log(2.0 / (1.0 + jnp.sum(x * x, axis=-1)))
    raise ValueError(f"unknown base {base!r}")


def init_basis(params: dict, radial_terms: int, harmonic_terms: int) -> dict:
    """Add zero-initialized coefficients for the explicit basis terms."""
    return {**params, "radial": jnp.zeros((radial_terms,)),
            "harmonic": jnp.zeros((harmonic_terms, 2))}


def basis_apply(params: dict, x: jax.Array) -> jax.Array:
    """sum_k a_k r^{2k} + sum_n r^n (b_n cos n th + c_n sin n th); absent keys contribute 0."""
    out = jnp.zeros(x.shape[:-1])
    r2 = jnp.sum(x * x, axis=-1)
    radial = params.get("radial")
    if radial is not None and radial.shape[0]:
        k = jnp.arange(1, radial.shape[0] + 1)
        out = out + jnp.sum(radial * r2[..., None] ** k, axis=-1)
    harm = params.get("harmonic")
    if harm is not None and harm.shape[0]:
        z = x[..., 0] + 1j * x[..., 1]
        n = jnp.arange(1, harm.shape[0] + 1)
        zn = z[..., None] ** n                       # r^n e^{i n th}
        out = out + jnp.sum(harm[:, 0] * zn.real + harm[:, 1] * zn.imag, axis=-1)
    return out


def make_u(base: str, w0: float):
    def u(params: dict, x: jax.Array) -> jax.Array:
        return u_base(x, base) + siren_apply(params, x, w0) + basis_apply(params, x)
    return u


# ---------------------------------------------------------------- area

def disk_quadrature(n_r: int = 64, n_theta: int = 128) -> tuple[np.ndarray, np.ndarray]:
    """Points and weights for iint_{D^2} f dx dy (Gauss-Legendre in r, periodic in theta)."""
    t, wt = np.polynomial.legendre.leggauss(n_r)
    r, wr = 0.5 * (t + 1.0), 0.5 * wt
    th = TWO_PI * np.arange(n_theta) / n_theta
    rr, tt = np.meshgrid(r, th, indexing="ij")
    pts = np.stack([rr * np.cos(tt), rr * np.sin(tt)], axis=-1).reshape(-1, 2)
    w = (wr[:, None] * r[:, None] * np.full((1, n_theta), TWO_PI / n_theta)).reshape(-1)
    return pts, w


# ---------------------------------------------------------------- grid graph

@dataclass
class DiskGraph:
    """Square-lattice + boundary-ring graph on D^2 for Dijkstra boundary distances."""

    pts: np.ndarray          # (N, 2) node positions
    bd: np.ndarray           # (n_b,) boundary node indices, ordered by angle
    i: np.ndarray            # (E,) edge endpoints, i < j
    j: np.ndarray
    length: np.ndarray       # (E,) Euclidean edge lengths
    quad_pts: np.ndarray     # (E, q, 2) Gauss points along each edge
    quad_w: np.ndarray       # (q,) Gauss weights on [0, 1]
    src: np.ndarray          # (n_src,) positions in bd used as Dijkstra sources
    target: np.ndarray       # (n_src, n_b) d_{S^1} between source and boundary nodes
    _keys: np.ndarray = field(repr=False)   # sorted edge keys i * N + j
    _order: np.ndarray = field(repr=False)  # edge id of each sorted key

    @classmethod
    def build(cls, n_grid: int = 64, rho: float = 2.3, n_quad: int = 3,
              n_sources: int = 32, n_boundary: int | None = None) -> "DiskGraph":
        h = 2.0 / n_grid
        ax = -1.0 + h * (np.arange(n_grid + 1))
        gx, gy = np.meshgrid(ax, ax, indexing="ij")
        lat = np.column_stack([gx.ravel(), gy.ravel()])
        lat = lat[np.linalg.norm(lat, axis=1) < 1.0 - 0.5 * h]
        n_b = n_boundary or int(round(TWO_PI / h))
        ang = TWO_PI * np.arange(n_b) / n_b
        ring = np.column_stack([np.cos(ang), np.sin(ang)])
        pts = np.vstack([lat, ring])
        bd = np.arange(len(lat), len(pts))

        pairs = cKDTree(pts).query_pairs(rho * h, output_type="ndarray")
        i, j = pairs.min(axis=1), pairs.max(axis=1)
        p, q = pts[i], pts[j]
        t, wt = np.polynomial.legendre.leggauss(n_quad)
        gt, gw = 0.5 * (t + 1.0), 0.5 * wt
        quad = p[:, None, :] + gt[None, :, None] * (q - p)[:, None, :]

        src = np.unique(np.linspace(0, n_b, n_sources, endpoint=False).astype(int))
        diff = np.abs(ang[src, None] - ang[None, :])
        target = np.minimum(diff, TWO_PI - diff)

        keys = i.astype(np.int64) * len(pts) + j
        order = np.argsort(keys)
        return cls(pts, bd, i, j, np.linalg.norm(q - p, axis=1), quad, gw, src, target,
                   keys[order], order)

    @property
    def n_nodes(self) -> int:
        return len(self.pts)

    @property
    def n_pairs(self) -> int:
        return self.target.size

    def edge_ids(self, a: np.ndarray, b: np.ndarray) -> np.ndarray:
        k = np.minimum(a, b).astype(np.int64) * self.n_nodes + np.maximum(a, b)
        pos = np.searchsorted(self._keys, k)
        if not np.all(self._keys[np.minimum(pos, len(self._keys) - 1)] == k):
            raise RuntimeError("predecessor pair is not a graph edge")
        return self._order[pos]

    def dijkstra(self, w: np.ndarray, return_paths: bool = True):
        """Boundary distances (n_src, n_b) for edge weights w, and the shortest paths as
        (pair_ids, edge_ids) incidence lists, pair id = s * n_b + b."""
        g = csr_matrix((w, (self.i, self.j)), shape=(self.n_nodes, self.n_nodes))
        sources = self.bd[self.src]
        out = dijkstra(g, directed=False, indices=sources, return_predecessors=return_paths)
        if not return_paths:
            return out[:, self.bd]
        dist, pred = out
        n_b = len(self.bd)
        pair_ids, edge_ids = [], []
        for s_idx, s in enumerate(sources):
            cur = self.bd.copy()
            pid = s_idx * n_b + np.arange(n_b)
            active = cur != s
            while active.any():
                c = cur[active]
                p = pred[s_idx, c]
                if np.any(p < 0):
                    raise RuntimeError("graph is disconnected")
                pair_ids.append(pid[active])
                edge_ids.append(self.edge_ids(p, c))
                cur[active] = p
                active = cur != s
        return dist[:, self.bd], (np.concatenate(pair_ids), np.concatenate(edge_ids))


def _pad(pair_ids: np.ndarray, edge_ids: np.ndarray, dummy: int):
    """Pad incidence lists to a power-of-two length to limit jit retracing."""
    n = len(pair_ids)
    cap = 1 << max(10, int(np.ceil(np.log2(max(n, 1)))))
    pp = np.full(cap, dummy, dtype=np.int32)
    ee = np.zeros(cap, dtype=np.int32)
    pp[:n], ee[:n] = pair_ids, edge_ids
    return jnp.asarray(pp), jnp.asarray(ee)


# ---------------------------------------------------------------- objective

@dataclass
class Config:
    n_grid: int = 64
    rho: float = 2.3
    n_quad: int = 3
    n_sources: int = 32
    n_r: int = 64
    n_theta: int = 128
    hidden: int = 64
    depth: int = 3
    w0: float = 5.0          # first-layer frequency; keep features above the grid scale h
    out_scale: float = 1e-2
    base: str = "flat"
    radial_terms: int = 0    # learnable a_k r^{2k}, k = 1..radial_terms
    harmonic_terms: int = 0  # learnable r^n (b_n cos n th + c_n sin n th), n = 1..harmonic_terms
    steps: int = 2000
    lr: float = 1e-3
    lr_final: float = 1e-4
    mu0: float = 10.0
    mu1: float = 1e4
    refresh: int = 1         # Dijkstra recomputation period, in steps
    log_every: int = 50
    seed: int = 0


class Problem:
    """Bundles the graph, quadrature and jitted loss for one configuration."""

    def __init__(self, cfg: Config) -> None:
        self.cfg = cfg
        self.graph = DiskGraph.build(cfg.n_grid, cfg.rho, cfg.n_quad, cfg.n_sources)
        self.u = make_u(cfg.base, cfg.w0)
        qp, qw = disk_quadrature(cfg.n_r, cfg.n_theta)
        self._area_pts, self._area_w = jnp.asarray(qp), jnp.asarray(qw)
        g = self.graph
        self._edge_pts = jnp.asarray(g.quad_pts)
        self._edge_len = jnp.asarray(g.length)
        self._edge_gw = jnp.asarray(g.quad_w)
        mask = g.target > 0
        self._mask = jnp.asarray(mask)
        self._target = jnp.asarray(np.where(mask, g.target, 1.0))
        self.edge_weights = jax.jit(self._edge_weights)
        self.area = jax.jit(self._area)
        self.value_and_grad = jax.jit(jax.value_and_grad(self._loss, has_aux=True))

    def _edge_weights(self, params: dict) -> jax.Array:
        return self._edge_len * (jnp.exp(self.u(params, self._edge_pts)) @ self._edge_gw)

    def _area(self, params: dict) -> jax.Array:
        return jnp.sum(self._area_w * jnp.exp(2.0 * self.u(params, self._area_pts)))

    def path_distances(self, params: dict, pair_ids: jax.Array,
                       edge_ids: jax.Array) -> jax.Array:
        """Lengths of the fixed paths under params, shape (n_src, n_b). Differentiable."""
        g = self.graph
        w = self._edge_weights(params)
        d = jax.ops.segment_sum(w[edge_ids], pair_ids, num_segments=g.n_pairs + 1)
        return d[: g.n_pairs].reshape(g.target.shape)

    def _loss(self, params, mu, pair_ids, edge_ids):
        area = self._area(params)
        d = self.path_distances(params, pair_ids, edge_ids)
        viol = jnp.where(self._mask, jax.nn.relu(1.0 - d / self._target), 0.0)
        pen = jnp.sum(viol**2) / jnp.sum(self._mask)
        lam = jnp.max(jnp.where(self._mask, self._target / jnp.maximum(d, 1e-12), 0.0))
        return area + mu * pen, {"area": area, "pen": pen, "lam": lam}

    def evaluate(self, params: dict) -> dict:
        """Fresh Dijkstra on the current metric: area, lambda and A_norm = area * lambda^2."""
        g = self.graph
        d = g.dijkstra(np.asarray(self.edge_weights(params), dtype=np.float64),
                       return_paths=False)
        mask = g.target > 0
        lam = float((g.target[mask] / d[mask]).max())
        viol = np.clip(1.0 - d[mask] / g.target[mask], 0.0, None)
        area = float(self.area(params))
        return {"area": area, "lambda": lam, "area_norm": area * lam * lam,
                "area_norm_over_2pi": area * lam * lam / TWO_PI,
                "max_violation": float(viol.max()), "n_violated": int((viol > 0).sum())}

    def calibrate(self, n_sources: int = 64, min_dist: float = 0.3) -> float:
        """Max relative overestimate of exact hemisphere distances by the graph (all nodes).

        A positive value means the graph is too lenient by that factor in the interior.
        """
        g = self.graph
        x = jnp.asarray(g.quad_pts)
        w = g.length * (np.exp(np.asarray(u_base(x, "hemisphere"))) @ g.quad_w)
        gr = csr_matrix((w, (g.i, g.j)), shape=(g.n_nodes, g.n_nodes))
        srcs = np.linspace(0, g.n_nodes - 1, n_sources).astype(int)
        d = dijkstra(gr, directed=False, indices=srcs)
        r2 = np.sum(g.pts**2, axis=1)
        sph = np.column_stack([2 * g.pts[:, 0], 2 * g.pts[:, 1], 1 - r2]) / (1 + r2)[:, None]
        exact = np.arccos(np.clip(sph[srcs] @ sph.T, -1.0, 1.0))
        m = exact > min_dist
        return float((d[m] / exact[m]).max() - 1.0)


# ---------------------------------------------------------------- driver

def optimize(cfg: Config, verbose: bool = True) -> tuple[dict, dict, Problem]:
    prob = Problem(cfg)
    g = prob.graph
    params = init_siren(jax.random.PRNGKey(cfg.seed), cfg.hidden, cfg.depth, cfg.out_scale)
    params = init_basis(params, cfg.radial_terms, cfg.harmonic_terms)
    sched = optax.exponential_decay(cfg.lr, cfg.steps, cfg.lr_final / cfg.lr)
    opt = optax.adam(sched)
    state = opt.init(params)
    initial = prob.evaluate(params)
    history = []
    t0 = time.time()
    pair_ids = edge_ids = None
    for step in range(cfg.steps):
        if pair_ids is None or step % cfg.refresh == 0:
            w = np.asarray(prob.edge_weights(params), dtype=np.float64)
            _, (pids, eids) = g.dijkstra(w)
            pair_ids, edge_ids = _pad(pids, eids, g.n_pairs)
        frac = step / max(cfg.steps - 1, 1)
        mu = cfg.mu0 * (cfg.mu1 / cfg.mu0) ** frac
        (loss, aux), grads = prob.value_and_grad(params, mu, pair_ids, edge_ids)
        updates, state = opt.update(grads, state, params)
        params = optax.apply_updates(params, updates)
        if step % cfg.log_every == 0 or step == cfg.steps - 1:
            rec = {"step": step, "mu": mu, "loss": float(loss),
                   **{k: float(v) for k, v in aux.items()}}
            rec["area_norm"] = rec["area"] * rec["lam"] ** 2
            history.append(rec)
            if verbose:
                print(f"[{step:5d}] loss={rec['loss']:.5f} area={rec['area']:.5f} "
                      f"pen={rec['pen']:.2e} lam={rec['lam']:.4f} "
                      f"A_norm={rec['area_norm']:.5f} ({time.time() - t0:.1f}s)", flush=True)
    final = prob.evaluate(params)
    result = {
        "config": asdict(cfg),
        "graph": {"n_nodes": g.n_nodes, "n_edges": len(g.i), "n_boundary": len(g.bd),
                  "n_sources": len(g.src)},
        "initial": initial,
        "final": final,
        "graph_interior_overestimate": prob.calibrate(),
        "seconds": time.time() - t0,
        "history": history,
    }
    if final["area_norm"] < TWO_PI:
        result["warning"] = ("A_norm < 2 pi: impossible for disk fillings (Ivanov); this is a "
                             "graph-discretization artifact, not a counterexample.")
    return result, params, prob


def plot(prob: Problem, params: dict, result: dict, path: Path) -> None:
    import matplotlib
    matplotlib.use("Agg")
    import matplotlib.pyplot as plt

    n = 201
    ax = np.linspace(-1, 1, n)
    gx, gy = np.meshgrid(ax, ax)
    x = jnp.asarray(np.stack([gx, gy], axis=-1))
    u = np.array(prob.u(params, x), dtype=np.float64)
    r2 = gx**2 + gy**2
    u_hemi = np.log(2.0 / (1.0 + r2))
    out = r2 > 1.0
    u[out] = np.nan
    du = u - u_hemi
    du[out] = np.nan

    fig, axs = plt.subplots(1, 3, figsize=(15, 4.5))
    im = axs[0].imshow(u, extent=(-1, 1, -1, 1), origin="lower", cmap="viridis")
    axs[0].set_title("u(x)")
    fig.colorbar(im, ax=axs[0])
    lim = np.nanmax(np.abs(du))
    im = axs[1].imshow(du, extent=(-1, 1, -1, 1), origin="lower", cmap="RdBu_r",
                       vmin=-lim, vmax=lim)
    axs[1].set_title("u - u_hemisphere")
    fig.colorbar(im, ax=axs[1])
    h = result["history"]
    steps = [r["step"] for r in h]
    axs[2].plot(steps, [r["area"] for r in h], label="Area(g)")
    axs[2].plot(steps, [r["area_norm"] for r in h], label="A_norm = Area * lambda^2")
    axs[2].axhline(TWO_PI, color="k", ls="--", lw=1, label="2 pi (hemisphere)")
    axs[2].set_xlabel("step")
    axs[2].legend()
    axs[2].set_title("Area vs. scale-normalized area")
    fig.tight_layout()
    fig.savefig(path, dpi=130)
    plt.close(fig)


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    defaults = Config()
    for name, val in asdict(defaults).items():
        flag = "--" + name.replace("_", "-")
        if name == "base":
            ap.add_argument(flag, default=val, choices=["flat", "hemisphere"])
        else:
            ap.add_argument(flag, type=type(val), default=val)
    ap.add_argument("--out", type=Path, default=ROOT / "benchmarks" / "siren_optimizer.json")
    ap.add_argument("--plot", action="store_true", help="write <out>.png next to the JSON")
    args = ap.parse_args()
    cfg = Config(**{k: getattr(args, k) for k in asdict(defaults)})

    result, params, prob = optimize(cfg)
    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_text(json.dumps(result, indent=2))
    flat = {f"p{i}": np.asarray(leaf)
            for i, leaf in enumerate(jax.tree_util.tree_leaves(params))}
    np.savez(args.out.with_suffix(".npz"), **flat)
    if args.plot:
        plot(prob, params, result, args.out.with_suffix(".png"))
    f = result["final"]
    print(f"final: area={f['area']:.5f} lambda={f['lambda']:.5f} "
          f"A_norm={f['area_norm']:.5f} (= {f['area_norm_over_2pi']:.4f} x 2 pi), "
          f"graph interior overestimate={result['graph_interior_overestimate']:.3%}")
    if "warning" in result:
        print("WARNING:", result["warning"])
    print(f"wrote {args.out}")


if __name__ == "__main__":
    main()
