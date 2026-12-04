"""Non-linear Kuratowski calibrations: a search past the 14 zeta(3)/pi ceiling toward 2 pi.

Setting. For a filling M of the circle (boundary anchors b_0 .. b_{n-1} at angles
theta_j = 2 pi j / n) the Kuratowski coordinates x_j = d(., b_j) are 1-Lipschitz. A 2-form

    omega(x) = sum_{i<j} W_ij(x) dx_i ^ dx_j          on the profile space R^n

pulls back to M, and int_M F^* omega <= comass(omega) * Area(M), where (coordinate gradients
g_j with |g_j| <= 1) the relevant pointwise comass is

    c(x) = max_{|z_j| = 1} z^* (-i W(x)) z / 2  <=  (n / 2) lambda_max(-i W(x))   (sound bound).

Constant-coefficient circulant W cannot beat 14 zeta(3)/pi = 0.853 * 2 pi (the exact LP of
``conjecture_discovery.py``); ``nonlinear_calibration_search.py`` found that the single
Gaussian family exp(-alpha (x_i + x_j - pi)^2) never improves on it (alpha* = 0).

Search space (K = 6 channels, rotation-equivariant, symmetric kernels times antisymmetric
circulant angular weights a_k(theta) = sum_{m=1}^{M} c_{k,m} sin(m theta)):

    W_ij(x) = kappa_n [ sum_{k=0,1} a_k(theta_ij) exp(-alpha_k (x_i + x_j - pi)^2)   proximity
                      + sum_{k=2,3} a_k(theta_ij) exp(-beta_k (x_i - x_j)^2)          balance
                      + sum_{k=4,5} a_k(theta_ij) psi_k(delta(x)) ]                   depth

with delta = soft-min_m x_m (temperature tau) and psi_k(delta) = sum_r e_{k,r} RBF_r(delta).
Defaults M = 10, R = 4: 60 + 4 + 8 = 72 parameters. kappa_n = (24 / n)^2 keeps the
n_b = 24 and n_b = 48 forms on the same scale (a Riemann sum of one continuum kernel).

Facts used (and checked when the script runs):

* Closedness. A term f(x_i, x_j) dx_i ^ dx_j depends on its own two coordinates only, so
  it is closed in R^n; channels 0-3 give an exactly closed omega whose integral over any
  filling equals the boundary flux int_{dM} sum_{i<j} G_ij(x_i, x_j) dx_j, with
  G_ij(u, v) = int_0^u W_ij(s, v) ds (Stokes; computed on the boundary polygon and
  compared with every mesh and with the round hemisphere). The depth channels are NOT
  closed: d omega = d(delta) ^ sum_k psi_k'(delta) A_k, whose norm is evaluated in closed
  form (|p ^ V|^2 = |p|^2 |V|^2 - |i_p V|^2) and can be penalized (--closed-penalty). Half
  of the restarts use the closed family only.
* Comass region. The default normalization is the max of the sound spectral comass over
  (i) every face-quadrature point and vertex of every mesh (this is the requested
  "every face of every mesh"), (ii) Kuratowski profiles of the round hemisphere (the
  conjectured extremal filling; including them keeps the value <= 2 pi automatically for
  closed forms) and (iii) hit-and-run samples of the admissible profile polytope
  {|x_i - x_j| <= d_ij <= x_i + x_j, 0 <= x <= x_max}, which contains the Kuratowski image
  of every isometric filling with x <= x_max. Normalizing by the face densities
  rho_f = sum_{i<j} W_ij(x_f) det(grad x_i, grad x_j)_f instead (--normalize face-density)
  is always reported too, but it is NOT a comass bound: sum_f A_f rho_f <= max|rho| Area
  holds on every mesh by construction, so maximizing it converges to min_M Area(M)
  (about 1.005 * 2 pi here) without proving anything about other fillings.
* Soundness. Every reported bound is min_M int_M omega / max_{sampled states} c(x); it is
  a theorem for a filling only if omega is closed (channels 0-3) AND the comass bound
  holds on that filling's whole Kuratowski image, which sampling cannot certify. The
  exact comass is bracketed at the worst states by multi-start phase search.

Pipeline: (0) rebuild every certified genus 0-3 mesh (n_b = 24 from
extremal_bound_discovery.json and marathon genus 3; n_b = 48 midpoint subdivisions from the
marathon jsonl; summary cross-check against marathon_24h_summary.json; optional n_b = 16
regeneration of the conjecture_discovery.json set), the Kuratowski matrix D[v, j] on a
k-Steiner graph and per-face PL gradients; (1) comass state sets per resolution;
(2) 16 restarts (3 spawned workers, OMP_NUM_THREADS = 1, monotonic-clock caps, process-tree
RSS watchdog): stage A = differential evolution or Powell over the nonlinear shape
parameters with the linear weights solved exactly by a cutting-plane LP; stage B = L-BFGS-B
on all parameters with analytic gradients of a smooth surrogate (p-norm comass, soft-min
over meshes), alternated with full-sweep cutting-plane rounds; (3) verification of the best
forms on denser and out-of-sample states, Stokes checks, symbolic/analytic approximation
of the winning kernel; (4) benchmarks/nonlinear_kuratowski_calibration.json.

Units: Riemannian area (hemisphere = 2 pi) and Mathlib's unnormalized mu_H^2 (x 4/pi,
hemisphere = 8).

Usage:  .venv/bin/python3 scripts/nonlinear_kuratowski_calibration.py --dry-run
        .venv/bin/python3 scripts/nonlinear_kuratowski_calibration.py
        .venv/bin/python3 scripts/nonlinear_kuratowski_calibration.py --summarize-only
"""

from __future__ import annotations

import os

for _var in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS",
             "VECLIB_MAXIMUM_THREADS", "NUMEXPR_NUM_THREADS"):
    os.environ[_var] = "1"

import argparse  # noqa: E402
import gc  # noqa: E402
import hashlib  # noqa: E402
import json  # noqa: E402
import multiprocessing as mp  # noqa: E402
import resource  # noqa: E402
import subprocess  # noqa: E402
import sys  # noqa: E402
import time  # noqa: E402
import traceback  # noqa: E402
from datetime import datetime, timezone  # noqa: E402
from pathlib import Path  # noqa: E402

import numpy as np  # noqa: E402
from scipy.optimize import differential_evolution, linprog, minimize  # noqa: E402

SCRIPTS = Path(__file__).resolve().parent
sys.path.insert(0, str(SCRIPTS))

TWO_PI = 2 * np.pi
ZETA3 = 1.2020569031595942
FOURTEEN_ZETA3_OVER_PI = 14 * ZETA3 / np.pi
MUH_PER_RIEMANN = 4 / np.pi  # Riemannian area -> Mathlib mu_H^2 (hemisphere 2 pi -> 8)
K = 6
PROX, BAL, DEPTH = (0, 1), (2, 3), (4, 5)
CHANNEL_NAMES = ("proximity_0", "proximity_1", "balance_0", "balance_1", "depth_0", "depth_1")
RESTART_MODES = (("de", "full"), ("powell", "full"), ("de", "closed"), ("powell", "closed"))
LOG_SHAPE_BOUNDS = (np.log(1e-4), np.log(20.0))
MAX_WORKERS_HARD = 3


class _TimeUp(Exception):
    pass


# ---------------------------------------------------------------------------
# Small utilities
# ---------------------------------------------------------------------------


def now() -> str:
    return datetime.now(timezone.utc).isoformat(timespec="seconds")


def log(msg: str) -> None:
    print(f"[{now()}] {msg}", flush=True)


def rss_mb_self() -> float:
    r = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    return r / 2**20 if sys.platform == "darwin" else r / 2**10


def tree_rss_mb(pids: list[int]) -> float:
    if not pids:
        return 0.0
    try:
        txt = subprocess.run(["ps", "-o", "rss=", "-p", ",".join(map(str, pids))],
                             capture_output=True, text=True, timeout=10).stdout
        return sum(int(t) for t in txt.split()) / 1024
    except Exception:
        return float("nan")


def jdefault(o):
    if isinstance(o, np.integer):
        return int(o)
    if isinstance(o, np.floating):
        return float(o)
    if isinstance(o, np.bool_):
        return bool(o)
    if isinstance(o, np.ndarray):
        return o.tolist()
    if isinstance(o, Path):
        return str(o)
    raise TypeError(type(o).__name__)


def tent_matrix(n: int) -> np.ndarray:
    th = TWO_PI * np.arange(n) / n
    X = np.abs(th[:, None] - th[None, :]) % TWO_PI
    return np.minimum(X, TWO_PI - X)


def sub_centroids(level: int) -> np.ndarray:
    """Barycentric centroids of the level^2 congruent sub-triangles (equal weights)."""
    L = level
    P = lambda i, j: np.array([i / L, j / L, 1 - (i + j) / L])  # noqa: E731
    pts = []
    for i in range(L):
        for j in range(L - i):
            pts.append((P(i, j) + P(i + 1, j) + P(i, j + 1)) / 3)
            if i + j <= L - 2:
                pts.append((P(i + 1, j) + P(i, j + 1) + P(i + 1, j + 1)) / 3)
    return np.array(pts)


def bary_lattice(level: int) -> np.ndarray:
    pts = [(i, j, level - i - j) for i in range(level + 1) for j in range(level + 1 - i)]
    return np.array(pts, float) / level


def chunk_rows(n: int, chunk_mb: float, arrays: int = 14) -> int:
    return int(max(32, chunk_mb * 1e6 / (8.0 * n * n * arrays)))


def recognize(v: float, tol: float = 2e-3) -> dict | None:
    """Closest p/q * constant with q <= 12, |p| <= 96 (a crude constant recognizer)."""
    if not np.isfinite(v) or v == 0:
        return None
    consts = {"1": 1.0, "pi": np.pi, "pi^2": np.pi**2, "1/pi": 1 / np.pi,
              "1/pi^2": 1 / np.pi**2, "zeta3": ZETA3, "zeta3/pi": ZETA3 / np.pi,
              "zeta3/pi^2": ZETA3 / np.pi**2, "sqrt2": np.sqrt(2), "ln2": np.log(2),
              "pi*sqrt2": np.pi * np.sqrt(2)}
    best = None
    for name, c in consts.items():
        for q in range(1, 13):
            p = round(v * q / c)
            if p == 0 or abs(p) > 96:
                continue
            approx = p * c / q
            err = abs(approx - v) / abs(v)
            if err < tol and (best is None or err < best["rel_error"] - 1e-15):
                best = {"form": f"{p}/{q} * {name}", "value": approx, "rel_error": err}
    return best


# ---------------------------------------------------------------------------
# Mesh inventory (parent, cheap: JSON only)
# ---------------------------------------------------------------------------


def _lengths_key(ell) -> str:
    return hashlib.sha1(np.round(np.asarray(ell, float), 10).tobytes()).hexdigest()[:12]


def mesh_inventory(args) -> tuple[list[dict], dict]:
    specs, seen, notes = [], set(), {}

    def add(spec):
        k = (spec["genus"], spec["n_b"], _lengths_key(spec["lengths"]))
        if k in seen:
            notes["duplicates_skipped"] = notes.get("duplicates_skipped", 0) + 1
            return
        seen.add(k)
        spec["key"] = f"g{spec['genus']}_n{spec['n_b']}_{k[2]}"
        specs.append(spec)

    p = Path(args.extremal_bound)
    if p.exists():
        met = json.loads(p.read_text()).get("metric", {})
        nb = int(met.get("config", {}).get("n_boundary", 24))
        for r in met.get("runs", []):
            if r["final"].get("strictly_feasible") and r.get("final_edge_lengths"):
                add({"source": str(p), "label": f"extremal_bound g{r['genus']} r{r['restart']}",
                     "genus": int(r["genus"]), "n_b": nb, "builder": "build",
                     "lengths": r["final_edge_lengths"], "reported_area": r["final"]["area"]})
    p = Path(args.marathon_jsonl)
    if p.exists():
        for line in p.read_text().splitlines():
            try:
                r = json.loads(line)
            except json.JSONDecodeError:
                continue
            if r.get("part") != "B" or r.get("status") != "ok":
                continue
            fin = r.get("final") or {}
            if not (fin.get("strictly_feasible") and r.get("final_edge_lengths")):
                continue
            nb = int(r["mesh"]["n_boundary"])
            g = int(r["genus"])
            add({"source": str(p), "label": f"marathon g{g} traj{r.get('trajectory')} "
                                            f"({r.get('finished_utc', '')})",
                 "genus": g, "n_b": nb, "builder": "subdiv" if nb == 48 else "build",
                 "lengths": r["final_edge_lengths"], "reported_area": fin.get("area"),
                 "expected_mesh": r["mesh"]})
    summ = Path(args.marathon_summary)
    if summ.exists():
        by_g = json.loads(summ.read_text()).get("part_b_genus", {}).get("by_genus", {})
        for s in specs:
            if s["source"] != str(Path(args.marathon_jsonl)) or s["reported_area"] is None:
                continue
            listed = by_g.get(str(s["genus"]), {}).get("areas_over_2pi", [])
            s["in_marathon_summary"] = any(abs(a - s["reported_area"] / TWO_PI) < 1e-9
                                           for a in listed)
    if args.include_nb16:
        from nonlinear_calibration_search import regenerate_meshes
        items, n16 = regenerate_meshes(args.nb16_input, 200, 1e-10, 2026,
                                       min(args.workers, MAX_WORKERS_HARD))
        ref = json.loads(Path(args.conjecture).read_text())["per_mesh"]
        for it, rf in zip(items, ref):
            add({"source": f"{args.nb16_input} (+ conjecture_discovery perturbations)",
                 "label": it["label"], "genus": int(it["genus"]), "n_b": n16,
                 "builder": "build", "lengths": it["lengths"], "reported_area": rf["area"]})
    specs = [s for s in specs if s["genus"] in args.genera and s["n_b"] in args.resolutions]
    notes["counts"] = {}
    for s in specs:
        k = f"genus {s['genus']}, n_b {s['n_b']}"
        notes["counts"][k] = notes["counts"].get(k, 0) + 1
    return specs, notes


# ---------------------------------------------------------------------------
# Job: per-mesh features (child)
# ---------------------------------------------------------------------------


def build_mesh_for(spec: dict):
    from explore_genus2 import build_mesh
    if spec["builder"] == "subdiv":
        from midpoint_subdivision_sprint import subdivide_metric
        coarse = build_mesh(spec["genus"], n_b=spec["n_b"] // 2)
        mesh, _ = subdivide_metric(coarse, np.ones(len(coarse.edges)))  # topology only
        return mesh
    return build_mesh(spec["genus"], n_b=spec["n_b"])


def kuratowski(mesh, ell: np.ndarray, k: int) -> np.ndarray:
    """D[v, j] = Steiner-graph distance from vertex v to boundary anchor b_j."""
    from midpoint_subdivision_sprint import LeanPathDistance
    from scipy.sparse.csgraph import dijkstra
    pd = LeanPathDistance(mesh, k)
    fe = mesh.face_edges
    ell = np.maximum(ell, 1e-9)
    la, lb, lc = (ell[fe[:, s]] for s in range(3))
    x = (lb * lb + lc * lc - la * la) / (2 * lc)
    y = np.sqrt(np.maximum(lb * lb - x * x, 0.0))
    w = np.empty(pd.n_segments)
    step = 2_000_000
    for i in range(0, pd.n_segments, step):
        f = pd.faces_of[i:i + step]
        d1, d2 = pd.dw[i:i + step, 1], pd.dw[i:i + step, 2]
        w[i:i + step] = np.maximum(np.hypot(d1 * lc[f] + d2 * x[f], d2 * y[f]), 1e-12)
    pd.graph.data[:] = w[pd.order]
    del w
    dist = dijkstra(pd.graph, directed=True, indices=pd.bnd)
    return np.ascontiguousarray(dist[:, :mesh.n_vertices].T)


def mesh_job(payload: dict, cfg: dict) -> dict:
    from conjecture_discovery import continuum_pair_invariants, pl_gradients
    t0 = time.monotonic()
    spec = payload["spec"]
    mesh = build_mesh_for(spec)
    ell = np.asarray(spec["lengths"], float)
    if len(ell) != len(mesh.edges):
        raise ValueError(f"{spec['key']}: {len(ell)} lengths for {len(mesh.edges)} edges")
    n = len(mesh.boundary)
    if n != spec["n_b"]:
        raise ValueError(f"{spec['key']}: boundary {n} != n_b {spec['n_b']}")
    D = kuratowski(mesh, ell, cfg["steiner_k"])
    gx, gy, area_f = pl_gradients(mesh, ell, D)
    area = float(area_f.sum())
    I_pair = (gx * area_f[:, None]).T @ gy - (gy * area_f[:, None]).T @ gx
    J0 = continuum_pair_invariants(n)
    sign = 1.0 if float((I_pair * J0).sum()) >= 0 else -1.0
    bary = sub_centroids(cfg["quad_level"])
    q0 = len(bary)
    X = np.einsum("qk,fkn->fqn", bary, D[mesh.faces]).reshape(-1, n)
    fidx = np.repeat(np.arange(len(mesh.faces), dtype=np.int32), q0)
    u = sign * area_f[fidx] / q0
    gn = np.hypot(gx, gy)
    path = Path(cfg["cache_dir"]) / f"mesh_{spec['key']}.npz"
    np.savez(path, X=X, fidx=fidx, u=u, gx=gx, gy=gy, area_f=area_f, D=D,
             faces=mesh.faces.astype(np.int32))
    exp = spec.get("expected_mesh")
    return {
        "key": spec["key"], "label": spec["label"], "source": spec["source"],
        "genus": spec["genus"], "n_b": n, "path": str(path), "area": area,
        "area_over_2pi": area / TWO_PI, "reported_area": spec.get("reported_area"),
        "area_abs_diff_vs_reported": (abs(area - spec["reported_area"])
                                      if spec.get("reported_area") else None),
        "in_marathon_summary": spec.get("in_marathon_summary"),
        "mesh_matches_record": (None if not exp else
                                exp.get("F") == len(mesh.faces) and exp.get("V") ==
                                mesh.n_vertices),
        "faces": int(len(mesh.faces)), "vertices": int(mesh.n_vertices),
        "orientation_sign": sign,
        "boundary_row_max_error": float(np.abs(D[mesh.boundary] - tent_matrix(n)).max()),
        "stokes_constant_pairs_max_abs_error": float(np.abs(sign * I_pair - J0).max()),
        "max_pl_grad": float(gn.max()), "median_pl_grad": float(np.median(gn)),
        "area_fraction_grad_gt_1": float(area_f[(gn > 1 + 1e-9).any(1)].sum() / area),
        "quad_points": int(len(X)), "seconds": round(time.monotonic() - t0, 1),
    }


# ---------------------------------------------------------------------------
# Comass state sets (child): mesh states, hemisphere, admissible polytope samples
# ---------------------------------------------------------------------------


def hemisphere_states(n: int, n_lat: int, n_lon: int) -> np.ndarray:
    th = TWO_PI * np.arange(n) / n
    beta = np.linspace(0, np.pi / 2, n_lat + 1)
    lon = TWO_PI * (np.arange(n_lon) + 0.5) / n_lon
    bb, ll = np.meshgrid(beta, lon, indexing="ij")
    c = np.sin(bb.ravel())[:, None] * np.cos(ll.ravel()[:, None] - th[None, :])
    return np.arccos(np.clip(c, -1, 1))


def admissible_polytope(n: int, x_max: float) -> tuple[np.ndarray, np.ndarray]:
    """A x <= b for |x_i - x_j| <= d_ij, x_i + x_j >= d_ij, 0 <= x_i <= x_max."""
    d = tent_matrix(n)
    iu, ju = np.triu_indices(n, 1)
    P = len(iu)
    A = np.zeros((3 * P + 2 * n, n))
    r = np.arange(P)
    A[r, iu], A[r, ju] = 1.0, -1.0
    A[P + r, iu], A[P + r, ju] = -1.0, 1.0
    A[2 * P + r, iu], A[2 * P + r, ju] = -1.0, -1.0
    A[3 * P + np.arange(n), np.arange(n)] = -1.0
    A[3 * P + n + np.arange(n), np.arange(n)] = 1.0
    b = np.r_[d[iu, ju], d[iu, ju], -d[iu, ju], np.zeros(n), np.full(n, x_max)]
    return A, b


def admissible_states(n: int, count: int, seed: int, x_max: float, thin: int, chains: int,
                      burn: int, starts: np.ndarray) -> tuple[np.ndarray, dict]:
    """Vectorized hit-and-run in the admissible profile polytope (uniform target)."""
    A, b = admissible_polytope(n, x_max)
    nrm = np.linalg.norm(A, axis=1)
    res = linprog(np.r_[np.zeros(n), -1.0], A_ub=np.c_[A, nrm], b_ub=b,
                  bounds=[(None, None)] * n + [(0, None)], method="highs")
    xc, rad = res.x[:n], float(res.x[n])
    rng = np.random.default_rng(seed)
    pick = starts[rng.integers(len(starts), size=chains)] if len(starts) else np.tile(xc, (
        chains, 1))
    Xc = xc + 0.5 * (pick - xc)
    bad = (Xc @ A.T > b - 1e-12).any(1)
    Xc[bad] = xc
    out, steps, kept = [], 0, 0
    total = burn + thin * int(np.ceil(count / chains))
    for steps in range(total):
        U = rng.standard_normal((chains, n))
        U /= np.linalg.norm(U, axis=1, keepdims=True)
        AU = U @ A.T
        slack = b[None, :] - Xc @ A.T
        with np.errstate(divide="ignore", invalid="ignore"):
            ratio = slack / AU
        hi = np.where(AU > 1e-15, ratio, np.inf).min(1)
        lo = np.where(AU < -1e-15, ratio, -np.inf).max(1)
        t = lo + (hi - lo) * rng.random(chains)
        Xc = Xc + t[:, None] * U
        if steps >= burn and (steps - burn) % thin == 0:
            out.append(Xc.copy())
            kept += chains
    X = np.concatenate(out)[:count]
    viol = float(np.maximum(X @ A.T - b, 0).max())
    return X, {"chebyshev_radius": rad, "steps": steps + 1, "chains": chains,
               "max_constraint_violation": viol, "x_max": x_max}


def states_job(payload: dict, cfg: dict) -> dict:
    t0 = time.monotonic()
    n = payload["n"]
    Xs, verts = [], []
    for path in payload["mesh_paths"]:
        with np.load(path) as z:
            Xs.append(z["X"])
            verts.append(z["D"])
    mesh_states = np.unique(np.round(np.concatenate(Xs + verts), 12), axis=0)
    hemi = hemisphere_states(n, cfg["hemi_lat"], cfg["hemi_lon"])
    adm, info = admissible_states(n, cfg["admissible_states"], cfg["seed"] + 101 * n,
                                  cfg["admissible_x_max"], cfg["hr_thin"], cfg["hr_chains"],
                                  cfg["hr_burn"], np.concatenate(verts))
    adm_oos, info2 = admissible_states(n, 2 * cfg["admissible_states"],
                                       cfg["seed"] + 977 * n + 1, cfg["admissible_x_max"],
                                       cfg["hr_thin"], cfg["hr_chains"], cfg["hr_burn"],
                                       np.concatenate(verts))
    A, b = admissible_polytope(n, max(cfg["admissible_x_max"], float(mesh_states.max())))
    mesh_viol = float(np.maximum(mesh_states @ A.T - b, 0).max())
    path = Path(cfg["cache_dir"]) / f"states_n{n}.npz"
    np.savez(path, mesh=mesh_states, hemi=hemi, adm=adm, adm_oos=adm_oos)
    return {"n": n, "path": str(path), "mesh_states": int(len(mesh_states)),
            "hemisphere_states": int(len(hemi)), "admissible_states": int(len(adm)),
            "admissible_out_of_sample_states": int(len(adm_oos)),
            "mesh_states_max_polytope_violation": mesh_viol,
            "mesh_states_max_coordinate": float(mesh_states.max()),
            "hit_and_run": info, "hit_and_run_out_of_sample": info2,
            "seconds": round(time.monotonic() - t0, 1)}


# ---------------------------------------------------------------------------
# The parametrized 2-form
# ---------------------------------------------------------------------------


class Model:
    """theta = [c (K x M), log alpha (2), log beta (2), e (2 x R)]."""

    def __init__(self, n_modes: int, n_rbf: int, depth_tau: float, closed_only: bool):
        self.M, self.R, self.tau = n_modes, n_rbf, depth_tau
        self.closed_only = closed_only
        self.KM = K * n_modes
        self.P = self.KM + 4 + 2 * n_rbf
        self.mu = np.linspace(0.0, np.pi / 2, n_rbf)
        self.sig = (np.pi / 2) / max(n_rbf - 1, 1)

    def unpack(self, theta: np.ndarray):
        c = theta[:self.KM].reshape(K, self.M)
        alpha = np.exp(theta[self.KM:self.KM + 2])
        beta = np.exp(theta[self.KM + 2:self.KM + 4])
        e = theta[self.KM + 4:].reshape(2, self.R)
        return c, alpha, beta, e

    def compose(self, c: np.ndarray, shape: np.ndarray) -> np.ndarray:
        th = np.zeros(self.P)
        th[:self.KM] = np.asarray(c).ravel()
        th[self.KM:self.KM + len(shape)] = shape
        return th

    def shape_of(self, theta: np.ndarray) -> np.ndarray:
        return theta[self.KM:self.KM + self.n_shape].copy()

    @property
    def n_shape(self) -> int:
        return 4 if self.closed_only else 4 + 2 * self.R

    @property
    def active_channels(self) -> tuple[int, ...]:
        return (0, 1, 2, 3) if self.closed_only else tuple(range(K))

    def active_c_index(self) -> np.ndarray:
        return np.concatenate([np.arange(k * self.M, (k + 1) * self.M)
                               for k in self.active_channels])

    def frozen(self) -> np.ndarray:
        fz = np.zeros(self.P, bool)
        if self.closed_only:
            fz[4 * self.M:self.KM] = True
            fz[self.KM + 4:] = True
        return fz

    def shape_bounds(self) -> list[tuple[float, float]]:
        bnd = [LOG_SHAPE_BOUNDS] * 4
        if not self.closed_only:
            bnd += [(-2.0, 2.0)] * (2 * self.R)
        return bnd

    def bounds(self, c_box: float) -> list[tuple[float, float]]:
        fz = self.frozen()
        bnd = [(-c_box, c_box)] * self.KM + [LOG_SHAPE_BOUNDS] * 4 + [(-5.0, 5.0)] * (
            2 * self.R)
        return [(0.0, 0.0) if fz[i] else b for i, b in enumerate(bnd)]

    def rbf(self, d: np.ndarray):
        z = (d[:, None] - self.mu[None, :]) / self.sig
        B = np.exp(-0.5 * z * z)
        return B, -z / self.sig * B


class Grid:
    def __init__(self, n: int, M: int):
        self.n = n
        self.kappa = (24.0 / n) ** 2
        self.theta = TWO_PI * np.arange(n) / n
        sep = (np.arange(n)[None, :] - np.arange(n)[:, None]) % n
        m = np.arange(1, M + 1)
        self.S = np.sin(m[:, None, None] * TWO_PI * sep[None] / n)  # (M, n, n)


def fields(model: Model, prm, X: np.ndarray, deriv: bool) -> dict:
    """Channel profiles at states X (Q, n)."""
    _, alpha, beta, e = prm
    F = {"Phi": [], "dPhi": []}
    s = X[:, :, None] + X[:, None, :] - np.pi
    s2 = s * s
    del s
    for a in alpha:
        P = np.exp(-a * s2)
        F["Phi"].append(P)
        if deriv:
            F["dPhi"].append(-a * s2 * P)
    del s2
    t = X[:, :, None] - X[:, None, :]
    t2 = t * t
    del t
    for bb in beta:
        P = np.exp(-bb * t2)
        F["Phi"].append(P)
        if deriv:
            F["dPhi"].append(-bb * t2 * P)
    del t2
    if not model.closed_only:
        xm = X.min(1)
        z = np.exp(-(X - xm[:, None]) / model.tau)
        Z = z.sum(1)
        F["delta"] = xm - model.tau * np.log(Z)
        F["p"] = z / Z[:, None]
        F["B"], F["dB"] = model.rbf(F["delta"])
        F["psi"] = F["B"] @ e.T
        F["dpsi"] = F["dB"] @ e.T
    return F


def circulants(model: Model, prm, grid: Grid) -> np.ndarray:
    return np.einsum("km,mij->kij", prm[0], grid.S)


def build_W(model: Model, F: dict, A: np.ndarray, kappa: float) -> np.ndarray:
    W = F["Phi"][0] * A[0]
    for k in (1, 2, 3):
        W += F["Phi"][k] * A[k]
    if not model.closed_only:
        for d in (0, 1):
            if np.any(A[4 + d]):
                W += F["psi"][:, d, None, None] * A[4 + d]
    W *= kappa
    return W


def accumulate(model: Model, grid: Grid, F: dict, A: np.ndarray, G: np.ndarray,
               out: np.ndarray, deriv: bool) -> None:
    """out += sum_q <G_q, dW(x_q)/dtheta> (G already carries all weights)."""
    M, KM, kap, S = model.M, model.KM, grid.kappa, grid.S
    for k in range(4):
        H = np.einsum("qij,qij->ij", G, F["Phi"][k])
        out[k * M:(k + 1) * M] += kap * np.einsum("ij,mij->m", H, S)
        if deriv:
            Hd = np.einsum("qij,qij->ij", G, F["dPhi"][k])
            out[KM + k] += kap * float((Hd * A[k]).sum())
    if not model.closed_only:
        R = model.R
        for d in (0, 1):
            Hp = np.einsum("q,qij->ij", F["psi"][:, d], G)
            out[(4 + d) * M:(5 + d) * M] += kap * np.einsum("ij,mij->m", Hp, S)
            h = np.einsum("qij,ij->q", G, A[4 + d])
            out[KM + 4 + d * R:KM + 4 + (d + 1) * R] += kap * (F["B"].T @ h)


def closedness(model: Model, grid: Grid, F: dict, A: np.ndarray, a: np.ndarray,
               out: np.ndarray | None):
    """N_q = |d omega(x_q)|^2 (Frobenius on 3-forms); returns sum_q a_q N_q (and grad)."""
    if model.closed_only:
        return 0.0, np.zeros(len(a))
    kap, M, KM, R = grid.kappa, model.M, model.KM, model.R
    V = kap * (F["dpsi"][:, 0, None, None] * A[4] + F["dpsi"][:, 1, None, None] * A[5])
    p = F["p"]
    pp = (p * p).sum(1)
    Vp = np.einsum("qi,qij->qj", p, V)
    N = pp * 0.5 * (V * V).sum((1, 2)) - (Vp * Vp).sum(1)
    if out is not None:
        dN = pp[:, None, None] * V - 2.0 * p[:, :, None] * Vp[:, None, :]
        dN *= a[:, None, None]
        for d in (0, 1):
            Hc = np.einsum("q,qij->ij", F["dpsi"][:, d], dN)
            out[(4 + d) * M:(5 + d) * M] += kap * np.einsum("ij,mij->m", Hc, grid.S)
            h = np.einsum("qij,ij->q", dN, A[4 + d])
            out[KM + 4 + d * R:KM + 4 + (d + 1) * R] += kap * (F["dB"].T @ h)
    return float(a @ N), N


# ---------------------------------------------------------------------------
# Passes over meshes (rank-1 duals) and over comass states (eigenvector duals)
# ---------------------------------------------------------------------------


def surface_pass(model, prm, grid, md, A, chunk, grad_mode=None, coef=None,
                 pen_weight=None):
    """Integral I = sum_q u_q rho_q, per-point rho_q = gx^T W(x_q) gy.

    grad_mode: None | "integral" (gradient of I) | "coef" (gradient of sum_q coef_q rho_q).
    pen_weight: per-point weights a_q for the closedness functional (or None).
    """
    X, u = md["X"], md["u"]
    fidx = md.get("fidx")
    Q = len(X)
    rho = np.empty(Q)
    g = np.zeros(model.P) if grad_mode else None
    gp = np.zeros(model.P) if (pen_weight is not None and grad_mode) else None
    pen = 0.0
    deriv = grad_mode is not None
    for s0 in range(0, Q, chunk):
        sl = slice(s0, min(Q, s0 + chunk))
        F = fields(model, prm, X[sl], deriv)
        W = build_W(model, F, A, grid.kappa)
        if fidx is None:
            gxq, gyq = md["gx"][sl], md["gy"][sl]
        else:
            gxq, gyq = md["gx"][fidx[sl]], md["gy"][fidx[sl]]
        rho[sl] = np.einsum("qi,qij,qj->q", gxq, W, gyq)
        del W
        if grad_mode:
            w = u[sl] if grad_mode == "integral" else coef[sl]
            G = w[:, None, None] * gxq[:, :, None] * gyq[:, None, :]
            accumulate(model, grid, F, A, G, g, deriv=True)
            del G
        if pen_weight is not None:
            val, _ = closedness(model, grid, F, A, pen_weight[sl], gp)
            pen += val
        del F
    return float(u @ rho), rho, g, pen, gp


def comass_values(model, prm, grid, X, A, chunk, vectors: bool):
    n = grid.n
    Q = len(X)
    c = np.empty(Q)
    Z = np.empty((Q, n), complex) if vectors else None
    for s0 in range(0, Q, chunk):
        sl = slice(s0, min(Q, s0 + chunk))
        F = fields(model, prm, X[sl], deriv=False)
        W = build_W(model, F, A, grid.kappa)
        del F
        if vectors:
            w, V = np.linalg.eigh(-1j * W)
            c[sl] = 0.5 * n * w[:, -1]
            Z[sl] = V[:, :, -1]
        else:
            lam = np.linalg.eigvalsh(np.einsum("qij,qkj->qik", W, W))[:, -1]
            c[sl] = 0.5 * n * np.sqrt(np.maximum(lam, 0.0))
        del W
    return c, Z


def eig_dual(Z: np.ndarray, n: int) -> np.ndarray:
    """G_ij = (n/2) Im(conj(z_i) z_j) = d c / d W_ij at a simple top eigenvalue."""
    return 0.5 * n * np.imag(np.conj(Z)[:, :, None] * Z[:, None, :])


def comass_grad(model, prm, grid, X, A, Z, coef, chunk) -> np.ndarray:
    g = np.zeros(model.P)
    for s0 in range(0, len(X), chunk):
        sl = slice(s0, min(len(X), s0 + chunk))
        F = fields(model, prm, X[sl], deriv=True)
        G = coef[sl, None, None] * eig_dual(Z[sl], grid.n)
        accumulate(model, grid, F, A, G, g, deriv=True)
        del F, G
    return g


def cut_rows(model, prm, grid, X, Z, chunk) -> np.ndarray:
    """Rows r with c_z(x) = <r, c_active> for the fixed unit vectors z (linear in c)."""
    M, kap, S = model.M, grid.kappa, grid.S
    act = model.active_channels
    out = np.zeros((len(X), len(act), M))
    for s0 in range(0, len(X), chunk):
        sl = slice(s0, min(len(X), s0 + chunk))
        F = fields(model, prm, X[sl], deriv=False)
        G = eig_dual(Z[sl], grid.n)
        GS = None
        for a_i, k in enumerate(act):
            if k < 4:
                out[sl, a_i] = kap * np.einsum("qij,mij->qm", G * F["Phi"][k], S)
            else:
                if GS is None:
                    GS = kap * np.einsum("qij,mij->qm", G, S)
                out[sl, a_i] = F["psi"][:, k - 4, None] * GS
        del F, G
    return out.reshape(len(X), -1)


def pnorm(c: np.ndarray, p: float):
    cm = float(c.max())
    if cm <= 0:
        return 0.0, np.zeros_like(c)
    r = c / cm
    C = cm * float((r ** p).sum()) ** (1.0 / p)
    return C, (c / C) ** (p - 1)


# ---------------------------------------------------------------------------
# The optimization problem (lives in one restart process)
# ---------------------------------------------------------------------------


class Problem:
    def __init__(self, cfg: dict, model: Model, meshes_meta: list[dict],
                 states_meta: dict, rng: np.random.Generator, deadline: float,
                 chunk_mb: float):
        self.cfg, self.model, self.rng, self.deadline = cfg, model, rng, deadline
        self.groups = {}
        for n in sorted({m["n_b"] for m in meshes_meta}):
            grid = Grid(n, model.M)
            mds = []
            for m in meshes_meta:
                if m["n_b"] != n:
                    continue
                with np.load(m["path"]) as z:
                    md = {k: z[k] for k in ("X", "fidx", "u", "gx", "gy")}
                md.update({"key": m["key"], "label": m["label"], "genus": m["genus"],
                           "area": m["area"]})
                md["pen_w"] = np.abs(md["u"]) / np.abs(md["u"]).sum()
                mds.append(md)
            with np.load(states_meta[str(n)]["path"]) as z:
                sets = {k: z[k] for k in ("mesh", "hemi", "adm", "adm_oos")}
            region = cfg["comass_region"].split("+")
            allX = np.concatenate([sets[{"mesh": "mesh", "hemi": "hemi",
                                         "admissible": "adm"}[r]] for r in region])
            seed_idx = self.rng.choice(len(allX), size=min(cfg["lp_seed_states"],
                                                         len(allX)), replace=False)
            self.groups[n] = {"grid": grid, "meshes": mds, "sets": sets, "X": allX,
                              "ws": np.arange(0), "seed_idx": seed_idx,
                              "chunk": chunk_rows(n, chunk_mb)}
        self.warm_cuts: dict[int, list[tuple[int, np.ndarray]]] = {n: [] for n in self.groups}
        self.best = {"hard_ws": -np.inf, "theta": None}
        self.evals = 0

    def check_time(self):
        if time.monotonic() > self.deadline:
            raise _TimeUp()

    # -- stage A: exact LP in the linear weights for fixed shapes ------------
    def lp_for_shape(self, shape: np.ndarray) -> tuple[float, np.ndarray, dict]:
        cfg, model = self.cfg, self.model
        self.check_time()
        theta0 = model.compose(np.zeros((K, model.M)), shape)
        prm = model.unpack(theta0)
        act = model.active_c_index()
        Gm, mesh_group = [], []
        for n, gr in self.groups.items():
            A = np.zeros((K, n, n))
            for md in gr["meshes"]:
                _, _, g, _, _ = surface_pass(model, prm, gr["grid"], md, A, gr["chunk"],
                                             grad_mode="integral")
                Gm.append(g[act])
                mesh_group.append(n)
        Gm = np.array(Gm)
        rows = []
        for n, gr in self.groups.items():
            th = gr["grid"].theta
            Zf = []
            for m in range(1, n // 2):
                z = np.exp(1j * m * th) / np.sqrt(n)
                Zf += [z, np.conj(z)]
            Zf = np.array(Zf)
            Xs = gr["X"][gr["seed_idx"]]
            Xr = np.repeat(Xs, len(Zf), axis=0)
            Zr = np.tile(Zf, (len(Xs), 1))
            rows.append(cut_rows(model, prm, gr["grid"], Xr, Zr, gr["chunk"]))
            if self.warm_cuts[n]:
                idx = np.array([i for i, _ in self.warm_cuts[n]])
                Zw = np.array([z for _, z in self.warm_cuts[n]])
                rows.append(cut_rows(model, prm, gr["grid"], gr["X"][idx], Zw, gr["chunk"]))
        rows = list(np.concatenate(rows))
        box = cfg["lp_box"]
        nv = len(act)
        info = {"rounds": 0, "cuts": 0}
        c_act = np.zeros(nv)
        C = {}
        for rnd in range(cfg["lp_rounds"]):
            self.check_time()
            info["rounds"] = rnd + 1
            A_ub = np.vstack([np.hstack([-Gm, np.ones((len(Gm), 1))]),
                              np.hstack([np.array(rows), np.zeros((len(rows), 1))])])
            b_ub = np.r_[np.zeros(len(Gm)), np.ones(len(rows))]
            res = linprog(np.r_[np.zeros(nv), -1.0], A_ub=A_ub, b_ub=b_ub,
                          bounds=[(-box, box)] * nv + [(None, None)], method="highs")
            if res.status != 0:
                info["lp_status"] = int(res.status)
                break
            c_act = res.x[:nv]
            theta = theta0.copy()
            theta[act] = c_act
            prm_c = model.unpack(theta)
            new_cuts, worst = 0, 0.0
            for n, gr in self.groups.items():
                A = circulants(model, prm_c, gr["grid"])
                ws = self.ws_for_stage_a(n)
                cv, Z = comass_values(model, prm_c, gr["grid"], gr["X"][ws], A, gr["chunk"],
                                      vectors=True)
                C[n] = float(cv.max())
                worst = max(worst, C[n])
                bad = np.argsort(cv)[::-1][:cfg["cuts_per_round"]]
                bad = bad[cv[bad] > 1 + cfg["lp_tol"]]
                if len(bad):
                    rows += list(cut_rows(model, prm, gr["grid"], gr["X"][ws[bad]], Z[bad],
                                          gr["chunk"]))
                    self.warm_cuts[n] += [(int(ws[b]), Z[b]) for b in bad]
                    self.warm_cuts[n] = self.warm_cuts[n][-cfg["warm_cuts"]:]
                    new_cuts += len(bad)
            info["cuts"] += new_cuts
            if worst <= 1 + cfg["lp_tol"]:
                break
        vals = Gm @ c_act
        ratio = np.array([v / max(C.get(n, 1.0), 1e-300) for v, n in zip(vals, mesh_group)])
        value = float(ratio.min())
        c_full = np.zeros(model.KM)
        c_full[act] = c_act
        info.update({"value": value, "comass_ws": C})
        return value, c_full.reshape(K, model.M), info

    def ws_for_stage_a(self, n: int) -> np.ndarray:
        gr = self.groups[n]
        if "ws_a" not in gr:
            m = min(self.cfg["ws_size_stage_a"], len(gr["X"]))
            gr["ws_a"] = np.sort(self.rng.choice(len(gr["X"]), size=m, replace=False))
        return gr["ws_a"]

    # -- stage B: smooth surrogate with analytic gradient --------------------
    def objective(self, theta: np.ndarray):
        cfg, model = self.cfg, self.model
        self.check_time()
        self.evals += 1
        prm = model.unpack(theta)
        Ivals, Igrads, groups_of, Cs, gCs = [], [], [], {}, {}
        pen_total, gpen_total = 0.0, np.zeros(model.P)
        hard_C = {}
        lam = cfg["closed_penalty"] if not model.closed_only else 0.0
        for n, gr in self.groups.items():
            A = circulants(model, prm, gr["grid"])
            rhos, pen_n, gpen_n = [], 0.0, np.zeros(model.P)
            for md in gr["meshes"]:
                I, rho, g, pen, gp = surface_pass(
                    model, prm, gr["grid"], md, A, gr["chunk"], grad_mode="integral",
                    pen_weight=md["pen_w"] / len(gr["meshes"]) if lam > 0 else None)
                Ivals.append(I)
                Igrads.append(g)
                groups_of.append(n)
                rhos.append(rho)
                if lam > 0:
                    pen_n += pen
                    gpen_n += gp
            if cfg["normalize"] == "comass":
                ws = gr["ws"]
                cv, Z = comass_values(model, prm, gr["grid"], gr["X"][ws], A, gr["chunk"],
                                      vectors=True)
                C, w = pnorm(cv, cfg["pnorm"])
                gC = comass_grad(model, prm, gr["grid"], gr["X"][ws], A, Z, w, gr["chunk"])
                hard_C[n] = float(cv.max())
            else:  # face-density normalization (reported as empirical only)
                allr = np.concatenate(rhos)
                C, w = pnorm(np.abs(allr), cfg["pnorm"])
                gC = np.zeros(model.P)
                off = 0
                for md, rho in zip(gr["meshes"], rhos):
                    coef = w[off:off + len(rho)] * np.sign(rho)
                    off += len(rho)
                    _, _, g, _, _ = surface_pass(model, prm, gr["grid"], md, A, gr["chunk"],
                                                 grad_mode="coef", coef=coef)
                    gC += g
                hard_C[n] = float(np.abs(allr).max())
            Cs[n], gCs[n] = C, gC
            if lam > 0:
                pen_total += lam * pen_n / C**2
                gpen_total += lam * (gpen_n / C**2 - 2 * pen_n * gC / C**3)
        Iv = np.array(Ivals)
        Cv = np.array([Cs[n] for n in groups_of])
        r = Iv / Cv
        tau = cfg["softmin_tau"]
        m = r.min()
        ex = np.exp(-(r - m) / tau)
        smin = m - tau * np.log(ex.sum())
        pi = ex / ex.sum()
        grad = np.zeros(model.P)
        for k, n in enumerate(groups_of):
            grad -= pi[k] * (Igrads[k] / Cs[n] - Iv[k] * gCs[n] / Cs[n] ** 2)
        f = -smin + pen_total
        grad += gpen_total
        if not model.closed_only:
            KM, R = model.KM, model.R
            e = theta[KM + 4:].reshape(2, R)
            nn = (e * e).sum(1)
            f += cfg["gauge_reg"] * float(((nn - 1) ** 2).sum())
            grad[KM + 4:] += (cfg["gauge_reg"] * 4 * (nn - 1)[:, None] * e).ravel()
        grad[model.frozen()] = 0.0
        hard = float(min(I / hard_C[n] for I, n in zip(Ivals, groups_of)))
        if hard > self.best["hard_ws"]:
            self.best = {"hard_ws": hard, "theta": theta.copy(), "smooth": float(smin)}
        self.last = {"smooth_bound": float(smin), "hard_ws_bound": hard,
                     "penalty": float(pen_total)}
        return float(f), grad

    def init_working_sets(self, theta: np.ndarray) -> dict:
        prm = self.model.unpack(theta)
        out = {}
        for n, gr in self.groups.items():
            A = circulants(self.model, prm, gr["grid"])
            cv, _ = comass_values(self.model, prm, gr["grid"], gr["X"], A, gr["chunk"],
                                  vectors=False)
            gr["ws"] = np.sort(np.argsort(cv)[::-1][:self.cfg["ws_size"]])
            out[n] = {"max_comass_all": float(cv.max()), "ws": int(len(gr["ws"]))}
        return out

    def sweep(self, theta: np.ndarray) -> dict:
        """Full cutting-plane sweep: add states whose comass exceeds the WS max."""
        prm = self.model.unpack(theta)
        added, out = 0, {}
        for n, gr in self.groups.items():
            self.check_time()
            A = circulants(self.model, prm, gr["grid"])
            cv, _ = comass_values(self.model, prm, gr["grid"], gr["X"], A, gr["chunk"],
                                  vectors=False)
            cws = float(cv[gr["ws"]].max()) if len(gr["ws"]) else 0.0
            viol = np.flatnonzero(cv > cws * (1 + self.cfg["lp_tol"]))
            viol = viol[np.argsort(cv[viol])[::-1][:self.cfg["ws_add"]]]
            gr["ws"] = np.union1d(gr["ws"], viol)
            added += len(viol)
            out[n] = {"max_all": float(cv.max()), "max_ws": cws, "added": int(len(viol)),
                      "ws": int(len(gr["ws"]))}
        out["added_total"] = added
        return out

    # -- hard evaluation on explicit state sets -------------------------------
    def hard_eval(self, theta: np.ndarray, sets=("mesh", "hemi", "adm"),
                  extra: dict | None = None) -> dict:
        model = self.model
        prm = model.unpack(theta)
        res = {"groups": {}, "meshes": []}
        for n, gr in self.groups.items():
            A = circulants(model, prm, gr["grid"])
            by_set = {}
            for s in sets:
                cv, _ = comass_values(model, prm, gr["grid"], gr["sets"][s], A, gr["chunk"],
                                      vectors=False)
                by_set[s] = float(cv.max())
            for name, Xe in (extra or {}).get(n, {}).items():
                cv, _ = comass_values(model, prm, gr["grid"], Xe, A, gr["chunk"],
                                      vectors=False)
                by_set[name] = float(cv.max())
            C = max(by_set[s] for s in sets)
            rho_max, dsum, asum = 0.0, 0.0, 0.0
            for md in gr["meshes"]:
                I, rho, _, pen, _ = surface_pass(model, prm, gr["grid"], md, A, gr["chunk"],
                                                 pen_weight=md["pen_w"])
                rho_max = max(rho_max, float(np.abs(rho).max()))
                dsum += pen
                asum += 1
                res["meshes"].append({"key": md["key"], "label": md["label"],
                                      "genus": md["genus"], "n_b": n, "area": md["area"],
                                      "integral": I, "max_abs_face_density": float(
                                          np.abs(rho).max())})
            res["groups"][str(n)] = {"comass_by_set": by_set, "comass_region": C,
                                     "max_abs_face_density": rho_max,
                                     "rms_d_omega_over_comass": float(
                                         np.sqrt(dsum / max(asum, 1)) / C) if C > 0 else None}
        for m in res["meshes"]:
            g = res["groups"][str(m["n_b"])]
            m["bound_comass"] = m["integral"] / g["comass_region"]
            m["bound_comass_mesh_states_only"] = m["integral"] / g["comass_by_set"]["mesh"]
            m["bound_face_density"] = m["integral"] / g["max_abs_face_density"]
            m["integral_over_area_comass_normalized"] = m["bound_comass"] / m["area"]
        bc = np.array([m["bound_comass"] for m in res["meshes"]])
        bf = np.array([m["bound_face_density"] for m in res["meshes"]])
        res["bound"] = float(bc.min())
        res["bound_mesh_states_only"] = float(min(m["bound_comass_mesh_states_only"]
                                                  for m in res["meshes"]))
        res["bound_face_density_empirical"] = float(bf.min())
        res["bound_muH"] = res["bound"] * MUH_PER_RIEMANN
        res["bound_over_2pi"] = res["bound"] / TWO_PI
        res["bound_over_14zeta3_over_pi"] = res["bound"] / FOURTEEN_ZETA3_OVER_PI
        per_genus = {}
        for g in sorted({m["genus"] for m in res["meshes"]}):
            sel = [m for m in res["meshes"] if m["genus"] == g]
            b = min(m["bound_comass"] for m in sel)
            per_genus[str(g)] = {
                "meshes": len(sel), "bound_riemannian": b, "bound_muH": b * MUH_PER_RIEMANN,
                "bound_over_2pi": b / TWO_PI,
                "bound_face_density_empirical": min(m["bound_face_density"] for m in sel),
                "min_area": min(m["area"] for m in sel),
                "by_n_b": {str(n): min(m["bound_comass"] for m in sel if m["n_b"] == n)
                           for n in sorted({m["n_b"] for m in sel})}}
        res["per_genus"] = per_genus
        spread = {}
        for n in self.groups:
            v = [m["integral"] for m in res["meshes"] if m["n_b"] == n]
            spread[str(n)] = {"min": min(v), "max": max(v),
                              "relative_spread": (max(v) - min(v)) / max(abs(max(v)), 1e-300)}
        res["cross_mesh_integral_spread"] = spread
        return res


# ---------------------------------------------------------------------------
# Job: one restart (child)
# ---------------------------------------------------------------------------


def restart_job(payload: dict, cfg: dict) -> dict:
    t_start = time.monotonic()
    r = payload["restart"]
    budget = payload.get("budget_s", cfg["restart_budget_s"])
    deadline = t_start + budget
    opt, family = RESTART_MODES[r % len(RESTART_MODES)]
    rng = np.random.default_rng(cfg["seed"] + 7919 * r)
    model = Model(cfg["modes"], cfg["rbf"], cfg["depth_tau"], family == "closed")
    prob = Problem(cfg, model, payload["meshes"], payload["states"], rng,
                   deadline, payload.get("chunk_mb", cfg["chunk_mb"]))
    tele = {"restart": r, "optimizer": opt, "family": family, "parameters": model.P,
            "free_parameters": int((~model.frozen()).sum()), "stage_a": {}, "stage_b": {}}

    # ---- stage A: shapes by DE / Powell, linear weights by the cutting-plane LP
    prob.deadline = t_start + cfg["stage_a_fraction"] * budget
    best_a = {"value": -np.inf}
    hist = []

    def fa(shape):
        v, c, info = prob.lp_for_shape(np.asarray(shape, float))
        hist.append({"t": round(time.monotonic() - t_start, 1), "value": v,
                     "rounds": info["rounds"], "cuts": info["cuts"]})
        if v > best_a["value"]:
            best_a.update({"value": v, "shape": np.array(shape, float), "c": c,
                           "info": info})
        return -v

    sb = model.shape_bounds()
    if r == 0 or (opt == "powell" and r < 4):  # near-constant start (alpha, beta -> 0)
        x0 = np.array([LOG_SHAPE_BOUNDS[0] + 0.5] * 4 + [0.0] * (len(sb) - 4))
        if not model.closed_only:
            x0[4::model.R] = 1.0  # psi = first RBF (delta near 0)
    else:
        x0 = np.array([rng.uniform(lo, hi) for lo, hi in sb])
    try:
        fa(x0)
        if opt == "de":
            differential_evolution(
                fa, sb, popsize=cfg["de_popsize"], maxiter=cfg["de_maxiter"], tol=0.0,
                seed=int(rng.integers(2**31)), polish=False, init="sobol",
                updating="immediate", x0=x0,
                callback=lambda *a, **k: time.monotonic() > prob.deadline)
        else:
            minimize(fa, x0, method="Powell", bounds=sb,
                     options={"maxfev": cfg["powell_maxfev"], "xtol": 1e-4, "ftol": 1e-7})
    except _TimeUp:
        tele["stage_a"]["timed_out"] = True
    tele["stage_a"].update({"evaluations": len(hist), "best_value": best_a["value"],
                            "history": hist[-400:],
                            "seconds": round(time.monotonic() - t_start, 1)})
    if not np.isfinite(best_a["value"]):
        raise RuntimeError("stage A produced no evaluation")
    theta = model.compose(best_a["c"], best_a["shape"])

    # ---- gradient check (finite differences of the smooth surrogate)
    prob.deadline = deadline
    prob.init_working_sets(theta)
    if cfg["grad_check"]:
        try:
            f0, g0 = prob.objective(theta)
            free = np.flatnonzero(~model.frozen())
            pick = rng.choice(free, size=min(6, len(free)), replace=False)
            chk = []
            for i in pick:
                h = 1e-6 * max(1.0, abs(theta[i]))
                tp, tm = theta.copy(), theta.copy()
                tp[i] += h
                tm[i] -= h
                fd = (prob.objective(tp)[0] - prob.objective(tm)[0]) / (2 * h)
                chk.append({"index": int(i), "analytic": float(g0[i]), "fd": float(fd),
                            "rel_err": float(abs(fd - g0[i]) / max(1e-12, abs(fd),
                                                                    abs(g0[i])))})
            tele["gradient_check"] = chk
        except _TimeUp:
            pass

    # ---- stage B: L-BFGS-B with cutting-plane rounds
    rounds = []
    try:
        for rnd in range(cfg["rounds_b"]):
            t0 = time.monotonic()
            res = minimize(prob.objective, theta, jac=True, method="L-BFGS-B",
                           bounds=model.bounds(cfg["c_box"]),
                           options={"maxiter": cfg["lbfgs_maxiter"], "maxcor": 30,
                                    "ftol": 1e-12, "gtol": 1e-9})
            theta = res.x if prob.best["theta"] is None else prob.best["theta"]
            sw = prob.sweep(theta)
            rounds.append({"round": rnd, "nit": int(res.nit), "nfev": int(res.nfev),
                           "message": str(res.message), **prob.last,
                           "best_hard_ws": prob.best["hard_ws"], "sweep": sw,
                           "seconds": round(time.monotonic() - t0, 1)})
            prob.best["hard_ws"] = -np.inf  # WS grew: re-rank on the new working set
            if sw["added_total"] == 0:
                break
    except _TimeUp:
        tele["stage_b"]["timed_out"] = True
        if prob.best["theta"] is not None:
            theta = prob.best["theta"]
    tele["stage_b"].update({"rounds": rounds, "objective_evaluations": prob.evals})

    # ---- hard evaluation (no deadline: bounded work)
    prob.deadline = float("inf")
    hard = prob.hard_eval(theta)
    a_only = prob.hard_eval(model.compose(best_a["c"], best_a["shape"]))
    tele.update({"theta": theta.tolist(), "result": hard,
                 "stage_a_hard_bound": a_only["bound"],
                 "formula": formula_string(model, theta),
                 "seconds": round(time.monotonic() - t_start, 1)})
    return tele


# ---------------------------------------------------------------------------
# Boundary flux (Stokes) for the closed channels; hemisphere integral
# ---------------------------------------------------------------------------


def boundary_flux_closed(model: Model, theta: np.ndarray, n: int, n_t=8, n_s=24) -> float:
    """int over the boundary polygon of sum_{i<j} G_ij(x_i, x_j) dx_j, channels 0-3."""
    c, alpha, beta, _ = model.unpack(theta)
    grid = Grid(n, model.M)
    A = np.einsum("km,mij->kij", c, grid.S)
    T = tent_matrix(n)
    Tn = np.roll(T, -1, axis=0)
    tg, tw = np.polynomial.legendre.leggauss(n_t)
    tg, tw = 0.5 * (tg + 1), 0.5 * tw
    sg, sw = np.polynomial.legendre.leggauss(n_s)
    sg, sw = 0.5 * (sg + 1), 0.5 * sw
    upper = np.triu(np.ones((n, n), bool), 1)
    flux = 0.0
    for k in range(n):
        dx = Tn[k] - T[k]
        for t, wt in zip(tg, tw):
            x = T[k] + t * dx
            s = x[None, :, None] * sg[:, None, None]  # (n_s, n, 1): s along [0, x_i]
            v = x[None, None, :]
            Wint = np.zeros((n, n))
            for kk, a in enumerate(alpha):
                Wint += A[kk] * (sw[:, None, None] * np.exp(-a * (s + v - np.pi) ** 2)).sum(0)
            for kk, b in enumerate(beta):
                Wint += A[2 + kk] * (sw[:, None, None] * np.exp(-b * (s - v) ** 2)).sum(0)
            G = x[:, None] * Wint  # int_0^{x_i} W_ij(s, x_j) ds
            flux += wt * float((G * dx[None, :])[upper].sum())
    return grid.kappa * flux


def hemisphere_data(n: int, n_beta: int, n_lon: int) -> dict:
    from conjecture_discovery import continuum_pair_invariants
    th = TWO_PI * np.arange(n) / n
    bg, bw = np.polynomial.legendre.leggauss(n_beta)
    beta = 0.25 * np.pi * (bg + 1)
    bw = 0.25 * np.pi * bw
    lon = TWO_PI * (np.arange(n_lon) + 0.5) / n_lon
    bb, ll = np.meshgrid(beta, lon, indexing="ij")
    wq = (bw[:, None] * np.full(n_lon, TWO_PI / n_lon)[None, :]).ravel()
    bb, ll = bb.ravel(), ll.ravel()
    cdl = np.cos(ll[:, None] - th[None, :])
    c = np.sin(bb)[:, None] * cdl
    s = np.sqrt(np.maximum(1 - c * c, 1e-30))
    X = np.arccos(np.clip(c, -1, 1))
    gx = -np.cos(bb)[:, None] * cdl / s  # d x / d beta
    gy = np.sin(bb)[:, None] * np.sin(ll[:, None] - th[None, :]) / s  # d x / d lambda
    I_pair = (gx * wq[:, None]).T @ gy - (gy * wq[:, None]).T @ gx
    J0 = continuum_pair_invariants(n)
    sign = 1.0 if float((I_pair * J0).sum()) >= 0 else -1.0
    area = float((wq * np.sin(bb)).sum())
    return {"X": X, "gx": gx, "gy": gy, "u": sign * wq, "fidx": None, "sign": sign,
            "area_check": area, "stokes_constant_pairs_max_abs_error": float(
                np.abs(sign * I_pair - J0).max())}


# ---------------------------------------------------------------------------
# Symbolic / analytic approximation of the winning kernel
# ---------------------------------------------------------------------------


def formula_string(model: Model, theta: np.ndarray, top: int = 4) -> str:
    c, alpha, beta, e = model.unpack(theta)
    parts = []
    for k in model.active_channels:
        if not np.any(c[k]):
            continue
        idx = np.argsort(np.abs(c[k]))[::-1][:top]
        ang = " + ".join(f"{c[k, i]:+.4g} sin({i + 1}t)" for i in sorted(idx)
                         if abs(c[k, i]) > 1e-9)
        if k in PROX:
            prof = f"exp(-{alpha[k]:.4g} (x_i + x_j - pi)^2)"
        elif k in BAL:
            prof = f"exp(-{beta[k - 2]:.4g} (x_i - x_j)^2)"
        else:
            coef = ", ".join(f"{v:+.3g}" for v in e[k - 4])
            prof = f"psi_{k - 4}(delta), RBF coeffs [{coef}]"
        parts.append(f"[{ang}] * {prof}")
    return ("W_ij(x) = (24/n)^2 * { " + "  +  ".join(parts) +
            " },  t = theta_j - theta_i,  delta = softmin_m x_m")


def stlsq(Phi: np.ndarray, y: np.ndarray, names: list[str], thr: float,
          iters: int = 10) -> dict:
    scale = np.linalg.norm(Phi, axis=0)
    scale[scale == 0] = 1.0
    P = Phi / scale
    w = np.linalg.lstsq(P, y, rcond=None)[0]
    for _ in range(iters):
        small = np.abs(w) < thr * np.abs(w).max()
        w[small] = 0.0
        big = ~small
        if not big.any():
            break
        w[big] = np.linalg.lstsq(P[:, big], y, rcond=None)[0]
    w = w / scale
    resid = y - Phi @ w
    r2 = 1 - float(resid @ resid) / max(float(((y - y.mean()) ** 2).sum()), 1e-300)
    terms = [{"term": nm, "coef": float(v)} for nm, v in zip(names, w) if v != 0]
    terms.sort(key=lambda t: -abs(t["coef"]))
    return {"terms": terms, "r2": r2, "n_terms": len(terms)}


def symbolic_summary(model: Model, theta: np.ndarray, X: np.ndarray, n: int,
                     rng: np.random.Generator) -> dict:
    c, alpha, beta, e = model.unpack(theta)
    out = {"channels": {}}
    m = np.arange(1, model.M + 1)
    for k in model.active_channels:
        ck = c[k]
        en = ck**2
        tot = float(en.sum())
        if tot == 0:
            continue
        order = np.argsort(en)[::-1]
        cum = np.cumsum(en[order]) / tot
        keep = order[:int(np.searchsorted(cum, 0.99) + 1)]
        nz = np.abs(ck) > 1e-3 * np.abs(ck).max()
        fit = None
        if nz.sum() >= 3:
            sl, ic = np.polyfit(np.log(m[nz]), np.log(np.abs(ck[nz])), 1)
            fit = {"amplitude": float(np.exp(ic)), "power": float(-sl),
                   "amplitude_recognized": recognize(float(np.exp(ic))),
                   "power_recognized": recognize(float(-sl))}
        ch = {"sine_coefficients": ck.tolist(),
              "modes_for_99pct_energy": sorted(int(i + 1) for i in keep),
              "odd_mode_energy_fraction": float(en[0::2].sum() / tot),
              "power_law_fit_abs_c_m": fit}
        if k in PROX:
            ch["alpha"] = float(alpha[k])
            ch["width_1_over_sqrt_alpha"] = float(1 / np.sqrt(alpha[k]))
            ch["alpha_recognized"] = recognize(float(alpha[k]))
        elif k in BAL:
            ch["beta"] = float(beta[k - 2])
            ch["width_1_over_sqrt_beta"] = float(1 / np.sqrt(beta[k - 2]))
            ch["beta_recognized"] = recognize(float(beta[k - 2]))
        else:
            dg = np.linspace(0, np.pi / 2, 41)
            B, _ = model.rbf(dg)
            psi = B @ e[k - 4]
            ch["psi_on_grid"] = {"delta": dg.tolist(), "psi": psi.tolist()}
            ch["psi_quadratic_fit"] = np.polyfit(dg, psi, 2).tolist()
        out["channels"][CHANNEL_NAMES[k]] = ch
    # sparse regression of the effective kernel K = W_ij / kappa over sampled (pair, state)
    grid = Grid(n, model.M)
    prm = model.unpack(theta)
    A = circulants(model, prm, grid)
    sel = X[rng.choice(len(X), size=min(400, len(X)), replace=False)]
    F = fields(model, prm, sel, deriv=False)
    W = build_W(model, F, A, grid.kappa) / grid.kappa
    iu, ju = np.triu_indices(n, 1)
    tt = (grid.theta[ju] - grid.theta[iu])[None, :].repeat(len(sel), 0).ravel()
    s = (sel[:, iu] + sel[:, ju] - np.pi).ravel()
    dd = (sel[:, iu] - sel[:, ju]).ravel()
    dl = np.repeat(sel.min(1), len(iu))
    y = W[:, iu, ju].ravel()
    lib, names = [], []
    for mm in range(1, 6):
        sn = np.sin(mm * tt)
        for nm, f in (("1", 1.0), ("s^2", s**2), ("s^4", s**4), ("d^2", dd**2),
                      ("d^4", dd**4), ("delta", dl), ("delta^2", dl**2),
                      ("exp(-s^2)", np.exp(-s**2)), ("exp(-d^2)", np.exp(-dd**2))):
            lib.append(sn * f)
            names.append(f"sin({mm}t)*{nm}")
    Phi = np.array(lib).T
    out["sparse_regression"] = {
        "variables": "t = theta_j - theta_i, s = x_i + x_j - pi, d = x_i - x_j, "
                     "delta = min_m x_m; target W_ij(x) / kappa_n",
        "n_samples": int(len(y)), "n_b": n,
        "fits": {str(thr): stlsq(Phi, y, names, thr) for thr in (0.02, 0.05, 0.1)}}
    # separability: matrix over (separation s, state) of W_{0,s}
    Ms = W[:, 0, 1:n // 2].T
    sv = np.linalg.svd(Ms, compute_uv=False)
    en = sv**2 / max(float((sv**2).sum()), 1e-300)
    out["separability"] = {"singular_value_energy": en[:6].tolist(),
                           "rank1_energy": float(en[0]),
                           "note": "rank1_energy ~ 1 means W_0s(x) ~ a(s) g(x)"}
    out["formula"] = formula_string(model, theta)
    return out


# ---------------------------------------------------------------------------
# Job: verification of the best restarts (child)
# ---------------------------------------------------------------------------


def verify_job(payload: dict, cfg: dict) -> dict:
    from conjecture_discovery import comass_estimate
    t0 = time.monotonic()
    rng = np.random.default_rng(cfg["seed"] + 4242)
    out = {"candidates": []}
    for cand in payload["candidates"]:
        model = Model(cfg["modes"], cfg["rbf"], cfg["depth_tau"], cand["family"] == "closed")
        theta = np.array(cand["theta"])
        prob = Problem(cfg, model, payload["meshes"], payload["states"], rng,
                       float("inf"), cfg["chunk_mb"])
        extra = {}
        for n, gr in prob.groups.items():
            dense = []
            for m in payload["meshes"]:
                if m["n_b"] != n:
                    continue
                with np.load(m["path"]) as z:
                    D, faces = z["D"], z["faces"]
                dense.append(np.einsum("qk,fkn->fqn", bary_lattice(cfg["verify_level"]),
                                       D[faces]).reshape(-1, n))
            extra[n] = {"dense_mesh": np.unique(np.round(np.concatenate(dense), 12), axis=0),
                        "hemi_dense": hemisphere_states(n, 2 * cfg["hemi_lat"],
                                                        2 * cfg["hemi_lon"]),
                        "admissible_out_of_sample": gr["sets"]["adm_oos"]}
        hard = prob.hard_eval(theta, extra=extra)
        prm = model.unpack(theta)
        per_group = {}
        for n, gr in prob.groups.items():
            A = circulants(model, prm, gr["grid"])
            allX = np.concatenate([gr["X"]] + list(extra[n].values()))
            cv, _ = comass_values(model, prm, gr["grid"], allX, A, gr["chunk"], vectors=False)
            order = np.argsort(cv)[::-1]
            lower = 0.0
            for i in order[:cfg["bracket_top"]]:
                F = fields(model, prm, allX[i:i + 1], deriv=False)
                W = build_W(model, F, A, gr["grid"].kappa)[0]
                lo, _, _ = comass_estimate(W, rng, starts=cfg["bracket_starts"])
                lower = max(lower, lo)
            nxt = float(cv[order[cfg["bracket_top"]]]) if len(cv) > cfg["bracket_top"] else 0
            C_all = float(cv.max())
            # Stokes: closed part via the boundary, meshes and the hemisphere
            th_closed = theta.copy()
            th_closed[4 * model.M:model.KM] = 0.0
            prm_c = model.unpack(th_closed)
            A_c = circulants(model, prm_c, gr["grid"])
            flux = boundary_flux_closed(model, th_closed, n)
            mesh_closed = [surface_pass(model, prm_c, gr["grid"], md, A_c, gr["chunk"])[0]
                           for md in gr["meshes"]]
            hemi = hemisphere_data(n, cfg["hemi_beta_nodes"], cfg["hemi_lon_nodes"] * n // 24)
            I_h_closed = surface_pass(model, prm_c, gr["grid"], hemi, A_c, gr["chunk"])[0]
            I_h_full = surface_pass(model, prm, gr["grid"], hemi, A, gr["chunk"])[0]
            per_group[str(n)] = {
                "comass_max_all_sets": C_all,
                "bound_renormalized_all_sets": min(
                    m["integral"] for m in hard["meshes"] if m["n_b"] == n) / C_all,
                "phase_search_lower_at_top_states": lower,
                "spectral_upper": C_all,
                "next_state_spectral": nxt,
                "exact_comass_gap": (C_all - lower) / C_all if C_all > 0 else None,
                "stokes_closed_boundary_flux": flux,
                "stokes_closed_mesh_integrals_minmax": [min(mesh_closed), max(mesh_closed)],
                "stokes_closed_max_rel_error": float(max(abs(v - flux) for v in mesh_closed)
                                                     / max(abs(flux), 1e-300)),
                "hemisphere_closed_integral": I_h_closed,
                "hemisphere_closed_rel_error_vs_flux": abs(I_h_closed - flux) / max(
                    abs(flux), 1e-300),
                "hemisphere_full_integral": I_h_full,
                "hemisphere_full_integral_over_comass": I_h_full / C_all,
                "hemisphere_area_quadrature": hemi["area_check"],
                "hemisphere_constant_pairs_stokes_error":
                    hemi["stokes_constant_pairs_max_abs_error"],
            }
        n_sym = max(prob.groups)
        sym = symbolic_summary(model, theta, prob.groups[n_sym]["X"], n_sym, rng)
        b_all = min(v["bound_renormalized_all_sets"] for v in per_group.values())
        out["candidates"].append({
            "restart": cand["restart"], "family": cand["family"],
            "optimizer": cand["optimizer"], "hard_eval_extended": hard,
            "per_group": per_group, "bound_all_sets_riemannian": b_all,
            "bound_all_sets_muH": b_all * MUH_PER_RIEMANN,
            "bound_all_sets_over_2pi": b_all / TWO_PI,
            "bound_all_sets_over_14zeta3_over_pi": b_all / FOURTEEN_ZETA3_OVER_PI,
            "closed_form": cand["family"] == "closed",
            "symbolic": sym})
    out["seconds"] = round(time.monotonic() - t0, 1)
    return out


# ---------------------------------------------------------------------------
# Process management: spawned children, monotonic caps, process-tree RSS watchdog
# ---------------------------------------------------------------------------

JOB_FUNCS = {"mesh": "mesh_job", "states": "states_job", "restart": "restart_job",
             "verify": "verify_job"}


def _child(kind: str, payload: dict, cfg: dict, out_path: str) -> None:
    t0 = time.monotonic()
    try:
        res = globals()[JOB_FUNCS[kind]](payload, cfg)
        res["status"] = "ok"
    except Exception as e:  # recorded, never fatal for the campaign
        res = {"status": "error", "error": repr(e), "traceback": traceback.format_exc()[-3000:]}
    res.update({"kind": kind, "id": payload["id"], "max_rss_mb": round(rss_mb_self(), 1),
                "wall_seconds": round(time.monotonic() - t0, 1)})
    tmp = Path(out_path + ".part")
    tmp.write_text(json.dumps(res, default=jdefault))
    tmp.rename(out_path)


def run_jobs(jobs: list[tuple[str, dict]], cfg: dict, cap_s: float, on_done) -> float:
    ctx = mp.get_context("spawn")
    tmpdir = Path(cfg["cache_dir"])
    workers = max(1, min(cfg["workers"], MAX_WORKERS_HARD))
    pending = list(jobs)
    running: dict[str, tuple] = {}
    peak = 0.0
    while pending or running:
        while len(running) < workers and pending:
            kind, payload = pending.pop(0)
            jid = f"{kind}_{payload['id']}"
            out = tmpdir / f"{jid}.json"
            out.unlink(missing_ok=True)
            p = ctx.Process(target=_child, args=(kind, payload, cfg, str(out)), daemon=True)
            p.start()
            running[jid] = (p, time.monotonic(), out, kind, payload)
            log(f"start {jid} pid={p.pid}")
        time.sleep(cfg["poll_s"])
        pids = [v[0].pid for v in running.values() if v[0].is_alive()]
        cur = tree_rss_mb(pids + [os.getpid()])
        if cur == cur:
            peak = max(peak, cur)
        if cur == cur and cur > cfg["rss_limit_mb"] and running:
            jid = max(running, key=lambda j: running[j][1])  # youngest job
            p, t0, out, kind, payload = running.pop(jid)
            p.terminate()
            p.join(10)
            if p.is_alive():
                p.kill()
                p.join(5)
            rec = {"kind": kind, "id": payload["id"], "status": "killed_rss",
                   "tree_rss_mb": round(cur, 1), "seconds": round(time.monotonic() - t0, 1)}
            on_done(rec, payload)
            if payload.get("attempt", 0) < 1:  # one retry with half-size chunks
                payload = dict(payload, attempt=payload.get("attempt", 0) + 1,
                               chunk_mb=0.5 * payload.get("chunk_mb", cfg["chunk_mb"]))
                pending.append((kind, payload))
            log(f"RSS {cur:.0f} MB > {cfg['rss_limit_mb']} MB: killed {jid}")
            continue
        for jid, (p, t0, out, kind, payload) in list(running.items()):
            elapsed = time.monotonic() - t0  # monotonic: excludes host sleep on macOS
            cap = payload.get("cap_s", cap_s)
            if p.is_alive() and elapsed <= cap:
                continue
            if p.is_alive():
                p.terminate()
                p.join(10)
                if p.is_alive():
                    p.kill()
                    p.join(5)
                rec = {"kind": kind, "id": payload["id"], "status": "killed_at_cap",
                       "seconds": round(elapsed, 1)}
            else:
                p.join()
                if out.exists():
                    rec = json.loads(out.read_text())
                    out.unlink(missing_ok=True)
                else:
                    rec = {"kind": kind, "id": payload["id"], "status": "crashed",
                           "exitcode": p.exitcode, "seconds": round(elapsed, 1)}
            rec["peak_tree_rss_mb_so_far"] = round(peak, 1)
            del running[jid]
            on_done(rec, payload)
            log(f"done  {jid} status={rec['status']} ({elapsed:.0f} s, "
                f"peak tree RSS {peak:.0f} MB)")
        gc.collect()
    return peak


# ---------------------------------------------------------------------------
# Driver
# ---------------------------------------------------------------------------


def config_hash(cfg: dict) -> str:
    keys = ("modes", "rbf", "depth_tau", "steiner_k", "quad_level", "comass_region",
            "normalize", "admissible_states", "admissible_x_max", "closed_penalty", "seed",
            "genera", "resolutions", "include_nb16")
    return hashlib.sha1(json.dumps({k: cfg[k] for k in keys}, sort_keys=True,
                                   default=jdefault).encode()).hexdigest()[:10]


def load_jsonl(path: Path) -> list[dict]:
    if not path.exists():
        return []
    out = []
    for line in path.read_text().splitlines():
        try:
            out.append(json.loads(line))
        except json.JSONDecodeError:
            pass
    return out


def append_jsonl(path: Path, rec: dict) -> None:
    with path.open("a") as fh:
        fh.write(json.dumps(rec, default=jdefault) + "\n")
        fh.flush()
        os.fsync(fh.fileno())


def baselines(ns) -> dict:
    from conjecture_discovery import calibration_lp, continuum_pair_invariants
    out = {}
    for n in ns:
        out[str(n)] = calibration_lp(continuum_pair_invariants(n)[0], n)["value"]
    return out


def summarize(cfg, meshes, states, restarts, verify, peak, notes, t0) -> dict:
    ok = [r for r in restarts if r.get("status") == "ok"]
    ok.sort(key=lambda r: -r["result"]["bound"])
    ns = sorted({m["n_b"] for m in meshes})
    base = baselines(ns)
    ref = {"two_pi": TWO_PI, "fourteen_zeta3_over_pi": FOURTEEN_ZETA3_OVER_PI,
           "fourteen_zeta3_over_pi_over_2pi": FOURTEEN_ZETA3_OVER_PI / TWO_PI,
           "muH_per_riemannian": MUH_PER_RIEMANN, "hemisphere_muH": 8.0,
           "constant_coefficient_lp_by_n_b": base}
    for name in ("conjecture", "previous_nonlinear"):
        p = Path(cfg[name])
        if p.exists():
            d = json.loads(p.read_text())
            if name == "conjecture":
                ref["conjecture_discovery_lp_n16"] = d["calibration_search"]["lp"]["value"]
                ref["conjecture_discovery_refine"] = d["calibration_search"]["refine"]
            else:
                ref["previous_nonlinear_best"] = d.get("best")
    top = []
    for r in ok[:cfg["top_formulas"]]:
        res = r["result"]
        top.append({"restart": r["restart"], "optimizer": r["optimizer"],
                    "family": r["family"], "formula": r["formula"],
                    "bound_riemannian": res["bound"], "bound_muH": res["bound_muH"],
                    "bound_over_2pi": res["bound_over_2pi"],
                    "bound_over_14zeta3_over_pi": res["bound_over_14zeta3_over_pi"],
                    "gain_over_constant_lp": {n: min(m["bound_comass"] for m in res["meshes"]
                                                     if str(m["n_b"]) == n) - v
                                              for n, v in base.items()},
                    "bound_face_density_empirical": res["bound_face_density_empirical"],
                    "theta": r["theta"]})
    best = ok[0] if ok else None
    return {
        "description": __doc__.split("\n\n")[0],
        "generated_utc": now(),
        "config": cfg,
        "conventions": {
            "form": "omega = sum_{i<j} W_ij(x) dx_i ^ dx_j, x_j = d(., b_j), theta_j = 2 pi j/n",
            "kernel": formula_string(Model(cfg["modes"], cfg["rbf"], cfg["depth_tau"], False),
                                     np.ones(K * cfg["modes"] + 4 + 2 * cfg["rbf"])),
            "comass": "c(x) = max_{|z_i|=1} z^*(-iW)z/2 <= (n/2) lambda_max(-i W(x)) "
                      "(spectral upper bound used for every normalization)",
            "normalization": f"per resolution n_b: max of c(x) over region "
                             f"'{cfg['comass_region']}'",
            "face_density_bound": "min_M int_M omega / max_f |rho_f| (requested diagnostic; "
                                  "<= min Area by construction, NOT a comass bound)",
            "closedness": "channels 0-3 closed exactly (Stokes); depth channels 4-5 are not",
            "units": "Riemannian (hemisphere 2 pi); muH = 4/pi * Riemannian (hemisphere 8)",
            "soundness": "bounds are empirical: comass is certified only on sampled states",
        },
        "reference": ref,
        "meshes": {"inventory_notes": notes, "count": len(meshes), "list": meshes},
        "comass_states": states,
        "restarts": restarts,
        "ranking": [{"restart": r["restart"], "family": r["family"],
                     "optimizer": r["optimizer"], "bound": r["result"]["bound"]}
                    for r in ok],
        "top_formulas": top,
        "best": None if best is None else {
            "restart": best["restart"], "family": best["family"],
            "formula": best["formula"], "bound_riemannian": best["result"]["bound"],
            "bound_muH": best["result"]["bound_muH"],
            "bound_over_2pi": best["result"]["bound_over_2pi"],
            "bound_over_14zeta3_over_pi": best["result"]["bound_over_14zeta3_over_pi"],
            "per_genus": best["result"]["per_genus"],
            "reaches_2pi": best["result"]["bound"] >= TWO_PI * (1 - 1e-9),
            "beats_constant_lp": {n: min(m["bound_comass"] for m in best["result"]["meshes"]
                                         if str(m["n_b"]) == n) > v + 1e-9
                                  for n, v in base.items()}},
        "verification": verify,
        "peak_process_tree_rss_mb": round(peak, 1),
        "total_seconds": round(time.monotonic() - t0, 1),
    }


def main():
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    a = ap.add_argument
    a("--extremal-bound", default="benchmarks/extremal_bound_discovery.json")
    a("--marathon-jsonl", default="benchmarks/marathon_24h_discovery.jsonl")
    a("--marathon-summary", default="benchmarks/marathon_24h_summary.json")
    a("--conjecture", default="benchmarks/conjecture_discovery.json")
    a("--previous-nonlinear", default="benchmarks/nonlinear_calibrations.json")
    a("--include-nb16", action="store_true",
      help="also regenerate the 212 n_b = 16 meshes of conjecture_discovery.json")
    a("--nb16-input", default="benchmarks/extremal_discovery.json")
    a("--genera", type=int, nargs="+", default=[0, 1, 2, 3])
    a("--resolutions", type=int, nargs="+", default=[24, 48])
    a("--steiner-k", type=int, default=16)
    a("--quad-level", type=int, default=2, help="face quadrature: level^2 sub-centroids")
    a("--modes", type=int, default=10, help="sine modes per channel")
    a("--rbf", type=int, default=4, help="depth RBF centers per depth channel")
    a("--depth-tau", type=float, default=0.05, help="soft-min temperature for delta")
    a("--normalize", choices=["comass", "face-density"], default="comass")
    a("--comass-region", default="mesh+hemi+admissible",
      choices=["mesh", "mesh+hemi", "mesh+hemi+admissible"])
    a("--admissible-states", type=int, default=20000)
    a("--admissible-x-max", type=float, default=np.pi)
    a("--hr-thin", type=int, default=6)
    a("--hr-chains", type=int, default=64)
    a("--hr-burn", type=int, default=400)
    a("--hemi-lat", type=int, default=60)
    a("--hemi-lon", type=int, default=240)
    a("--restarts", type=int, default=16)
    a("--workers", type=int, default=3)
    a("--restart-budget-s", type=float, default=3600.0)
    a("--stage-a-fraction", type=float, default=0.4)
    a("--de-popsize", type=int, default=4)
    a("--de-maxiter", type=int, default=8)
    a("--powell-maxfev", type=int, default=400)
    a("--lp-rounds", type=int, default=12)
    a("--lp-box", type=float, default=50.0)
    a("--lp-tol", type=float, default=1e-6)
    a("--lp-seed-states", type=int, default=48)
    a("--cuts-per-round", type=int, default=48)
    a("--warm-cuts", type=int, default=600)
    a("--ws-size-stage-a", type=int, default=3000)
    a("--ws-size", type=int, default=4000)
    a("--ws-add", type=int, default=1500)
    a("--rounds-b", type=int, default=6)
    a("--lbfgs-maxiter", type=int, default=300)
    a("--c-box", type=float, default=1e4)
    a("--pnorm", type=float, default=64.0)
    a("--softmin-tau", type=float, default=0.02)
    a("--closed-penalty", type=float, default=0.0)
    a("--gauge-reg", type=float, default=1e-3)
    a("--no-grad-check", dest="grad_check", action="store_false")
    a("--chunk-mb", type=float, default=64.0)
    a("--rss-limit-mb", type=float, default=2500.0)
    a("--poll-s", type=float, default=5.0)
    a("--mesh-cap-s", type=float, default=1800.0)
    a("--verify-top", type=int, default=3)
    a("--verify-level", type=int, default=6)
    a("--verify-cap-s", type=float, default=5400.0)
    a("--bracket-top", type=int, default=24)
    a("--bracket-starts", type=int, default=24)
    a("--hemi-beta-nodes", type=int, default=64)
    a("--hemi-lon-nodes", type=int, default=384)
    a("--top-formulas", type=int, default=8)
    a("--seed", type=int, default=2027)
    a("--cache-dir", default="benchmarks/.nonlinear_kuratowski_tmp")
    a("--telemetry", default="benchmarks/nonlinear_kuratowski_calibration.jsonl")
    a("--out", default="benchmarks/nonlinear_kuratowski_calibration.json")
    a("--dry-run", action="store_true", help="list the mesh inventory and exit")
    a("--summarize-only", action="store_true", help="rebuild the JSON from the telemetry")
    args = ap.parse_args()
    cfg = vars(args).copy()
    cfg["workers"] = max(1, min(cfg["workers"], MAX_WORKERS_HARD))
    t0 = time.monotonic()

    specs, notes = mesh_inventory(args)
    log(f"mesh inventory: {len(specs)} certified meshes {notes['counts']}")
    if args.dry_run:
        for s in specs:
            print(f"  {s['key']:28s} {s['builder']:6s} {s['label']}")
        return
    cache = Path(cfg["cache_dir"])
    cache.mkdir(parents=True, exist_ok=True)
    tele_path = Path(cfg["telemetry"])
    chash = config_hash(cfg)
    cfg["config_hash"] = chash
    records = [r for r in load_jsonl(tele_path) if r.get("config_hash") == chash]

    def done_ids(kind):
        return {r["id"] for r in records if r.get("kind") == kind and r.get("status") == "ok"}

    def on_done(rec, payload):
        rec["config_hash"] = chash
        rec["finished_utc"] = now()
        records.append(rec)
        append_jsonl(tele_path, {k: v for k, v in rec.items() if k != "symbolic_full"})

    peak = 0.0
    if not args.summarize_only:
        # (0) per-mesh features
        have = done_ids("mesh")
        jobs = [("mesh", {"id": s["key"], "spec": s, "cap_s": cfg["mesh_cap_s"]})
                for s in specs if s["key"] not in have
                or not Path(cache / f"mesh_{s['key']}.npz").exists()]
        log(f"stage 0: {len(jobs)} mesh feature jobs")
        peak = max(peak, run_jobs(jobs, cfg, cfg["mesh_cap_s"], on_done))
    meshes = [r for r in records if r.get("kind") == "mesh" and r.get("status") == "ok"
              and r["key"] in {s["key"] for s in specs}]
    meshes = list({m["key"]: m for m in meshes}.values())
    if not meshes:
        log("no mesh data; nothing to do")
        return
    ns = sorted({m["n_b"] for m in meshes})
    if not args.summarize_only:
        have = done_ids("states")
        jobs = [("states", {"id": f"n{n}", "n": n,
                            "mesh_paths": [m["path"] for m in meshes if m["n_b"] == n]})
                for n in ns if f"n{n}" not in have]
        log(f"stage 1: {len(jobs)} comass state jobs")
        peak = max(peak, run_jobs(jobs, cfg, cfg["mesh_cap_s"], on_done))
    states = {str(r["n"]): r for r in records if r.get("kind") == "states"
              and r.get("status") == "ok"}
    if not args.summarize_only:
        have = done_ids("restart")
        jobs = [("restart", {"id": f"r{r}", "restart": r, "meshes": meshes, "states": states,
                             "budget_s": cfg["restart_budget_s"],
                             "cap_s": cfg["restart_budget_s"] + 1800.0})
                for r in range(cfg["restarts"]) if f"r{r}" not in have]
        log(f"stage 2: {len(jobs)} restarts on {cfg['workers']} workers "
            f"(budget {cfg['restart_budget_s']:.0f} s each)")
        peak = max(peak, run_jobs(jobs, cfg, cfg["restart_budget_s"] + 1800.0, on_done))
    restarts = sorted((r for r in records if r.get("kind") == "restart"),
                      key=lambda r: (r.get("restart", 1e9), r.get("finished_utc", "")))
    ok = sorted((r for r in restarts if r.get("status") == "ok"),
                key=lambda r: -r["result"]["bound"])
    verify = next((r for r in reversed(records) if r.get("kind") == "verify"
                   and r.get("status") == "ok"), None)
    if not args.summarize_only and ok and verify is None:
        cands = ok[:cfg["verify_top"]]
        # always verify the best closed-family form too (the Stokes-sound candidate)
        closed = [r for r in ok if r["family"] == "closed"]
        if closed and closed[0] not in cands:
            cands.append(closed[0])
        payload = {"id": "best", "meshes": meshes, "states": states,
                   "cap_s": cfg["verify_cap_s"],
                   "candidates": [{"restart": r["restart"], "family": r["family"],
                                   "optimizer": r["optimizer"], "theta": r["theta"]}
                                  for r in cands]}
        log(f"stage 3: verification of restarts {[c['restart'] for c in cands]}")
        peak = max(peak, run_jobs([("verify", payload)], cfg, cfg["verify_cap_s"], on_done))
        verify = next((r for r in reversed(records) if r.get("kind") == "verify"
                       and r.get("status") == "ok"), None)
    out = summarize(cfg, meshes, states, restarts, verify, peak, notes, t0)
    Path(args.out).write_text(json.dumps(out, indent=1, default=jdefault) + "\n")
    if out["best"]:
        b = out["best"]
        log(f"best restart {b['restart']} ({b['family']}): bound {b['bound_riemannian']:.6f} "
            f"= {b['bound_over_2pi']:.5f} x 2pi = {b['bound_over_14zeta3_over_pi']:.5f} x "
            f"14 zeta(3)/pi (muH {b['bound_muH']:.5f})")
    log(f"saved {args.out}")


if __name__ == "__main__":
    main()
