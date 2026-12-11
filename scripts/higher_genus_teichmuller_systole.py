"""Conformal-factor search for small fillings of S^1 (length 2 pi) in genus 2, 3, 4.

Model. A piecewise-flat (polyhedral, flat-cone) metric on an orientable simplicial surface of
genus g with one boundary cycle (``explore_genus2.build_mesh``: punctured connected sum of
7-vertex tori, subdivided ``levels`` times, plus two collar rings). Each mesh has at least
``--min-vertices`` vertices (default 400); ``n_boundary`` is raised until it does.

Variables. A discrete conformal factor ``u`` on interior vertices (Luo's vertex scaling):
``l_ij = l0_ij * exp((u_i + u_j) / 2)``, with ``u = 0`` on the boundary, so boundary edges keep
length ``2 pi / n_b`` and the boundary cycle has length exactly ``2 pi``. The base metric
``l0`` is a strictly feasible hemisphere-profile start (``feasible_start``). A conformal factor
restricted to one triangulation does not sweep all of Teichmueller space; it explores the
conformal class of ``l0`` plus nearby discrete deformations, so the areas below are upper bounds
for the infimum over this model, not the infimum ``A_inf(g)`` itself.

Objective. Heron area + triangle log-barrier + ``w * sum max(0, d_S1 - d_k)^2`` over all
boundary pairs, with ``d_k`` the Steiner-graph (k points per edge) Dijkstra distance and its
exact shortest-path-tree subgradient (``GradPathDistance``), + boundary cone-angle hinge.
L-BFGS-B on ``u`` with penalty continuation 1e2 -> 1e3 -> 1e4, then the rescale/blend
restoration of ``explore_genus2`` and certification on the k = 16 graph plus the exact
corner-cut lower bound. A Steiner graph only upper-bounds intrinsic distance, so
certification is strong numerical evidence of feasibility, not a proof.

Active web. Boundary-pair tightness is trivial (the boundary arc realizes d_S1), so we record
the boundary cone angles and the handle/collar area split at the final metric.

Usage (8 GB host, under the watchdog):
  python3 scripts/memguard.py --max-gb 3 -- .venv/bin/python3 \
      scripts/higher_genus_teichmuller_systole.py --genera 2 3 4 --restarts 2 --workers 2
"""

from __future__ import annotations

import argparse
import json
import sys
import time
from concurrent.futures import ProcessPoolExecutor, as_completed
from pathlib import Path

import numpy as np
from scipy.optimize import minimize

sys.path.insert(0, str(Path(__file__).resolve().parent))
from discover_extremal_metrics import STAGES, GradFillingProblem, structure  # noqa: E402
from explore_genus2 import TWO_PI, build_mesh  # noqa: E402

ROOT = Path(__file__).resolve().parent.parent
OUT = ROOT / "benchmarks" / "genus_2_3_4_teichmuller.json"
U_BOUND = 4.0  # |u| <= 4: edge scale factors in [e^-4, e^4]


def mesh_with_min_vertices(genus: int, min_v: int, levels: int):
    n_b = 16
    while True:
        mesh = build_mesh(genus, n_b=n_b, levels=levels)
        if mesh.n_vertices >= min_v:
            return mesh, n_b
        n_b += 8


class ConformalProblem(GradFillingProblem):
    """``GradFillingProblem`` reparametrized by an interior-vertex conformal factor."""

    def set_base(self, ell0: np.ndarray):
        self.ell0 = ell0
        m = self.mesh
        self.interior = np.flatnonzero(~self.is_bnd)
        self.e0, self.e1 = m.edges[:, 0], m.edges[:, 1]
        self.nfev = 0

    def full_u(self, z: np.ndarray) -> np.ndarray:
        u = np.zeros(self.mesh.n_vertices)
        u[self.interior] = z
        return u

    def ell_of(self, z: np.ndarray) -> np.ndarray:
        u = self.full_u(z)
        return self.ell0 * np.exp(0.5 * (u[self.e0] + u[self.e1]))

    def x_of(self, z: np.ndarray) -> np.ndarray:
        return self.ell_of(z)[self.free]

    def objective_u(self, z: np.ndarray, weight: float):
        ell = self.ell_of(z)
        val, gx = self.objective_grad(ell[self.free], weight)
        g_ell = np.zeros(len(ell))
        g_ell[self.free] = gx
        c = 0.5 * g_ell * ell  # dl_e/du_i = l_e / 2 for both endpoints
        gu = np.zeros(self.mesh.n_vertices)
        np.add.at(gu, self.e0, c)
        np.add.at(gu, self.e1, c)
        return val, gu[self.interior]

    def run_u_stage(self, z0, weight: float, maxiter: int, max_cycles: int = 20):
        t0 = time.time()
        z, f = z0, self.objective_u(z0, weight)[0]
        nit = 0
        for _ in range(max_cycles):
            res = minimize(self.objective_u, z, args=(weight,), jac=True, method="L-BFGS-B",
                           bounds=[(-U_BOUND, U_BOUND)] * len(z),
                           options={"maxiter": maxiter, "ftol": 1e-12, "gtol": 1e-8,
                                    "maxcor": 30})
            nit += int(res.nit)
            gain = (f - res.fun) / max(1.0, abs(f))
            if res.fun < f:
                z, f = res.x, float(res.fun)
            if gain < 1e-9 or nit >= maxiter:
                break
        info = {"penalty_weight": weight, "nit": nit, "objective": f,
                "seconds": round(time.time() - t0, 2)}
        info.update(self.metrics(self.x_of(z)))
        return z, info


def active_web(prob: ConformalProblem, x: np.ndarray) -> dict:
    """Where the metric sits at the constraint boundary.

    Every boundary pair is tight through the boundary arc itself (boundary edges have length
    ``2 pi / n_b``), so tightness of ``d_M`` alone carries no information. We report instead
    the boundary cone angles (angle ``pi`` = an interior geodesic grazes the boundary there)
    and the per-face area concentration in handle versus collar.
    """
    ang = prob.boundary_angles(x) / np.pi
    return {"boundary_angle_over_pi_min": float(ang.min()),
            "boundary_angle_over_pi_median": float(np.median(ang)),
            "boundary_vertices_near_pi": int((ang < 1.0 + 1e-2).sum()),
            "note": "boundary-pair tightness is trivial (boundary arc); see angles"}


def run_one(genus: int, restart: int, cfg: dict) -> dict:
    t_all = time.time()
    mesh, n_b = mesh_with_min_vertices(genus, cfg["min_vertices"], cfg["levels"])
    prob = ConformalProblem(mesh, cfg["steiner_k"], cfg["certify_k"], 1e-3)
    tol = cfg["strict_tol"]
    seed = None if restart == 0 else 7000 + 100 * genus + restart
    rng = None if seed is None else np.random.default_rng(seed)
    x0, c0 = prob.feasible_start(tol, rng, jitter=cfg["jitter"])
    start = prob.certify(x0, tol)
    prob.set_base(prob.lengths(x0))
    tag = f"g={genus} r={restart} V={mesh.n_vertices} n_b={n_b}"
    print(f"[{tag}] start A/2pi={start['area_over_2pi']:.4f}", flush=True)
    z, stages = np.zeros(len(prob.interior)), []
    for w in STAGES:
        z, info = prob.run_u_stage(z, w, cfg["maxiter"])
        stages.append(info)
        print(f"[{tag}] w={w:.0e} A/2pi={info['area'] / TWO_PI:.4f} nit={info['nit']}",
              flush=True)
    x, how = prob.restore(prob.x_of(z), x0, tol)
    final = {**how, **prob.certify(x, tol)}
    final["structure"] = structure(mesh, prob.lengths(x))
    final["active_web"] = active_web(prob, x)
    u = prob.full_u(z)
    final["conformal_factor"] = {"min": float(u.min()), "max": float(u.max()),
                                 "mean_interior": float(z.mean()) if len(z) else 0.0}
    print(f"[{tag}] final A/2pi={final['area_over_2pi']:.4f} "
          f"strict={final['strictly_feasible']}", flush=True)
    return {"genus": genus, "restart": restart, "seed": seed, "n_vertices": mesh.n_vertices,
            "n_edges": int(len(mesh.edges)), "n_boundary": n_b,
            "hemisphere_scale_c": c0, "start": start, "stages": stages, "final": final,
            "seconds": round(time.time() - t_all, 1)}


def summarize(runs: list[dict], genera: list[int]) -> dict:
    out = {}
    for g in genera:
        ok = [r for r in runs if r["genus"] == g and r["final"]["strictly_feasible"]]
        if not ok:
            out[str(g)] = {"certified_runs": 0}
            continue
        best = min(ok, key=lambda r: r["final"]["area"])
        a = best["final"]["area"]
        out[str(g)] = {"certified_runs": len(ok), "best_area": a,
                       "best_area_over_2pi": a / TWO_PI, "gap_area_minus_2pi": a - TWO_PI,
                       "best_restart": best["restart"],
                       "active_web": best["final"]["active_web"]}
    return out


def main():
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--genera", type=int, nargs="+", default=[2, 3, 4])
    ap.add_argument("--restarts", type=int, default=2)
    ap.add_argument("--workers", type=int, default=2)
    ap.add_argument("--min-vertices", type=int, default=400)
    ap.add_argument("--levels", type=int, default=2)
    ap.add_argument("--steiner-k", type=int, default=3)
    ap.add_argument("--certify-k", type=int, default=16)
    ap.add_argument("--maxiter", type=int, default=400)
    ap.add_argument("--strict-tol", type=float, default=1e-4)
    ap.add_argument("--jitter", type=float, default=0.15)
    ap.add_argument("--out", type=Path, default=OUT)
    a = ap.parse_args()
    cfg = {k: v for k, v in vars(a).items() if k != "out"}
    t0 = time.time()
    runs = []
    jobs = [(g, r) for g in a.genera for r in range(a.restarts)]
    with ProcessPoolExecutor(max_workers=min(a.workers, 2)) as ex:
        futs = [ex.submit(run_one, g, r, cfg) for g, r in jobs]
        for f in as_completed(futs):
            runs.append(f.result())
    runs.sort(key=lambda r: (r["genus"], r["restart"]))
    result = {
        "script": "scripts/higher_genus_teichmuller_systole.py",
        "model": "piecewise-flat metric, interior-vertex discrete conformal factor over a "
                 "hemisphere-profile base; areas are upper bounds for this model",
        "normalization": "boundary length 2 pi; hemisphere area 2 pi",
        "config": {k: (str(v) if isinstance(v, Path) else v) for k, v in cfg.items()},
        "summary": summarize(runs, a.genera),
        "caveats": [
            "Not A_inf(g): one triangulation and one conformal class per run.",
            "Steiner-graph certification is numerical evidence, not a proof.",
            "No hyperelliptic symmetry is imposed; the branched-cover model was not run.",
        ],
        "runs": runs, "seconds": round(time.time() - t0, 1),
    }
    a.out.write_text(json.dumps(result, indent=1))
    print(json.dumps(result["summary"], indent=1))


if __name__ == "__main__":
    main()
