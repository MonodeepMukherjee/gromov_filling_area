"""Adversarial genus-2 / genus-3 counterexample hunt for the filling area conjecture.

Same exact-subgradient engine as ``overnight_genus_convergence.py`` (L-BFGS-B on Heron area
with triangle barrier, boundary cone-angle hinge and Steiner-distance subgradients; penalty
continuation 1e2 -> 1e3 -> 1e4; rescale/blend feasibility restore), run on orientable
simplicial fillings of genus 2 (chi = -3) and genus 3 (chi = -5) with ``n_boundary`` boundary
vertices, and certified on the ``certify_k`` Steiner graph plus the exact corner-cut bound.

Each restart starts from an adversarial initial profile instead of the plain hemisphere:

* ``neck``     -- every edge inside the handle region (combinatorial depth >= 3 from the
                  boundary) is shrunk by a random factor, i.e. small negatively curved handles
                  hanging off a hemisphere-like cap;
* ``collar``   -- lateral edges of the collar rings (depth 1-2) are shrunk and radial edges
                  stretched, a thin throat between the boundary and the handles;
* ``shortcut`` -- one ball (genus 2) or up to ``g`` balls (genus 3) of radius 2 around the
                  deepest vertices is shrunk hard, a multi-handle shortcut perturbation.

The profile is then scaled up until it is strictly feasible (``feasible_start``), so every
start is a genuine discrete filling. Areas are Riemannian (Heron) areas; the round
hemisphere has area 2 pi. A certified discrete metric with ``A / 2 pi < 1`` would be a
candidate counterexample to examine, not a disproof: Steiner graphs only upper-bound
intrinsic distances, so certification is strong numerical evidence, not a proof.

Usage:  .venv/bin/python3 scripts/hunt_counterexample_g2_g3.py --restarts 24 --workers 8
"""

from __future__ import annotations

import argparse
import json
import os
import sys
import time
from collections import defaultdict, deque
from concurrent.futures import ProcessPoolExecutor, as_completed
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parent))
from discover_extremal_metrics import (  # noqa: E402
    EPS_LEN, STAGES, GradFillingProblem, structure)
from explore_genus2 import TWO_PI, build_mesh  # noqa: E402

FAMILIES = ("neck", "collar", "shortcut")


class AdversarialProblem(GradFillingProblem):
    """Hemisphere profile followed by a family-specific adversarial edge rescaling."""

    def __init__(self, *a, family: str = "neck", **kw):
        super().__init__(*a, **kw)
        self.family = family
        self.perturbation: dict = {}
        self.strength = 1.0
        self.rounds, self.kick_steps = 25, 300
        adj = defaultdict(list)
        for u, v in self.mesh.edges.tolist():
            adj[u].append(v)
            adj[v].append(u)
        self.adj = adj
        depth = np.full(self.mesh.n_vertices, -1)
        queue = deque(self.mesh.boundary)
        depth[self.mesh.boundary] = 0
        while queue:
            u = queue.popleft()
            for v in adj[u]:
                if depth[v] < 0:
                    depth[v] = depth[u] + 1
                    queue.append(v)
        self.depth = depth

    def hops_from(self, seeds) -> np.ndarray:
        hop = np.full(self.mesh.n_vertices, np.inf)
        queue = deque(int(c) for c in seeds)
        hop[list(queue)] = 0
        while queue:
            u = queue.popleft()
            for v in self.adj[u]:
                if hop[v] == np.inf:
                    hop[v] = hop[u] + 1
                    queue.append(v)
        return hop

    def vertex_log_factor(self, rng) -> np.ndarray:
        """Smooth per-vertex log scale ``sigma``; edge ``uv`` is scaled by
        ``exp(strength * (sigma_u + sigma_v) / 2)`` (a discrete conformal change).

        Smoothness in ``sigma`` keeps the per-face triangle inequalities valid, which an
        independent per-edge rescaling would break (they are scale invariant)."""
        d = self.depth.astype(float)
        if self.family == "neck":
            s = float(rng.uniform(0.35, 0.75))
            w = np.clip((d - 2.0) / 2.0, 0.0, 1.0)  # ramp over depth 2..4: the handles
            self.perturbation = {"handle_shrink": s}
        elif self.family == "collar":
            s = float(rng.uniform(0.3, 0.7))
            w = np.select([d == 0, d <= 2, d == 3], [0.0, 1.0, 0.5], 0.0)  # thin throat
            self.perturbation = {"collar_shrink": s}
        else:  # shortcut
            deep = np.flatnonzero(self.depth == self.depth.max())
            g = self.mesh.genus
            n_seeds = 1 if g <= 2 else int(rng.integers(1, g + 1))
            seeds = rng.choice(deep, size=min(n_seeds, len(deep)), replace=False)
            s = float(rng.uniform(0.2, 0.5))
            w = np.clip(1.0 - self.hops_from(seeds) / 3.0, 0.0, 1.0)
            self.perturbation = {"seeds": [int(c) for c in seeds], "ball_shrink": s}
        w[self.depth == 0] = 0.0
        return np.log(s) * w

    def hemisphere_profile(self, rng=None, jitter: float = 0.0) -> np.ndarray:
        ell = super().hemisphere_profile(rng, jitter)
        if rng is None:
            return ell
        sigma = self.vertex_log_factor(rng)
        e = self.mesh.edges
        factor = np.exp(self.strength * 0.5 * (sigma[e[:, 0]] + sigma[e[:, 1]]))
        factor[self.mesh.bnd_edge_mask] = 1.0
        return ell * factor

    def feasible_start(self, tol, rng=None, jitter: float = 0.0, **kw):
        """Try the full perturbation first, halving its strength if no scale is feasible."""
        state = None if rng is None else rng.bit_generator.state
        for strength in (1.0, 0.5, 0.25, 0.125, 0.0):
            if rng is not None:
                rng.bit_generator.state = state
            self.strength = strength
            try:
                out = super().feasible_start(tol, rng, jitter, **kw)
            except RuntimeError:
                continue
            self.perturbation["strength_used"] = strength
            return out
        raise RuntimeError("no feasible scale even without perturbation")


    def subgradient_descent(self, x, weight: float, steps: int):
        """Normalized (sub)gradient descent with backtracking: accept only decreases.

        L-BFGS-B line searches fail (``ABNORMAL``) at kinks of the Steiner hinge, which
        a feasible start produced by minimal rescaling sits on. Small normalized steps
        move off the kink so the quasi-Newton solver can resume."""
        f, g = self.objective_grad(x, weight)
        t, accepted = 0.05 * float(np.median(x)), 0
        for _ in range(steps):
            gn = float(np.linalg.norm(g))
            if gn == 0.0 or t < 1e-12:
                break
            x_new = np.maximum(x - t * g / gn, EPS_LEN)
            f_new, g_new = self.objective_grad(x_new, weight)
            if f_new < f:
                x, f, g, accepted = x_new, f_new, g_new, accepted + 1
                t *= 1.2
            else:
                t *= 0.5
        return x, accepted

    def run_stage(self, x0, weight: float, maxiter: int, max_cycles: int = 40,
                  rel_tol: float = 1e-9):
        """Alternate L-BFGS-B with subgradient-descent kicks until no progress."""
        x, nit_total, kicks, t0 = x0, 0, 0, time.time()
        f_prev = self.objective_grad(x0, weight)[0]
        info = {}
        for _ in range(self.rounds):
            x, info = super().run_stage(x, weight, max(1, maxiter - nit_total),
                                        max_cycles=max_cycles, rel_tol=rel_tol)
            nit_total += info["nit"]
            x, acc = self.subgradient_descent(x, weight, self.kick_steps)
            kicks += acc
            f = self.objective_grad(x, weight)[0]
            if (f_prev - f) / max(1.0, abs(f_prev)) < 1e-6 or nit_total >= maxiter:
                break
            f_prev = f
        info.update(self.metrics(x))
        info.update({"nit": nit_total, "descent_steps_accepted": kicks,
                     "objective": float(self.objective_grad(x, weight)[0]),
                     "seconds": round(time.time() - t0, 2)})
        return x, info


def run_restart(genus: int, restart: int, cfg: dict) -> dict:
    t_all = time.time()
    family = FAMILIES[restart % len(FAMILIES)]
    mesh = build_mesh(genus, n_b=cfg["n_boundary"])
    prob = AdversarialProblem(mesh, cfg["steiner_k"], cfg["certify_k"], cfg["angle_margin"],
                              family=family)
    tol = cfg["strict_tol"]
    seed = 91000 + 1000 * genus + restart
    rng = np.random.default_rng(seed)
    tag = f"g={genus} r={restart} {family}"

    t0 = time.time()
    x0, c0 = prob.feasible_start(tol, rng, jitter=cfg["jitter"])
    start = {"scale_c": c0, "seconds": round(time.time() - t0, 1)}
    start.update(prob.certify(x0, tol))
    print(f"  [{tag} start ] A/2pi={start['area_over_2pi']:.4f} ({start['seconds']} s)",
          flush=True)

    x, stages = x0, []
    for w in STAGES:
        x, info = prob.run_stage(x, w, cfg["maxiter"], max_cycles=cfg["max_cycles"])
        stages.append(info)
        print(f"  [{tag} w={w:.0e}] A/2pi={info['area'] / TWO_PI:.4f} "
              f"nit={info['nit']} ({info['seconds']} s)", flush=True)

    t0 = time.time()
    x_fin, how = prob.restore(x, x0, tol)
    final = {**how, "seconds": round(time.time() - t0, 1)}
    final.update(prob.certify(x_fin, tol))
    final["structure"] = structure(mesh, prob.lengths(x_fin))
    print(f"  [{tag} final ] A/2pi={final['area_over_2pi']:.4f} "
          f"certified={final['certified']} strict={final['strictly_feasible']} "
          f"({round(time.time() - t_all)} s)", flush=True)
    return {"genus": genus, "restart": restart, "family": family, "seed": seed,
            "perturbation": prob.perturbation, "mesh": mesh.info,
            "free_edges": int(prob.free.sum()), "feasible_start": start, "stages": stages,
            "final": final, "final_edge_lengths": prob.lengths(x_fin).tolist(),
            "seconds": round(time.time() - t_all, 1)}


def summarize(runs: list[dict], genera: list[int]) -> dict:
    summary = {}
    for g in genera:
        mine = [r for r in runs if r["genus"] == g]
        ok = [r for r in mine if r["final"]["strictly_feasible"]]
        ratios = sorted(r["final"]["area_over_2pi"] for r in ok)
        by_family = {}
        for fam in FAMILIES:
            fr = sorted(r["final"]["area_over_2pi"] for r in ok if r["family"] == fam)
            by_family[fam] = {"n": len(fr), "best": fr[0] if fr else None,
                              "median": float(np.median(fr)) if fr else None}
        best = min(ok, key=lambda r: r["final"]["area"]) if ok else None
        summary[str(g)] = {
            "restarts": len(mine), "strictly_feasible": len(ok),
            "best_area_over_2pi": ratios[0] if ok else None,
            "best_restart": best["restart"] if best else None,
            "best_family": best["family"] if best else None,
            "median_area_over_2pi": float(np.median(ratios)) if ok else None,
            "ratios": ratios, "by_family": by_family,
            "best_penalized_over_2pi_before_restore":
                min(r["stages"][-1]["area"] for r in mine) / TWO_PI if mine else None,
            "any_certified_below_one": any(x < 1.0 for x in ratios),
            "best_structure": best["final"]["structure"] if best else None,
        }
    return summary


def main():
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--n-boundary", type=int, default=24)
    ap.add_argument("--restarts", type=int, default=24)
    ap.add_argument("--genera", type=int, nargs="+", default=[2, 3])
    ap.add_argument("--maxiter", type=int, default=1500, help="L-BFGS-B iterations per stage")
    ap.add_argument("--max-cycles", type=int, default=12)
    ap.add_argument("--jitter", type=float, default=0.25)
    ap.add_argument("--angle-margin", type=float, default=1e-3)
    ap.add_argument("--strict-tol", type=float, default=1e-10)
    ap.add_argument("--steiner-k", type=int, default=5)
    ap.add_argument("--certify-k", type=int, default=32)
    ap.add_argument("--workers", type=int, default=min(4, os.cpu_count() or 1))
    ap.add_argument("--out", default="benchmarks/counterexample_hunt_g2_g3.json")
    args = ap.parse_args()
    cfg = vars(args)

    t0 = time.time()
    jobs = [(g, r) for g in sorted(args.genera, reverse=True) for r in range(args.restarts)]
    print(f"{len(jobs)} jobs on {args.workers} workers", flush=True)
    runs = []
    with ProcessPoolExecutor(max_workers=args.workers) as ex:
        futs = [ex.submit(run_restart, g, r, cfg) for g, r in jobs]
        for fut in as_completed(futs):
            runs.append(fut.result())
            partial = {"partial": True, "config": cfg, "runs": sorted(
                runs, key=lambda r: (r["genus"], r["restart"]))}
            Path(args.out).write_text(json.dumps(partial) + "\n")
    runs.sort(key=lambda r: (r["genus"], r["restart"]))
    summary = summarize(runs, args.genera)
    for g, s in summary.items():
        if s["strictly_feasible"]:
            print(f"genus {g}: {s['strictly_feasible']}/{s['restarts']} strictly feasible, "
                  f"best A/2pi={s['best_area_over_2pi']:.5f} ({s['best_family']}), "
                  f"median {s['median_area_over_2pi']:.4f}")
        else:
            print(f"genus {g}: no strictly feasible restart")
    out = {
        "description": __doc__.split("\n\n")[0],
        "config": cfg | {"stages": list(STAGES), "families": list(FAMILIES)},
        "reference": {"two_pi": TWO_PI},
        "summary": summary,
        "runs": runs,
        "total_seconds": round(time.time() - t0, 1),
    }
    Path(args.out).write_text(json.dumps(out, indent=1) + "\n")
    print(f"\nSaved {args.out} ({out['total_seconds']} s)")


if __name__ == "__main__":
    main()
