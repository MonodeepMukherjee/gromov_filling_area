"""Two-hour run: N_b = 48 genus 0-2 metrics (k = 64) and N_b ~ 192 L^inf_n ceilings (odd n <= 19).

Experiment A -- fine-boundary tightness test. The exact-subgradient engine of
``overnight_systolic_discovery.py`` (L-BFGS-B alternated with subgradient kicks; penalty
continuation 1e2 -> 1e3 -> 1e4) on orientable fillings of genus 0, 1, 2 with 48 boundary
vertices instead of 24. Restarts 0-3 start from the hemisphere profile (restart 0 exact,
others jittered). For genus >= 1, restarts 4-5 start from a smooth "collar" conformal
factor around the handles (``hunt_counterexample_g2_g3.AdversarialProblem``); for genus 0
they are further jittered hemisphere starts. Each final metric is restored to strict
feasibility (bounded in time) and certified on the k = 64 Steiner graph at tolerance 1e-10.

Experiment B -- fine-mesh L^inf_n ceilings. Minimal mu_H^2 area (Mathlib units: hemisphere =
8) of triangulated disks spanning the equidistant n-anchor Kuratowski curve gamma_n, for odd
n in {3, ..., 19}, with M = 2 n round(192 / 2n) boundary vertices and R rings
(1 + (R - 1) M interior vertices). Every value is an UPPER bound ("ceiling") on the minimal
filling area of gamma_n.

Every job has a hard wall-clock budget, so nothing can hang.

Usage:  .venv/bin/python3 scripts/intense_two_hour_discovery.py --workers 8
"""

from __future__ import annotations

import argparse
import json
import os
import sys
import time
from concurrent.futures import ProcessPoolExecutor, as_completed
from pathlib import Path

# One BLAS/OpenMP thread per worker: with N process workers, multi-threaded BLAS
# oversubscribes the cores (load ~40 on 8 cores in the first run).
for _var in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS",
             "VECLIB_MAXIMUM_THREADS", "NUMEXPR_NUM_THREADS"):
    os.environ.setdefault(_var, "1")

import numpy as np  # noqa: E402

sys.path.insert(0, str(Path(__file__).resolve().parent))
from discover_extremal_metrics import STAGES, structure  # noqa: E402
from explore_genus2 import EPS_TRI, TWO_PI, build_mesh  # noqa: E402
from hunt_counterexample_g2_g3 import AdversarialProblem  # noqa: E402
from overnight_systolic_discovery import (  # noqa: E402
    FOURTEEN_ZETA3_OVER_PI, WarmProblem, linf_job, summarize_a, summarize_b)


class FastCertMixin:
    """Search with cheap Steiner checks, then confirm every returned point on k = 64.

    At N_b = 48 one k = 64 distance evaluation costs ~6-7 s, so the scale bisections of
    ``feasible_start`` / ``bounded_restore`` use only the edge graph and the training graph
    (``steiner_k``). Coarser graphs over-estimate distances, so the returned point is then
    scaled up by 1 % steps until the full k = 64 test passes (time-bounded)."""

    _fast = False

    def ok(self, x, tol):
        if not self._fast:
            return super().ok(x, tol)
        if self.tri_slack(x) < EPS_TRI - 1e-9 or self.boundary_angles(x).min() < np.pi:
            return False
        ell = self.lengths(x)
        return self._viol(self.pd0, ell) <= tol and self._viol(self.pd, ell) <= tol

    def _confirm(self, x, tol, timeout, step=1.01, max_steps=60):
        deadline, c = time.time() + timeout, 1.0
        for i in range(max_steps):
            if self.ok(c * x, tol):
                return c * x, c, i
            if time.time() > deadline:
                break
            c *= step
        return None, c, max_steps

    def feasible_start(self, tol, rng=None, jitter: float = 0.0, **kw):
        self._fast = True
        try:
            x, c = super().feasible_start(tol, rng, jitter, **kw)
        finally:
            self._fast = False
        xc, f, _ = self._confirm(x, tol, timeout=900.0)
        if xc is None:
            raise RuntimeError("k = 64 confirmation of the feasible start failed")
        return xc, c * f

    def bounded_restore(self, x, x_safe, tol: float, timeout: float, iters: int = 40):
        self._fast = True
        try:
            x_fin, how = super().bounded_restore(x, x_safe, tol, timeout, iters)
        finally:
            self._fast = False
        xc, f, steps = self._confirm(x_fin, tol, timeout=self.confirm_timeout)
        if xc is None:
            return x_safe, {"mode": "feasible_start", "fallback_after_confirm": True,
                            "restore_timed_out": how["restore_timed_out"]}
        return xc, {**how, "k64_confirm_scale": f, "k64_confirm_steps": steps}


class CollarWarmProblem(WarmProblem):
    """Smooth collar conformal factor (adversarial-hunt family) + bounded restore."""

    def hemisphere_profile(self, rng=None, jitter: float = 0.0) -> np.ndarray:
        return AdversarialProblem.hemisphere_profile(self, rng, jitter)

    def feasible_start(self, tol, rng=None, jitter: float = 0.0, **kw):
        return AdversarialProblem.feasible_start(self, tol, rng, jitter, **kw)


class FastWarm(FastCertMixin, WarmProblem):
    pass


class FastCollar(FastCertMixin, CollarWarmProblem):
    pass


def genus_job(genus: int, restart: int, cfg: dict) -> dict:
    t_all = time.time()
    mesh = build_mesh(genus, n_b=cfg["n_boundary"])
    family = "collar" if (genus >= 1 and restart >= 4) else "hemisphere"  # r 4-5
    if family == "collar":
        prob = FastCollar(mesh, cfg["steiner_k"], cfg["certify_k"],
                                 cfg["angle_margin"], family="collar")
    else:
        prob = FastWarm(mesh, cfg["steiner_k"], cfg["certify_k"], cfg["angle_margin"])
    prob.confirm_timeout = cfg["confirm_timeout"]
    tol = cfg["strict_tol"]
    seed = None if restart == 0 else 48000 + 1000 * genus + restart
    rng = np.random.default_rng(seed if seed is not None else 48000 + 1000 * genus)
    tag = f"A g={genus} r={restart} {family}"

    x0, c0 = prob.feasible_start(tol, None if restart == 0 else rng, jitter=cfg["jitter"])
    start = {"family": family, "scale_c": c0, "area_over_2pi": prob.area(x0) / TWO_PI}
    print(f"  [{tag} start ] A/2pi={start['area_over_2pi']:.4f} "
          f"({round(time.time() - t_all)} s)", flush=True)

    deadline = time.time() + cfg["genus_stage_budget"]
    x, stages = x0, []
    sec_per_it = 0.5  # updated from each finished stage
    prob.kick_steps = cfg["kick_steps"]
    for i, w in enumerate(STAGES):
        remaining = deadline - time.time()
        if remaining <= 0:
            stages.append({"penalty_weight": w, "skipped": "stage budget exhausted"})
            continue
        slice_s = remaining / (len(STAGES) - i)
        it = int(max(50, min(cfg["maxiter"], slice_s / sec_per_it)))
        prob.rounds = 1
        x, info = prob.run_stage(x, w, it, max_cycles=cfg["max_cycles"])
        info["maxiter_used"] = it
        sec_per_it = max(0.05, info["seconds"] / max(1, info["nit"]))
        stages.append(info)
        print(f"  [{tag} w={w:.0e}] A/2pi={info['area'] / TWO_PI:.4f} nit={info['nit']} "
              f"({info['seconds']} s)", flush=True)

    t0 = time.time()
    x_fin, how = prob.bounded_restore(x, x0, tol, cfg["restore_timeout"])
    final = {**how, "seconds": round(time.time() - t0, 1)}
    final.update(prob.certify(x_fin, tol))
    final["structure"] = structure(mesh, prob.lengths(x_fin))
    print(f"  [{tag} final ] A/2pi={final['area_over_2pi']:.4f} strict="
          f"{final['strictly_feasible']} restore={how['mode']}"
          f"{' TIMEOUT' if how['restore_timed_out'] else ''} "
          f"({round(time.time() - t_all)} s)", flush=True)
    return {"part": "B", "genus": genus, "restart": restart, "seed": seed, "family": family,
            "mesh": mesh.info, "feasible_start": start, "stages": stages, "final": final,
            "final_edge_lengths": prob.lengths(x_fin).tolist(),
            "seconds": round(time.time() - t_all, 1)}


def main():
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--genera", type=int, nargs="+", default=[0, 1, 2])
    ap.add_argument("--genus-restarts", type=int, default=6)
    ap.add_argument("--n-boundary", type=int, default=48)
    ap.add_argument("--maxiter", type=int, default=3000, help="iterations per penalty stage")
    ap.add_argument("--max-cycles", type=int, default=20)
    ap.add_argument("--kick-steps", type=int, default=100)
    ap.add_argument("--genus-stage-budget", type=float, default=750.0)
    ap.add_argument("--restore-timeout", type=float, default=120.0)
    ap.add_argument("--confirm-timeout", type=float, default=240.0)
    ap.add_argument("--jitter", type=float, default=0.08)
    ap.add_argument("--angle-margin", type=float, default=1e-3)
    ap.add_argument("--strict-tol", type=float, default=1e-10)
    ap.add_argument("--steiner-k", type=int, default=8)
    ap.add_argument("--certify-k", type=int, default=64)
    ap.add_argument("--ns", type=int, nargs="+", default=[3, 5, 7, 9, 11, 13, 15, 17, 19])
    ap.add_argument("--linf-restarts", type=int, default=4)
    ap.add_argument("--boundary-target", type=int, default=192)
    ap.add_argument("--rings", type=int, default=4)
    ap.add_argument("--linf-maxiter", type=int, default=20000)
    ap.add_argument("--linf-timeout", type=float, default=600.0)
    ap.add_argument("--workers", type=int, default=min(4, os.cpu_count() or 1))
    ap.add_argument("--skip-a", action="store_true")
    ap.add_argument("--skip-b", action="store_true")
    ap.add_argument("--out", default="benchmarks/intense_two_hour_discovery.json")
    args = ap.parse_args()
    cfg = vars(args)

    t0 = time.time()
    jobs = []
    if not args.skip_a:
        jobs += [("A", g, r) for g in sorted(args.genera, reverse=True)
                 for r in range(args.genus_restarts)]
    if not args.skip_b:
        jobs += [("B", n, r) for n in sorted(args.ns, reverse=True)
                 for r in range(args.linf_restarts)]
    print(f"{len(jobs)} jobs on {args.workers} workers", flush=True)
    runs_a, runs_b, failures = [], [], []

    def dump(final: bool):
        out = {"description": __doc__.split("\n\n")[0], "partial": not final,
               "config": cfg | {"stages": list(STAGES)},
               "reference": {"two_pi": TWO_PI, "hemisphere_muH": 8.0,
                             "fourteen_zeta3_over_pi_muH": FOURTEEN_ZETA3_OVER_PI,
                             "previous_best_k48_nb24": {"0": 1.0094, "1": 1.0431, "2": 1.0942}},
               "experiment_a_genus": summarize_b(runs_a) if runs_a else None,
               "experiment_b_linf": summarize_a(runs_b) if runs_b else None,
               "failures": failures,
               "runs_a": sorted(runs_a, key=lambda r: (r["genus"], r["restart"])),
               "runs_b": sorted(runs_b, key=lambda r: (r["n"], r["restart"])),
               "total_seconds": round(time.time() - t0, 1)}
        Path(args.out).write_text(json.dumps(out, indent=1 if final else None) + "\n")
        return out

    with ProcessPoolExecutor(max_workers=args.workers) as ex:
        futs = {}
        for kind, a, r in jobs:
            fn = genus_job if kind == "A" else linf_job
            futs[ex.submit(fn, a, r, cfg)] = (kind, a, r)
        for fut in as_completed(futs):
            kind, a, r = futs[fut]
            try:
                res = fut.result()
            except Exception as e:  # one failed job must not lose the run
                failures.append({"experiment": kind, "arg": a, "restart": r, "error": repr(e)})
                print(f"  [{kind} {a} r={r}] FAILED: {e!r}", flush=True)
                continue
            (runs_a if kind == "A" else runs_b).append(res)
            dump(final=False)
    out = dump(final=True)
    if out["experiment_a_genus"]:
        for g, v in out["experiment_a_genus"]["by_genus"].items():
            print(f"A genus {g}: {v['strictly_feasible']}/{v['restarts']} best "
                  f"{v['best_area_over_2pi']} median {v['median_area_over_2pi']}")
    if out["experiment_b_linf"]:
        for n, v in out["experiment_b_linf"]["by_n"].items():
            print(f"B n={n}: ceiling {v['ceiling']:.4f} (median {v['median']:.4f}, M={v['M']})")
        print("B fits:", json.dumps(out["experiment_b_linf"]["fits"]))
    print(f"\nSaved {args.out} ({out['total_seconds']} s)")


if __name__ == "__main__":
    main()
