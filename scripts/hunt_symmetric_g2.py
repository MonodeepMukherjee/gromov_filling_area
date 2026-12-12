"""Genus-2 hunt over depth-symmetric (radial) conformal profiles.

Same engine as ``hunt_counterexample_g2_g3.py``, but each start is a conformal change
``sigma(depth)`` that depends only on combinatorial distance to the boundary, so every
start is symmetric under the mesh's boundary-preserving automorphisms. Families:

* ``power``  -- sigma = s * (depth / depth_max) ** p, with s in [-1.2, 0.4], p in [0.5, 3];
* ``bump``   -- a Gaussian shell in depth (a symmetric neck at a chosen distance).

A certified ``A / 2pi < 1`` would be a candidate to examine, not a disproof (Steiner graphs
only upper-bound intrinsic distances).

Usage:  python3 scripts/memguard.py --max-gb 3 -- .venv/bin/python3 \
            scripts/hunt_symmetric_g2.py --restarts 8 --workers 2
"""

from __future__ import annotations

import argparse
import json
import sys
from concurrent.futures import ProcessPoolExecutor, as_completed
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parent))
import hunt_counterexample_g2_g3 as base  # noqa: E402

SYM_FAMILIES = ("power", "bump")


class SymmetricProblem(base.AdversarialProblem):
    def vertex_log_factor(self, rng) -> np.ndarray:
        d = self.depth.astype(float)
        t = d / max(1.0, d.max())
        if self.family == "power":
            s, p = float(rng.uniform(-1.2, 0.4)), float(rng.uniform(0.5, 3.0))
            sigma = s * t ** p
            self.perturbation = {"amp": s, "power": p}
        else:
            s, c = float(rng.uniform(-1.2, -0.2)), float(rng.uniform(0.2, 0.9))
            sigma = s * np.exp(-((t - c) / 0.15) ** 2)
            self.perturbation = {"amp": s, "center": c}
        sigma[self.depth == 0] = 0.0
        return sigma


# Patched at import time so spawned workers (macOS) see the symmetric families too.
base.FAMILIES = SYM_FAMILIES
base.AdversarialProblem = SymmetricProblem


def run_one(restart: int, cfg: dict) -> dict:
    return base.run_restart(2, restart, cfg)


def main():
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--restarts", type=int, default=8)
    ap.add_argument("--workers", type=int, default=2)
    ap.add_argument("--out", default="benchmarks/hunt_symmetric_g2.json")
    args = ap.parse_args()
    if args.workers > 2:
        sys.exit("RAM budget: --workers 2 at most")
    cfg = {"n_boundary": 24, "maxiter": 1500, "max_cycles": 12, "jitter": 0.0,
           "angle_margin": 1e-3, "strict_tol": 1e-10, "steiner_k": 5, "certify_k": 32}
    runs = []
    with ProcessPoolExecutor(args.workers) as ex:
        futs = [ex.submit(run_one, r, cfg) for r in range(args.restarts)]
        for f in as_completed(futs):
            runs.append(f.result())
    out = {"config": cfg, "summary": base.summarize(runs, [2]), "runs": runs}
    Path(args.out).write_text(json.dumps(out, indent=1))
    print(json.dumps(out["summary"], indent=1)[:2000])


if __name__ == "__main__":
    main()
