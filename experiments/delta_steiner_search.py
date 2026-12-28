#!/usr/bin/env python3
"""Genus-0 annealing search with the Steiner-graph delta as the objective.

Same surface class and start as delta_unconstrained_search.py (graph over the unit disk,
rim fixed on the circle, no folds), but each evaluation uses the Steiner-point distance
(k = 2 points per edge), which is an upper bound on the true intrinsic delta, so the
score Area/delta_k^2 is a lower bound on the true ratio. A score >= 2*pi therefore rules
out that surface. Finer checks (k = 4, 8) of the final mesh are reported afterwards.

Usage (under the watchdog):
    python3 scripts/memguard.py --max-gb 3 -- python3 experiments/delta_steiner_search.py
"""

from __future__ import annotations

import json
import math
import random
import sys
import time
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from delta_recheck_genus0 import delta_steiner, steiner_graph  # noqa: E402
from delta_unconstrained_search import area, build_mesh, orient_ok  # noqa: E402

ITERS = 3000
K_SEARCH = 2
SEED = 20261228
OUT_DIR = Path(__file__).resolve().parent / "output"
LOG = OUT_DIR / "delta_steiner_search_genus0.log"
BEST = OUT_DIR / "delta_steiner_best.json"


def score(verts, tris, boundary, k):
    if not orient_ok(verts, tris):
        return math.inf
    _, adj = steiner_graph(verts, tris, k)
    delta = delta_steiner(adj, boundary)
    return area(verts, tris) / (delta * delta)


def main():
    rng = random.Random(SEED + (ROUND := int(sys.argv[1]) if len(sys.argv) > 1 else 0))
    verts, tris, boundary, interior = build_mesh()
    if len(sys.argv) > 2 and sys.argv[2] == "resume" and BEST.exists():
        data = json.loads(BEST.read_text())
        verts = [tuple(v) for v in data["verts"]]
        tris = [tuple(t) for t in data["tris"]]
    cur = score(verts, tris, boundary, K_SEARCH)
    best, best_verts = cur, list(verts)
    lines = [f"round {ROUND} start score(k={K_SEARCH}) {cur:.6f} (2*pi = {2 * math.pi:.6f})"]
    t0 = time.time()
    for it in range(ITERS):
        temp = 0.05 * (1 - it / ITERS) + 1e-6
        step = 0.05 * (1 - it / ITERS) + 0.005
        v = rng.choice(interior)
        old = verts[v]
        verts[v] = (old[0] + rng.gauss(0, step), old[1] + rng.gauss(0, step),
                    old[2] + rng.gauss(0, step))
        s = score(verts, tris, boundary, K_SEARCH)
        if s <= cur or rng.random() < math.exp(-(s - cur) / temp):
            cur = s
            if cur < best:
                best, best_verts = cur, list(verts)
        else:
            verts[v] = old
        if it % 250 == 0:
            lines.append(f"iter {it} current {cur:.6f} best {best:.6f} "
                         f"elapsed {time.time() - t0:.0f}s")
            print(lines[-1], flush=True)
    lines.append(f"final best score(k={K_SEARCH}) {best:.6f}")
    # Recheck the best mesh at finer resolution.
    for k in (4, 8):
        val = score(best_verts, tris, boundary, k)
        lines.append(f"recheck k={k} score {val:.6f}")
    lines.append("best below 2*pi at k=8: "
                 + ("YES (candidate, needs exact geodesics)"
                    if float(lines[-1].split()[-1]) < 2 * math.pi else "no"))
    OUT_DIR.mkdir(parents=True, exist_ok=True)
    LOG.write_text("\n".join(lines) + "\n")
    BEST.write_text(json.dumps({"verts": best_verts, "tris": tris, "boundary": boundary}))
    print("\n".join(lines[-4:]))
    return 0


if __name__ == "__main__":
    sys.exit(main())
