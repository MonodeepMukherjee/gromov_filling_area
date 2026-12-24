"""Lower and upper bounds for the best conformal metric, over hole sizes and gluings.

    python3 ../memguard.py --max-gb 3 -- ../../.venv/bin/python3 sweep.py [--workers 2] [--quick]

Writes results/klein_quartic/bounds.json (resumable: finished entries are skipped) and the
near-optimal metrics to results/klein_quartic/metrics.npz.
"""
import argparse
import json
import os
import time
from concurrent.futures import ProcessPoolExecutor, as_completed

os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")

import numpy as np  # noqa: E402

from round_hole import OUT  # noqa: E402

RADII = (.05, .1, .15, .25, .35, .5, .65, .82, 1., 1.25, 1.5)


def lower(k, r, n):
    from lower_bound import lower_bound
    from mesh import Mesh
    t = time.time()
    mesh = Mesh(k, r, n, 1, n // 4, half=True)
    val = lower_bound(mesh, 300, tol=5e-6, max_time=100)[0] / (2 * np.pi)
    return {"kind": "lower", "k": k, "r": r, "n": n, "anchors": 14 * mesh.q,
            "nodes": int(mesh.nodes), "value": float(val), "seconds": round(time.time() - t, 1)}


def upper(k, r, seconds):
    from upper_bound import upper_bound
    t = time.time()
    _, psi, cost = upper_bound(k, r, seconds)
    return {"kind": "upper", "k": k, "r": r, "n": 12, "value": float(cost),
            "seconds": round(time.time() - t, 1), "psi": psi.astype(np.float32)}


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--workers", type=int, default=2)
    ap.add_argument("--n", type=int, default=32)
    ap.add_argument("--seconds", type=float, default=70)
    ap.add_argument("--radii", type=float, nargs="*", default=RADII)
    ap.add_argument("--quick", action="store_true", help="coarse meshes, three radii")
    a = ap.parse_args()
    if a.quick:
        a.n, a.seconds, a.radii = 12, 10, (.25, .5, .82)
    path, mpath = OUT / "bounds.json", OUT / "metrics.npz"
    rows = json.loads(path.read_text()) if path.exists() and not a.quick else []
    mets = dict(np.load(mpath)) if mpath.exists() and not a.quick else {}
    have = {(e["kind"], e["k"], e["r"], e["n"]) for e in rows}
    plan = [("lower", 5), ("lower", 1), ("upper", 5), ("lower", 3), ("lower", 7), ("upper", 3),
            ("upper", 7)]
    jobs = [(lower, (k, r, a.n)) if kind == "lower" else (upper, (k, r, a.seconds))
            for kind, k in plan for r in a.radii
            if (kind, k, r, a.n if kind == "lower" else 12) not in have]
    OUT.mkdir(parents=True, exist_ok=True)
    with ProcessPoolExecutor(min(a.workers, 2)) as ex:
        for f in as_completed([ex.submit(fn, *args) for fn, args in jobs]):
            e = f.result()
            psi = e.pop("psi", None)
            rows.append(e)
            print(json.dumps(e), flush=True)
            if a.quick:
                continue
            if psi is not None:
                mets[f"k{e['k']}_r{e['r']}"] = psi
                np.savez_compressed(mpath, **mets)
            rows.sort(key=lambda e: (e["kind"], e["k"], e["r"], e["n"]))
            path.write_text("[\n" + ",\n".join(json.dumps(e) for e in rows) + "\n]\n")


if __name__ == "__main__":
    main()
