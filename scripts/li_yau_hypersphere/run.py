"""Li-Yau conformal volume and Gromov fillings in round hyperspheres: all numerics.

    python3 scripts/memguard.py --max-gb 3 -- python3 scripts/li_yau_hypersphere/run.py

Writes results/li_yau_hypersphere/{lawson,tori,fillings}.json (a few minutes, 2 workers).
"""
from __future__ import annotations

import os

os.environ.setdefault("OMP_NUM_THREADS", "2")
os.environ.setdefault("OPENBLAS_NUM_THREADS", "2")

import argparse  # noqa: E402
import json  # noqa: E402
import math  # noqa: E402
import time  # noqa: E402
from multiprocessing import get_context  # noqa: E402
from pathlib import Path  # noqa: E402

import numpy as np  # noqa: E402

import hypersphere as H  # noqa: E402

OUT = Path(__file__).resolve().parents[2] / "results" / "li_yau_hypersphere"
PI = math.pi
GENERA = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 16, 20]


def lawson_task(g):
    areas = {}
    for N in (16, 32):
        X, F, _, _ = H.lawson(g, N)
        areas[N] = H.triangle_areas(X, F).sum()
    chi, _, loops = H.euler_genus(F, len(X))
    assert chi == 2 - 2 * g and loops == 0
    w = H.vertex_weights(X, F)
    sup, a, runs = H.conformal_volume(X, w, starts=6, rmax=0.8, seed=g)
    # how often does the balancing search return to the centre of the ball?
    back = sum(np.linalg.norm(r[1]) < 1e-3 for r in runs)
    ev = H.laplace_eigs(X, F, 6)
    ext = areas[32] + (areas[32] - areas[16]) / 3
    return dict(genus=g, area_mesh=areas[32], area_extrapolated=ext,
                area_asymptotic=8 * PI * (1 - math.log(2) / (2 * (g + 1))),
                moebius_sup=sup, moebius_argmax_norm=float(np.linalg.norm(a)),
                starts_returning_to_centre=int(back), starts=len(runs),
                lambda1=float(ev[1]), spectral_ceiling=2 * ext,
                degree_ceiling=8 * PI * ((g + 3) // 2), faces=len(F))


def torus_task(row):
    out = []
    for x, y in row:
        K, c2, A = H.torus_map(complex(x, y))
        X = H.torus_points(K, c2, 96)
        sup, a, _ = H.conformal_volume(X, np.full(len(X), A / len(X)), starts=3, rmax=0.93)
        V = H.torus_modes(complex(x, y))[1]
        lam = 4 * PI ** 2 * (V ** 2).sum(1).min() * y
        out.append(dict(x=x, y=y, area=A, sup=sup, a_norm=float(np.linalg.norm(a)),
                        lambda1_area=lam, c2=c2.tolist()))
    return out


def filling_task(arg):
    h, n, seed = arg
    rng = np.random.default_rng([h, n, seed])
    X, F, bd = H.handle_filling(h, n=22, rad=0.62, height=0.45 + 0.35 * seed)
    X = np.concatenate([X, np.zeros((len(X), n - 3))], 1)
    # smooth random displacement in all directions of R^{n+1}, zero on the boundary circle
    W = rng.normal(size=(6, 4)) * 2
    ph = rng.uniform(0, 2 * PI, 6)
    C = rng.normal(size=(6, n + 1)) * 0.10
    bump = np.sin(X[:, :4] @ W.T + ph) @ C * np.minimum(1, 3 * np.linalg.norm(
        X[:, 2:4], axis=1))[:, None]
    X = np.where(bd[:, None], X, H.unit(X + bump))
    chi, _, loops = H.euler_genus(F, len(X))
    assert loops == 1 and chi == 1 - 2 * h
    start = H.triangle_areas(X, F).sum()
    c0 = H.crossings(X, F, H.random_codim2(3000, n + 1, rng))
    Y, hist = H.descend(X, F, bd, stages=5, iters=220)
    c1 = H.crossings(Y, F, H.random_codim2(3000, n + 1, rng))
    keep = np.unique(np.r_[0, np.geomspace(1, max(len(hist) - 1, 1), 70).round()].astype(int))
    keep = keep[keep < len(hist)]
    return dict(genus=h, sphere_dim=n, seed=seed, faces=len(F), area_start=start,
                area_end=float(hist[-1]), ratio_start=start / (2 * PI),
                ratio_end=float(hist[-1]) / (2 * PI),
                crofton_start=float(c0.mean()), crofton_start_se=float(c0.std() / 3000 ** 0.5),
                crossings_start=np.bincount(c0).tolist(), crossings_end=np.bincount(c1).tolist(),
                all_odd=bool((c0 % 2 == 1).all() and (c1 % 2 == 1).all()),
                history_steps=keep.tolist(), history=(hist[keep] / (2 * PI)).tolist())


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--workers", type=int, default=2)
    ap.add_argument("--only", choices=["lawson", "tori", "fillings"])
    a = ap.parse_args()
    OUT.mkdir(parents=True, exist_ok=True)
    ys = np.round(np.linspace(0.86, 3.0, 54), 6)
    xs = np.round(np.linspace(0, 0.5, 21), 6)
    rows = [[(float(x), float(y)) for x in xs] for y in ys]
    jobs = dict(lawson=(lawson_task, GENERA[::-1]), tori=(torus_task, [r for r in rows if r]),
                fillings=(filling_task, [(h, n, s) for h in range(6, -1, -1)
                                         for n in (3, 4, 6) for s in (0, 1)]))
    with get_context("spawn").Pool(a.workers) as pool:
        for name, (f, args) in jobs.items():
            if a.only not in (None, name):
                continue
            t = time.time()
            res = pool.map(f, args, chunksize=1)
            if name == "tori":
                res = [r for row in res for r in row]
            else:
                res = res[::-1]
            (OUT / f"{name}.json").write_text(json.dumps(res, indent=1))
            print(f"{name}: {len(res)} records in {time.time() - t:.1f} s", flush=True)


if __name__ == "__main__":
    main()
