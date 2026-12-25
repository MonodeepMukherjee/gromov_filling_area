"""All certified fillings and their twisted bounds -> results/tate_shafarevich/sweeps.json.

python3 scripts/memguard.py --max-gb 3 -- .venv/bin/python3 scripts/tate_shafarevich/run.py
"""
import json
import os
import sys
import time
from multiprocessing import Pool

os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
import numpy as np

from selmer import Body, best_twist, certificate, polygon, valid_filling
from surface import min_side

OUT = "results/tate_shafarevich"
BASE = np.pi ** 2 / 2


def jobs():
    N, h = 96, .05
    J = [dict(sweep="disk", g=0, rho=0., k=0., N=N, h=h)]
    J += [dict(sweep="mouth", g=1, rho=r, k=1., N=N, h=h) for r in (.1, .15, .2, .3, .45, .6, .8)]
    J += [dict(sweep="size", g=1, rho=.45, k=k, N=N, h=h, poly=True) for k in (1., 1.25, 1.5, 2.)]
    J += [dict(sweep="genus", g=g, rho=.3, k=1., N=N, h=h) for g in (2, 3, 4, 5)]
    J += [dict(sweep="mesh", g=1, rho=.45, k=1., N=n, h=x) for n, x in ((48, .1), (128, .0375))]
    return J


def work(j):
    t = time.time()
    g, rho, N = j["g"], j["rho"], j["N"]
    side = j["k"] * min_side(rho) if g else None
    kw = {} if not g else dict(m=max(14, int(np.ceil(side / j["h"]))))
    M, lam = valid_filling(g, start=.6 * j["h"], rho=rho, side=side, N=N, h=j["h"], **kw)
    out = dict(j, vertices=M.nv, faces=len(M.tri), eps=M.eps, rim_scale=lam, area=M.area,
               side=M.side, base=BASE, twists=[])
    if g:
        for k in (0, N // 16, N // 8, 3 * N // 16):
            A, B = Body(M, k), Body(M, k + N // 4)
            v, a, b, f, u, _, _ = best_twist(A, B)
            out["twists"].append(dict(anchor=k, gain=certificate(M, a, b, f, u) - BASE,
                                      raw=v, a=a.tolist(), b=b.tolist()))
        if j.get("poly"):
            out["K_phi"] = polygon(Body(M, 0)).tolist()
            out["K_psi"] = polygon(Body(M, N // 4)).tolist()
        assert all(BASE + x["gain"] <= M.area for x in out["twists"])
    out["seconds"] = time.time() - t
    return out


if __name__ == "__main__":
    os.makedirs(OUT, exist_ok=True)
    key = lambda r: (r["sweep"], r["g"], r["rho"], r["k"], r["N"])
    path = f"{OUT}/sweeps.json"  # finished surfaces are kept; delete the file to start afresh
    res = json.load(open(path)) if os.path.exists(path) else []
    todo = [j for j in jobs() if key(j) not in {key(r) for r in res}]
    with Pool(int(sys.argv[1]) if len(sys.argv) > 1 else 2) as pool:
        for r in pool.imap_unordered(work, todo, chunksize=1):
            res.append(r)
            res.sort(key=key)
            with open(path, "w") as fh:
                json.dump(res, fh, indent=1)
            g = [x["gain"] for x in r["twists"]]
            print(r["sweep"], r["g"], r["rho"], r["k"], "V", r["vertices"], "eps %.3f" % r["eps"],
                  "area %.4f" % r["area"], "gain", np.round(g, 4), "%.0fs" % r["seconds"], flush=True)
