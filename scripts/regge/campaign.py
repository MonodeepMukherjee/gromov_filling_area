"""Search campaign: descent + intrinsic flips + annealing, for many topologies and seeds.

    python3 scripts/memguard.py --max-gb 3 -- python3 scripts/regge/campaign.py --workers 2

One JSON (summary, history) and one NPZ (final surface and metric) per job; finished jobs are
skipped on a rerun.
"""

from __future__ import annotations

import os
os.environ.setdefault("OMP_NUM_THREADS", "1")

import argparse
import json
import time
from multiprocessing import Pool
from pathlib import Path

import numpy as np

from geodesic import Geodesics
from optimize import make_feasible, minimize, score, total_area
from surface import Surface, split_rim, symmetric, with_handles

OUT = Path(__file__).resolve().parents[2] / "results" / "regge"


def fine_rim(surf, x, m=4):
    """Score with the constraint on m times as many rim points (same surface, same metric)."""
    s, y = split_rim(surf, x, m)
    geo = Geodesics(s, y)
    return dict(m=m, stretch=geo.stretch,
                score=total_area(s, y)[0] * max(geo.stretch, 1.0) ** 2)


def anneal(surf, x, best, seconds, rng, floor, temp=0.02):
    """Metropolis over random intrinsic flips, each followed by a short descent."""
    t0, cur, cx, cs = time.time(), best, x, surf
    top = (best, x, surf)
    log = []
    while time.time() - t0 < seconds:
        frac = (time.time() - t0) / seconds
        t = temp * (1 - frac) + 1e-4
        s, y = cs.copy(), cx.copy()
        want = int(rng.integers(1, max(3, surf.n_edges // 12)))
        done = sum(s.flip(y, int(e), 1e-4) for e in rng.integers(0, s.n_edges, want))
        y, val, _ = minimize(s, y, steps=3, floor=floor, radius=0.12, inner=3, budget=20)
        ok = val < cur or rng.random() < np.exp((cur - val) / t)
        if ok:
            cur, cx, cs = val, y, s
        if val < top[0]:
            top = (val, y, s)
        log.append(dict(t=time.time() - t0, flips=done, trial=val, current=cur, best=top[0],
                        accepted=bool(ok)))
    return top[2], top[1], top[0], log


def build(job):
    if job["kind"] == "sphere":
        return with_handles(job["N"], job["genus"], seed=job["seed"])
    return symmetric(job["kind"], job["level"])


def run(job):
    path = OUT / "runs" / (job["id"] + ".json")
    if path.exists():
        return json.loads(path.read_text())
    t0, rng = time.time(), np.random.default_rng(1000 + job["seed"])
    surf, x = build(job)
    if job["seed"] and job["kind"] != "sphere":
        x = x * np.exp(0.15 * rng.random(len(x)))
    x[surf.rim_edges()] = (2 * np.pi / surf.n_rim) ** 2
    x = make_feasible(surf, x)
    start, floor, hist = surf.copy(), job["floor"], []
    x0 = x.copy()
    last = np.inf
    while time.time() - t0 < job["descent"]:
        x, best, h = minimize(surf, x, steps=80, floor=floor, tol=2e-5,
                              budget=job["descent"], start_time=t0)
        hist += [dict(t=r["t"], score=r["score"]) for r in h]
        if last - best < 1e-4 * best:
            break
        last = best
        surf.delaunay(x)
        x, best = x, score(surf, x)[0]
    descent = best
    s, x, best, log = anneal(surf.copy(), x, best, job["anneal"], rng, floor)
    s.delaunay(x)
    best, geo = score(s, x)
    s.check_links()
    fine = fine_rim(s, x)
    out = dict(job, name=s.name, N=s.n_rim, genus=int(s.genus), faces=len(s.faces),
               edges=int(s.n_edges), start=hist[0]["score"], after_descent=descent, final=best,
               area=total_area(s, x)[0], stretch=geo.stretch, fine=fine, seconds=time.time() - t0,
               history=hist, anneal_log=log)
    np.savez_compressed(OUT / "runs" / (job["id"] + ".npz"), faces=s.faces, x=x, rim=s.rim,
                        edge=s.edge, faces0=start.faces, x0=x0, edge0=start.edge,
                        pos=np.zeros(0) if s.pos is None else s.pos)
    path.write_text(json.dumps(out, indent=1))
    print(f"{job['id']:22s} g={out['genus']} N={out['N']:2d} F={out['faces']:4d} "
          f"{out['start']:7.3f} -> {descent:.4f} -> {best:.4f}   fine rim {fine['score']:.4f} "
          f"({out['seconds']:.0f}s, {len(log)} moves)", flush=True)
    return out


def load(path):
    d = np.load(path)
    s = Surface(d["faces"], d["rim"], pos=None if d["pos"].size == 0 else d["pos"])
    x = np.zeros(s.n_edges)
    x[s.edge] = d["x"][d["edge"]]
    return s, x


def jobs():
    out = []

    def add(kind, seed, d, a, floor=2e-3, tag="", **kw):
        ident = f"{kind}" + "".join(f"_{k[0]}{v}" for k, v in kw.items()) + f"_s{seed}{tag}"
        out.append(dict(id=ident, kind=kind, seed=seed, descent=d, anneal=a, floor=floor, **kw))
    for n in (8, 12, 16, 20, 24, 32):
        add("sphere", 0, 60, 40, N=n, genus=0)
    for g in (1, 2, 3, 4):
        for seed in (0, 1):
            add("sphere", seed, 60, 60, N=16, genus=g)
        add("sphere", 0, 90, 60, N=24, genus=g)
    for kind, levels in (("F3", (1, 2)), ("F4", (0, 1, 2)), ("Klein", (0, 1, 2)),
                         ("F5", (0, 1)), ("Macbeath", (0, 1))):
        for lv in levels:
            add(kind, 0, 60 if lv < 2 else 120, 60, level=lv)
    add("F4", 1, 60, 60, level=1)
    add("Klein", 1, 60, 60, level=1)
    for fl in (1e-4, 2e-2):
        add("sphere", 0, 60, 60, floor=fl, tag=f"_floor{fl:g}", N=16, genus=3)
    return out


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--workers", type=int, default=2)
    ap.add_argument("--only", default="")
    a = ap.parse_args()
    (OUT / "runs").mkdir(parents=True, exist_ok=True)
    todo = [j for j in jobs() if a.only in j["id"]]
    with Pool(a.workers, maxtasksperchild=4) as pool:
        for _ in pool.imap_unordered(run, todo):
            pass
    print("campaign finished:", len(todo), "jobs")
