"""Stage 2: search for cheap Gromov fillings inside the genus-3 holomorphic curve of the K3.

    python3 scripts/memguard.py --max-gb 3 -- .venv/bin/python3 \\
        scripts/calabi_yau/run_fillings.py [FS|CY|merge|refine]

FS and CY are independent and may run side by side; `merge` joins their results and
`refine` re-measures the best disks on other meshes. No argument does everything in turn.

For two metrics on C (Fubini-Study of CP^3, and the optimised Ricci-flat K3 metric of stage 1):

1. Geodesic disks D = B(p, r): for 36 centres, bisect for the largest r with no shortcut.
2. Slit trees: D = eps-neighbourhood of a geodesic tree T. A greedy random search grows,
   moves and prunes branches, keeping a change only if Omega stays a valid filling and R falls.
3. General disks: D = {sum_i l_i d(p_i, .) < c}, a generalised ellipse with free foci and
   weights, by simulated annealing from the best balls of step 1. Where K <= 0 distance
   functions are locally convex, so D has no inward corners (a union of balls does, and every
   such corner is a shortcut). Only valid fillings are ever accepted.

Writes results/calabi_yau/fillings.json and results/calabi_yau/fillings_best.npz.
"""
from __future__ import annotations

import json
import math
import os
import sys
import time
from pathlib import Path

os.environ.setdefault("OMP_NUM_THREADS", "2")
import numpy as np

sys.path.insert(0, str(Path(__file__).parent))
import curve  # noqa: E402
import fillings as fl  # noqa: E402

ROOT = Path(__file__).resolve().parents[2]
OUT = ROOT / "results" / "calabi_yau"
TOL = 1.01           # S above this counts as a shortcut
DISK_SEEDS, DISK_ITERS, TREE_SEEDS = 3, int(os.environ.get("CY_DISK_ITERS", 150)), 4
NMESH = int(os.environ.get("CY_NMESH", 36))


def best_cy_metric():
    M = json.loads((OUT / "k3_metrics.json").read_text())
    G = np.load(OUT / "k3_G.npz")
    best = None
    for r in M["runs"]:
        for kind in ("balanced", "optimized"):
            s = r.get(f"sigma_{kind}")
            if s is not None and (best is None or s < best[0]):
                key = f"G_{'bal' if kind == 'balanced' else 'opt'}_{r['k']}"
                best = (s, r["k"], key)
    s, k, key = best
    return k, G[key], key, s


def surface_for(mesh, metric):
    if metric == "FS":
        el = mesh.edge_lengths()
        info = {"metric": "Fubini-Study"}
    else:
        k, G, key, s = best_cy_metric()
        import k3
        el = mesh.edge_lengths(G, k3.monomials(k), k)
        info = {"metric": "Ricci-flat K3 (numerical)", "k": k, "matrix": key, "sigma": s}
    return fl.Surface(mesh, el), info


def ball_scan(S, centres, log):
    out = []
    for p in centres:
        d = S.dist_from(int(p))
        lo, hi = 0.2, 2.0
        res_lo = S.filling(d, lo, n_src=60)
        if not (res_lo.get("S", 9) <= TOL and res_lo.get("chi_D") == 1):
            continue
        curve_pts = []
        for _ in range(14):
            mid = 0.5 * (lo + hi)
            r = S.filling(d, mid, n_src=60)
            ok = r.get("S", 9) <= TOL and r.get("chi_D") == 1 and r.get("n_loops") == 1
            curve_pts.append((mid, r.get("R"), r.get("S"), ok))
            if ok:
                lo, res_lo = mid, r
            else:
                hi = mid
        rec = {"centre": int(p), "r_star": lo, "R": res_lo["R"], "L": res_lo["L"],
               "area": res_lo["area"], "S": res_lo["S"]}
        out.append(rec)
        log(f"  ball at {p}: r*={lo:.3f} L={rec['L']:.3f} R={rec['R']:.3f}")
    return out


def ball_profile(S, p, radii):
    d = S.dist_from(int(p))
    rows = []
    for r in radii:
        q = S.filling(d, r)
        rows.append({"r": float(r), "R": q.get("R"), "S": q.get("S"), "L": q.get("L"),
                     "valid": bool(q.get("S", 9) <= TOL and q.get("chi_D") == 1)})
    return rows


class Tree:
    """A geodesic tree: a list of shortest paths, each starting on the tree built so far."""

    def __init__(self, S, root):
        self.S, self.root, self.branches = S, root, []    # (start, end) vertex pairs

    def vertices(self):
        vs = [self.root]
        for a, b in self.branches:
            vs.extend(self.S.path(a, b)[0])
        return np.unique(vs)

    def length(self):
        return float(sum(self.S.dist_from(a)[b] for a, b in self.branches))


def evaluate(S, verts, eps):
    f = S.dist_from(verts)
    r = S.filling(f, eps)
    ok = r.get("S", 9) <= TOL and r.get("chi_D") == 1 and r.get("n_loops") == 1
    return ok, r


def tree_search(S, rng, eps, iters, log, root=None):
    nv = S.nv
    root = int(rng.integers(nv)) if root is None else root
    T = Tree(S, root)
    d0 = S.dist_from(root)
    # start: the longest valid single slit from the root
    best = None
    for ell in (0.5, 0.8, 1.1, 1.4, 1.7, 2.0, 2.3, 2.6):
        cand = np.flatnonzero(np.abs(d0 - ell) < 0.03)
        if len(cand) == 0:
            continue
        q = int(rng.choice(cand))
        ok, r = evaluate(S, S.path(root, q)[0], eps)
        if ok and (best is None or r["R"] < best[1]["R"]):
            best = ([(root, q)], r)
    if best is None:
        return None
    T.branches, cur = best
    hist = [cur["R"]]
    for it in range(iters):
        br = list(T.branches)
        move = rng.choice(["grow", "extend", "move"], p=[0.4, 0.35, 0.25])
        tv = T.vertices()
        if move == "grow" or len(br) == 0:
            a = int(rng.choice(tv))
            da = S.dist_from(a)
            ell = rng.uniform(0.2, 1.5)
            cand = np.flatnonzero(np.abs(da - ell) < 0.03)
            if len(cand) == 0:
                continue
            br.append((a, int(rng.choice(cand))))
        elif move == "extend":
            j = int(rng.integers(len(br)))
            a, b = br[j]
            db = S.dist_from(b)
            cand = np.flatnonzero(np.abs(db - rng.uniform(0.1, 0.6)) < 0.03)
            if len(cand) == 0:
                continue
            c = int(rng.choice(cand))
            da = S.dist_from(a)
            if da[c] <= da[b]:
                continue
            br[j] = (a, c)
        else:
            j = int(rng.integers(len(br)))
            a, b = br[j]
            db = S.dist_from(b)
            cand = np.flatnonzero(db < 0.35)
            br[j] = (a, int(rng.choice(cand)))
        verts = [root]
        for a, b in br:
            verts.extend(S.path(a, b)[0])
        ok, r = evaluate(S, np.unique(verts), eps)
        if ok and r["R"] < cur["R"]:
            T.branches, cur = br, r
        hist.append(cur["R"])
        if it % 25 == 0:
            log(f"    it {it}: R = {cur['R']:.4f} L = {cur['L']:.3f} branches {len(T.branches)}")
    return T, cur, hist


def disk_function(dist, foci, c):
    """sum_i l_i d(p_i, .) - c with weights summing to 1: D = {f < 0} is an 'ellipse'."""
    lam = np.array([w for _, w in foci])
    return sum(w * dist(p) for p, w in zip([p for p, _ in foci], lam / lam.sum())) - c


def disk_search(S, start, iters, rng, log):
    """Anneal the foci, weights and size of a generalised ellipse, from one valid ball.

    Each state is judged at its own best size: c is bisected to the largest valid value.
    """
    cache = {}

    def dist(p):
        if p not in cache:
            cache[p] = S.dist_from(p)
        return cache[p]

    def ok(r):
        return r.get("chi_D") == 1 and r.get("n_loops") == 1 and r.get("S", 9) <= TOL

    def measure(foci, c0, steps, floor):
        """Largest valid c near c0 (a few secant-like steps) and its filling."""
        g = disk_function(dist, foci, 0.0)
        got, h, c = None, 0.04, c0
        for _ in range(steps):
            r = S.filling(g, c, n_src=60)
            if ok(r):
                if got is None or r["R"] < got[1]["R"]:
                    got = (c, r)
                c += h
            else:
                # hopeless: even this too-large disk is no better than what we have
                if r.get("R", 9e9) > floor * 1.05 or c - h <= g.min() + 0.05:
                    break
                c -= h
            h /= 2
        return got

    foci = [(start[0], 1.0)]
    c, r = measure(foci, start[1], 3, 9e9) or (start[1], S.filling(dist(start[0]), start[1]))
    e = math.log(r["R"])
    best, hist = (list(foci), c, r), [r["R"]]
    for it in range(iters):
        T = 0.02 * (1 - it / iters) + 1e-4
        new = list(foci)
        j = int(rng.integers(len(new)))
        p, w = new[j]
        u = rng.random()
        if u < 0.45:
            near = np.flatnonzero(dist(p) < rng.choice([0.08, 0.2, 0.4]))
            new[j] = (int(rng.choice(near)), w)
        elif u < 0.60 and len(new) > 1:
            new[j] = (p, float(np.clip(w * math.exp(rng.normal(0, 0.4)), 0.05, 20)))
        elif u < 0.92 and len(new) < 6:
            near = np.flatnonzero(dist(p) < c)
            new.append((int(rng.choice(near)), w * float(rng.uniform(0.2, 1.0))))
        elif len(new) > 1:
            new.pop(j)
        else:
            continue
        # keep the size comparable: same enclosed area as the current disk
        q = np.quantile(disk_function(dist, new, 0.0),
                        np.mean(disk_function(dist, foci, c) < 0))
        got = measure(new, float(q), 5, math.exp(e))
        if got is not None:
            en = math.log(got[1]["R"])
            if en < e or rng.random() < math.exp((e - en) / T):
                foci, c, e = new, got[0], en
                if got[1]["R"] < best[2]["R"]:
                    full = S.filling(disk_function(dist, foci, c), 0.0, n_src=400)
                    if ok(full):
                        best = (list(foci), c, full)
        hist.append(best[2]["R"])
        if it % 50 == 0:
            log(f"    anneal {it}: best R = {best[2]['R']:.4f}, foci {len(best[0])}")
    return best[0], best[1], best[2], hist


def run(metric, log):
    mesh = curve.Mesh(NMESH)
    log(f"mesh n={NMESH}: V={len(mesh.P)} F={len(mesh.F)} chi={mesh.euler()}")
    rng = np.random.default_rng(7)
    patch0 = np.unique(mesh.F[mesh.patch == 0].ravel())
    centres = rng.choice(patch0, 36, replace=False)
    S, info = surface_for(mesh, metric)
    info["area_C"] = float(S.area.sum())
    info["area_C_over_8pi"] = float(S.area.sum() / (8 * math.pi))
    K = mesh.angle_defects(S.el)
    info["gauss_bonnet_over_pi"] = float(K.sum() / math.pi)
    vA = np.zeros(S.nv)
    np.add.at(vA, mesh.F.ravel(), np.repeat(S.area / 3, 3))
    info["K_min"], info["K_max"] = float((K / vA).min()), float((K / vA).max())
    log(f"{metric}: area/8pi = {info['area_C_over_8pi']:.6f}, GB/pi = "
        f"{info['gauss_bonnet_over_pi']:.6f}, K in [{info['K_min']:.3f}, {info['K_max']:.3f}]")
    balls = ball_scan(S, centres, log)
    ib = int(np.argmin([b["R"] for b in balls]))
    prof = ball_profile(S, balls[ib]["centre"], np.linspace(0.1, 1.6, 31))
    disks, best_D = [], None
    for seed, b in enumerate(sorted(balls, key=lambda b: b["R"])[:DISK_SEEDS]):
        log(f"  disk annealing {metric} seed {seed}")
        D, c, r, hist = disk_search(S, (b["centre"], b["r_star"]), DISK_ITERS,
                                 np.random.default_rng(200 + seed), log)
        disks.append({"seed": seed, "R": r["R"], "L": r["L"], "area": r["area"], "S": r["S"],
                      "foci": D, "c": c, "history": hist})
        if best_D is None or r["R"] < best_D[1]["R"]:
            best_D = (D, r, c)
    eps = 2.2 * float(np.mean(S.el))
    trees, best_T = [], None
    for seed in range(TREE_SEEDS):
        log(f"  tree search {metric} seed {seed}")
        got = tree_search(S, np.random.default_rng(100 + seed), eps, 80, log,
                          root=int(rng.choice(patch0)))
        if got is None:
            continue
        T, cur, hist = got
        trees.append({"seed": seed, "R": cur["R"], "L": cur["L"], "area": cur["area"],
                      "S": cur["S"], "tree_length": T.length(), "branches": len(T.branches),
                      "history": hist})
        if best_T is None or cur["R"] < best_T[1]["R"]:
            best_T = (T, cur)
    out = info | {"balls": balls, "best_ball_profile": prof, "disks": disks, "trees": trees,
                  "slit_eps": eps, "best_ball_R": balls[ib]["R"], "best_disk_R": best_D[1]["R"],
                  "best_tree_R": best_T[1]["R"] if best_T else None}
    geom = {f"{metric}_disk": np.array(best_D[0], float), f"{metric}_disk_c": best_D[2],
            f"{metric}_el": S.el,
            f"{metric}_ball": np.array([balls[ib]["centre"], balls[ib]["r_star"]])}
    if best_T:
        geom[f"{metric}_tree_vertices"] = best_T[0].vertices()
        geom[f"{metric}_tree_eps"] = eps
    log(f"{metric}: best R: ball {balls[ib]['R']:.4f}, disk {best_D[1]['R']:.4f}, tree "
        f"{out['best_tree_R']}")
    (OUT / f"part_{metric}.json").write_text(json.dumps(out, indent=1, default=float))
    np.savez_compressed(OUT / f"part_{metric}.npz", **geom)


def merge():
    parts = {m: OUT / f"part_{m}.json" for m in ("FS", "CY")}
    out = {"n_mesh": NMESH, "tol": TOL,
           "metrics": {m: json.loads(p.read_text()) for m, p in parts.items()}}
    geom = {}
    for m, p in parts.items():
        with np.load(p.with_suffix(".npz")) as z:
            geom |= dict(z)
    (OUT / "fillings.json").write_text(json.dumps(out, indent=1))
    np.savez_compressed(OUT / "fillings_best.npz", n_mesh=NMESH, **geom)
    for p in parts.values():
        p.unlink()
        p.with_suffix(".npz").unlink()


def largest_valid(S, g, tol, lo, hi, steps=9):
    """The filling with the largest c in [lo, hi] whose shortcut ratio stays within tol."""
    def at(c):
        r = S.filling(g, c, n_src=60)
        good = r.get("chi_D") == 1 and r.get("n_loops") == 1 and r.get("S", 9) <= tol
        return r if good else None

    best = at(lo)
    for _ in range(steps if best else 0):
        mid = 0.5 * (lo + hi)
        r = at(mid)
        if r:
            lo, best = mid, r
        else:
            hi = mid
    return best


def refine():
    """Re-measure the best disks on other meshes, and with stricter shortcut tolerances."""
    from scipy.spatial import cKDTree
    base = curve.Mesh(NMESH)
    rows = []
    with np.load(OUT / "fillings_best.npz") as B:
        disks = {m: (B[f"{m}_disk"], float(B[f"{m}_disk_c"])) for m in ("FS", "CY")}
    for n in (24, 36, 48, 60):
        mesh = curve.Mesh(n)
        tree = cKDTree(curve.phase_key(mesh.P))
        for metric, (foci, c) in disks.items():
            S, _ = surface_for(mesh, metric)
            ids = tree.query(curve.phase_key(base.P[foci[:, 0].astype(int)]))[1]
            f = disk_function(S.dist_from, list(zip(ids, foci[:, 1])), c)
            r = S.filling(f, 0.0, n_src=60)
            rows.append({"n": n, "metric": metric, "R": r["R"], "S": r["S"], "L": r["L"],
                         "area": r["area"], "chi_D": r["chi_D"]})
            print(rows[-1], flush=True)
    tols = []
    for metric, (foci, c) in disks.items():
        S, _ = surface_for(base, metric)
        g = disk_function(S.dist_from, foci, 0.0)
        for tol in (1.002, 1.005, TOL):
            best = largest_valid(S, g, tol, c - 0.4, c + 0.02)
            tols.append({"metric": metric, "tol": tol, "R": best and best["R"],
                         "S": best and best["S"], "L": best and best["L"]})
            print(tols[-1], flush=True)
    (OUT / "refinement.json").write_text(json.dumps({"meshes": rows, "tolerance": tols},
                                                    indent=1))


def main():
    OUT.mkdir(parents=True, exist_ok=True)
    t0 = time.time()
    log = lambda m: print(f"[{time.time() - t0:6.0f}s] {m}", flush=True)   # noqa: E731
    for what in sys.argv[1:] or ["FS", "CY", "merge", "refine"]:
        {"merge": merge, "refine": refine}.get(what, lambda: run(what, log))()


if __name__ == "__main__":
    main()
