#!/usr/bin/env python3
"""Attack #13: 100-hour spectral / Teichmüller search for small-area fillings, genus 0-8.

Surfaces: hemisphere + g flat handles (Attack #10 builder) with N = 512 boundary nodes, so
V ranges from about 49k (g = 0) to about 104k (g = 8). Each handle is a flat cylinder of
circumference `ell` and length `L`. These are the Fenchel-Nielsen-style *length* coordinates
the search moves between tasks. Twist is NOT varied: the builder glues every cylinder
untwisted (stated in the report).

Within a task the mesh is fixed, and the metric is a conformal deformation u = B @ theta
(48 bumps, u = 0 on the boundary). The objective is an augmented Lagrangian for the boundary
constraint d_M(x, y) >= d_S1(x, y):

    Area + LAM mean(gap^2) + nu max(gap) + (rho/2) max(gap)^2 + validity penalty

`nu` is updated after every L-BFGS-B phase. Moves: parallel tempering over 4 replicas
(Gaussian proposals, replica swaps), L-BFGS-B (finite differences), and discrete
Ricci-Yamabe angle-defect flow steps. During the search d_M uses Dijkstra from 32 sources;
each task's best state is re-validated from all 512 sources, in blocks of 64.

Spectral output for each task's best state:
* the bottom 60 eigenvalues of the cotangent Laplacian (Neumann, lumped mass, shift-invert
  eigsh);
* the bottom 60 Steklov (Dirichlet-to-Neumann) eigenvalues (Schur complement, 512 x 512);
* the discrete log det' of the Laplacian, using
  pdet(M^-1 K) = (sum m) det(K_red) / prod m. This is the discrete determinant and is NOT
  zeta-renormalized (it diverges with refinement), so compare it only at a fixed mesh;
* the heat trace Z(t) = sum over the 60 eigenvalues of exp(-t lambda) for t in {0.5, 1, 2},
  and the Weyl area estimate A_W = 4 pi k / lambda_k at k = 60.

CLAUDE.md: 2 workers (the brief asked for 4), run under scripts/memguard.py --max-gb 3.
The script checkpoints after every task (at most about 30 min) and commits/pushes only its
own outputs every 2 h. At the end it renders the figure, runs a full `lake build` and pushes.
"""
import json
import math
import os
import subprocess
import sys
import time
from concurrent.futures import FIRST_COMPLETED, ProcessPoolExecutor, wait

import numpy as np
import scipy.sparse as sp
from scipy.linalg import eigh
from scipy.optimize import minimize
from scipy.sparse.csgraph import dijkstra
from scipy.sparse.linalg import eigsh, splu

import run_mcshane_coarea_ot_attack as R
from run_7hr_adversarial_search import graph, heron, lengths, yamabe_step

PI = math.pi
OUT = os.environ.get("ST_OUT", "results/intense_100hr")
REPORT = os.environ.get("ST_REPORT", "docs/reports/SPECTRAL_TEICHMULLER_100HR_RESULTS.md")
FIG = os.environ.get("ST_FIG", "visuals/spectral_teichmuller_100hr_attack.png")
WALL = int(os.environ.get("ST_WALL", "356400"))
TASK = int(os.environ.get("ST_TASK", "1500"))
PUSH = int(os.environ.get("ST_PUSH", "7200"))
NOGIT = bool(os.environ.get("ST_NOGIT"))
GENERA = [int(x) for x in os.environ.get("ST_GENERA", "0,1,2,3,4,5,6,7,8").split(",")]
NB = 512
NBASIS = 48
NSRC = 32
NEIG = 60
LAM = 1.0e4
RHO = 800.0
ELL0, L0 = 0.75, 1.5
ELL_RANGE, L_RANGE = (0.3, 1.5), (0.5, 4.0)
_CACHE = {}


# ---------------------------------------------------------------- geometry
def setup(g, ell, L):
    key = (g, round(ell, 4), round(L, 4))
    if key in _CACHE:
        return _CACHE[key]
    _CACHE.clear()                      # one mesh per worker: RAM budget
    S = R.build_surface(g, ell, L, NB) if g else R.build_surface(0, 0.0, 0.0, NB)
    if S is None:
        return None
    e1, e2, _ = R.tri_geometry(S)
    T, V = S["T"], S["V"]
    l0 = np.stack([np.linalg.norm(e2 - e1, axis=1), np.linalg.norm(e2, axis=1),
                   np.linalg.norm(e1, axis=1)], 1)
    G = R.build_graph(S).tocoo()
    rng = np.random.default_rng(4321 + g)
    Gc = G.tocsr()
    db = dijkstra(Gc, indices=np.arange(NB), min_only=True)
    cut = 1 - np.exp(-(db / 0.15) ** 2)
    centers = rng.choice(np.where(db > 0.2)[0], NBASIS, replace=False)
    B = np.exp(-(dijkstra(Gc, indices=centers).T / 0.45) ** 2) * cut[:, None]
    th = 2 * PI * np.arange(NB) / NB
    isb = np.zeros(V, bool)
    isb[:NB] = True
    st = dict(T=T, V=V, l0=l0, G=G, B=B, isb=isb, th=th,
              src=np.arange(0, NB, NB // NSRC), g=g, ell=ell, L=L)
    _CACHE[key] = st
    return st


def gaps(st, u, src):
    Gu = graph(st, u)
    out = []
    for k in range(0, len(src), 64):        # block rows: never (512 x V) at once
        s = src[k:k + 64]
        D = dijkstra(Gu, indices=s)[:, :NB]
        out.append(np.maximum(R.circ(st["th"][s][:, None], st["th"][None, :]) - D, 0))
    return np.concatenate(out)


def evaluate(st, theta, nu=0.0, full=False):
    u = st["B"] @ theta
    q = heron(lengths(st, u))
    invalid = float(np.sum(np.minimum(q, 0) ** 2)) + float((q <= 0).sum())
    area = float(np.sqrt(np.maximum(q, 0)).sum())
    gap = gaps(st, u, np.arange(NB) if full else st["src"])
    pen, mx = float((gap ** 2).mean()), float(gap.max())
    return dict(area=area, pen=pen, defect=mx, invalid=invalid,
                obj=area + LAM * pen + nu * mx + 0.5 * RHO * mx * mx + 1e3 * invalid)


# ---------------------------------------------------------------- spectra
def spectra(st, theta):
    u = st["B"] @ theta
    l = lengths(st, u)
    T, V = st["T"], st["V"]
    q = np.sqrt(np.maximum(heron(l), 1e-30))
    a2, b2, c2 = l[:, 0] ** 2, l[:, 1] ** 2, l[:, 2] ** 2
    cot = np.stack([(b2 + c2 - a2), (a2 + c2 - b2), (a2 + b2 - c2)], 1) / (4 * q[:, None])
    I = np.concatenate([T[:, 1], T[:, 2], T[:, 0]])
    J = np.concatenate([T[:, 2], T[:, 0], T[:, 1]])
    W = sp.coo_matrix((0.5 * cot.T.ravel(), (I, J)), shape=(V, V)).tocsr()
    W = W + W.T
    K = (sp.diags(np.asarray(W.sum(1)).ravel()) - W).tocsc()
    m = np.zeros(V)
    np.add.at(m, T.ravel(), np.repeat(q / 3, 3))
    lap = np.sort(eigsh(K, k=NEIG, M=sp.diags(m).tocsc(), sigma=-1e-2, which="LM",
                        return_eigenvectors=False))
    lu = splu(K[:-1, :-1].tocsc())
    logdet = float(np.sum(np.log(np.abs(lu.U.diagonal()))) + np.log(m.sum())
                   - np.sum(np.log(m)))
    del lu
    b, i = np.arange(NB), np.arange(NB, V)
    Kii = splu(K[i][:, i].tocsc())
    Kib = K[i][:, b].toarray()
    Sch = K[b][:, b].toarray() - Kib.T @ Kii.solve(Kib)
    del Kii, Kib
    Sch = 0.5 * (Sch + Sch.T)
    th = st["th"]
    edge = np.abs(np.exp(1j * th) - np.exp(1j * np.roll(th, -1)))
    mb = 0.5 * (edge + np.roll(edge, 1))
    stek = eigh(Sch, np.diag(mb), eigvals_only=True)[:NEIG]
    lp = np.maximum(lap, 0)
    heat = {str(t): float(np.exp(-t * lp).sum()) for t in (0.5, 1.0, 2.0)}
    return dict(lap=lap.tolist(), stek=stek.tolist(), logdet=logdet, heat=heat,
                weyl_area=float(4 * PI * (NEIG - 1) / lap[-1]))


# ---------------------------------------------------------------- one task
def run_chain(g, seed, fn, theta0, budget):
    t_start = time.time()
    rng = np.random.default_rng(seed)
    ell, L = fn
    st = setup(g, ell, L)
    if st is None:                          # handles do not fit: fall back to defaults
        ell, L = ELL0, L0
        st, theta0 = setup(g, ell, L), None
    temps = np.array([0.003, 0.01, 0.03, 0.1])
    nu = 0.0
    th = [np.array(theta0) if theta0 is not None else np.zeros(NBASIS) for _ in temps]
    ev = [evaluate(st, x, nu) for x in th]
    best_th, best = th[0].copy(), ev[0]
    trace, it = [], 0
    while time.time() - t_start < budget:
        it += 1
        r = it % len(temps)
        if it % 25 == 0:                    # augmented-Lagrangian L-BFGS-B phase
            res = minimize(lambda x: evaluate(st, x, nu)["obj"], best_th, method="L-BFGS-B",
                           options=dict(maxfun=2 * (NBASIS + 1), eps=1e-3))
            cand, r = res.x, 0
            nu = min(nu + RHO * evaluate(st, res.x)["defect"], 5e3)
            ev = [evaluate(st, x, nu) for x in th]
            best = evaluate(st, best_th, nu)
        elif it % 25 == 12:
            cand, r = yamabe_step(st, th[0]), 0
        else:
            cand = th[r] + rng.normal(scale=0.06 * (1 + 3 * r), size=NBASIS) * rng.random()
        e = evaluate(st, cand, nu)
        if e["obj"] < ev[r]["obj"] or rng.random() < math.exp(
                -(e["obj"] - ev[r]["obj"]) / temps[r]):
            th[r], ev[r] = cand, e
        if e["obj"] < best["obj"]:
            best_th, best = cand.copy(), e
        if it % 8 == 0:                     # replica exchange
            k = rng.integers(len(temps) - 1)
            d = (ev[k]["obj"] - ev[k + 1]["obj"]) * (1 / temps[k] - 1 / temps[k + 1])
            if d > 0 or rng.random() < math.exp(d):
                th[k], th[k + 1], ev[k], ev[k + 1] = th[k + 1], th[k], ev[k + 1], ev[k]
        trace.append([time.time() - t_start, e["area"], e["defect"], best["obj"]])
    full = evaluate(st, best_th, full=True)
    spec = spectra(st, best_th)
    return dict(g=g, seed=seed, fn=[ell, L], theta=best_th.tolist(), best=best, full=full,
                V=int(st["V"]), iters=it, nu=nu, trace=trace[::10],
                secs=time.time() - t_start, **spec)


def score(res):
    """Rank states: admissible (full defect <= 0.02) first, then by area."""
    f = res["full"]
    return f["area"] + (0.0 if f["defect"] <= 0.02 else 100.0 + f["defect"])


# ---------------------------------------------------------------- reporting / git
def write_report(state, elapsed, final=False, build=None):
    L = ["# Attack #13 — 100-hour spectral / Teichmüller filling search", "",
         f"*{'Final' if final else 'Interim'} report after {elapsed / 3600:.2f} h. Script "
         "`experiments/run_100hr_spectral_teichmuller_attack.py` (2 workers under memguard). Lean: "
         "`GromovFillingArea/SpectralTeichmuller/WeilPeterssonHeatFloor.lean`. "
         f"Figure: `{FIG}`.*", "",
         "Each row is the best state found for that genus, re-validated from all 512 boundary "
         "sources. *Adm.* means a maximum boundary-distance defect of at most 0.02. "
         "(ℓ, L) are the handle circumference and length (the Fenchel–Nielsen length "
         "coordinates; twists are not varied). λ₁ is the first nonzero Neumann Laplacian "
         "eigenvalue and σ₁ the first nonzero Steklov eigenvalue. log det′ is the discrete, "
         "unrenormalized determinant. A_W = 4π·59/λ₅₉ is the Weyl area estimate.", "",
         "| g | V | tasks | (ℓ, L) | Area | defect | Adm. | Area − 2π | λ₁ | σ₁ | "
         "log det′ | Z(1) | A_W |", "|" + "---|" * 13]
    for g in sorted(state):
        s = state[g]
        f = s["full"]
        L.append(f"| {g} | {s['V']} | {s['tasks']} | ({s['fn'][0]:.2f}, {s['fn'][1]:.2f}) | "
                 f"{f['area']:.4f} | {f['defect']:.3f} | {'Y' if f['defect'] <= 0.02 else 'N'}"
                 f" | {f['area'] - 2 * PI:+.4f} | {s['lap'][1]:.4f} | {s['stek'][1]:.4f} | "
                 f"{s['logdet']:.1f} | {s['heat']['1.0']:.3f} | {s['weyl_area']:.3f} |")
    L += ["", "**Discretization floor.** At N = 512 the undeformed hemisphere mesh has a "
          "chordal area just under 2π, and graph distances run slightly long. Admissible areas "
          "within about 1% of 2π therefore cannot be separated from mesh error. Any state "
          "below about 6.22 with a defect of at most 0.02 would need an exact re-check before "
          "anyone reads it as a counterexample.",
          "", "**Scope.** The results cover only this family: flat-handle surfaces with "
          "varying (ℓ, L) and 48-dimensional conformal deformations. They are not a proof. "
          "The Lean module proves only the elementary facts listed in its header (heat-trace "
          "positivity and monotonicity, the Weyl leading-term comparison, collar area "
          "bounds, and the Gauss–Bonnet hyperbolic area 2π(2g−1) ≥ 2π)."]
    if build is not None:
        L += ["", f"**Full `lake build` at the end of the run:** {build}"]
    open(REPORT, "w").write("\n".join(L) + "\n")


def git_push(msg, paths):
    if NOGIT:
        return
    paths = [p for p in paths if os.path.exists(p)]
    try:
        subprocess.run(["git", "add", "--"] + paths, check=True)
        r = subprocess.run(["git", "commit", "-m", msg + "\n\nCo-Authored-By: Claude Opus 5.5 "
                            "<noreply@anthropic.com>", "--"] + paths)
        if r.returncode == 0:
            subprocess.run(["git", "pull", "--rebase", "--autostash", "origin", "main"],
                           timeout=300)
            subprocess.run(["git", "push", "origin", "main"], timeout=300)
    except Exception as exc:  # keep computing even if git fails
        print("git failed:", exc, flush=True)


def propose_fn(rng, s):
    if s is None:
        return [ELL0, L0], None
    if rng.random() < 0.5:                  # exploit: same handles, continue the conformal run
        return s["fn"], s["theta"]
    ell = float(np.clip(s["fn"][0] * math.exp(rng.normal(scale=0.2)), *ELL_RANGE))
    L = float(np.clip(s["fn"][1] * math.exp(rng.normal(scale=0.25)), *L_RANGE))
    return [ell, L], None


def main():
    os.makedirs(OUT, exist_ok=True)
    ck = os.path.join(OUT, "state.json")
    state = {}
    if os.path.exists(ck):
        state = {int(k): v for k, v in json.load(open(ck)).items()}
    ek = os.path.join(OUT, "elapsed.json")    # resume the wall clock after a restart
    off = json.load(open(ek))["elapsed"] if os.path.exists(ek) else 0.0
    if off == 0.0 and state:                  # first resume: recover it from the log
        off = max(h[0] for s in state.values() for h in s.get("history", [[0]]))
    t0 = time.time() - off
    last_push = time.time()
    rng = np.random.default_rng(int(t0))
    nxt = 0
    with ProcessPoolExecutor(max_workers=2) as ex:
        running = {}
        while time.time() - t0 < WALL or running:
            while len(running) < 2 and time.time() - t0 < WALL:
                g = GENERA[nxt % len(GENERA)]
                nxt += 1
                fn, th0 = propose_fn(rng, state.get(g))
                budget = min(TASK, max(60, WALL - (time.time() - t0)))
                running[ex.submit(run_chain, g, int(rng.integers(1 << 31)), fn, th0,
                                  budget)] = g
            done, _ = wait(running, return_when=FIRST_COMPLETED)
            for fut in done:
                g = running.pop(fut)
                try:
                    res = fut.result()
                except Exception as exc:
                    print(f"task g={g} failed: {exc!r}", flush=True)
                    continue
                old = state.get(g)
                res["tasks"] = (old["tasks"] if old else 0) + 1
                res["history"] = (old.get("history", []) if old else []) + [
                    [time.time() - t0, res["full"]["area"], res["full"]["defect"],
                     res["fn"][0], res["fn"][1]]]
                if old is None or score(res) <= score(old):
                    state[g] = res
                else:
                    old["tasks"], old["history"] = res["tasks"], res["history"]
                with open(os.path.join(OUT, "tasks.jsonl"), "a") as fh:
                    fh.write(json.dumps({k: v for k, v in res.items()
                                         if k not in ("theta", "trace", "history")}) + "\n")
                json.dump(state, open(ck + ".tmp", "w"))
                os.replace(ck + ".tmp", ck)
                json.dump({"elapsed": time.time() - t0}, open(ek, "w"))
                f = res["full"]
                print(f"[{(time.time() - t0) / 3600:.2f} h] g={g} fn=({res['fn'][0]:.2f},"
                      f"{res['fn'][1]:.2f}) area={f['area']:.4f} defect={f['defect']:.3f} "
                      f"lam1={res['lap'][1]:.3f} sig1={res['stek'][1]:.3f}", flush=True)
            if time.time() - last_push > PUSH and state:
                write_report(state, time.time() - t0)
                git_push("Attack #13 (100h spectral/Teichmuller): interim checkpoint",
                         [OUT, REPORT])
                last_push = time.time()
    write_report(state, time.time() - t0, final=True)
    subprocess.run([sys.executable, "experiments/render_100hr_spectral_teichmuller_visuals.py"],
                   env=os.environ)
    build = "skipped (ST_NOGIT)"
    if not NOGIT:
        try:
            r = subprocess.run(["lake", "build"], capture_output=True, text=True,
                               timeout=4 * 3600)
            tail = (r.stdout + r.stderr).strip().splitlines()[-1:] or [""]
            build = f"exit code {r.returncode} (`{tail[0][:120]}`)"
        except Exception as exc:
            build = f"did not complete: {exc!r}"
    write_report(state, time.time() - t0, final=True, build=build)
    git_push("Attack #13 (100h spectral/Teichmuller): final results and figure",
             [OUT, REPORT, FIG])
    print("DONE", build, flush=True)


if __name__ == "__main__":
    main()
