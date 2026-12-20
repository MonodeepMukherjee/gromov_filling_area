#!/usr/bin/env python3
"""Seven-hour adversarial search for small-area fillings of genus 0-4.

Surfaces are the hemisphere + flat-handle meshes of Attack #10 (V >= 6000, N = 256 boundary
nodes). The metric is a piecewise-flat conformal deformation, `l_ij -> l_ij exp((u_i + u_j)/2)`,
with `u = B @ theta`. `B` holds 48 smooth bumps, damped to `u = 0` on the boundary so that the
boundary length stays 2π. The objective is

    Area + LAM * mean relu(d_S1 - d_M)^2 + LAM_MAX * max relu(d_S1 - d_M)^2   (a, b on boundary)

The area is the Heron sum. `d_M` comes from multi-source Dijkstra on the 3-hop chart stencil,
whose long edges are scaled approximately, so `d_M` is an upper bound and slightly optimistic
for admissibility. Every best state is re-validated from all 256 sources.

Moves: simulated annealing, L-BFGS-B (finite differences), and discrete Yamabe/Ricci flow
steps (angle-defect flow of u, projected onto the bump basis). For each best state the script
reports the bottom 25 Laplace-Beltrami eigenvalues (cotangent stiffness, lumped mass,
shift-invert eigsh) and the bottom 25 Steklov eigenvalues (Schur complement onto the boundary
nodes, dense 256 x 256 generalized eigh).

CLAUDE.md: 2 workers at most; run under scripts/memguard.py. The script checkpoints after every
task (about 15 min) and commits/pushes only its own outputs every 45 min.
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

PI = math.pi
OUT = os.environ.get("INTENSE_OUT", "results/intense_7hr")
REPORT = os.environ.get("INTENSE_REPORT", "docs/reports/ADVERSARIAL_7HR_RESULTS.md")
FIG = os.environ.get("INTENSE_FIG", "visuals/intense_7hr_adversarial_attack.png")
WALL = int(os.environ.get("INTENSE_WALL", "24300"))
TASK = int(os.environ.get("INTENSE_TASK", "900"))
NOGIT = bool(os.environ.get("INTENSE_NOGIT"))
NB = 256
NBASIS = 48
LAM = 1.0e4
LAM_MAX = 400.0
CFG = {0: (0.0, 0.0), 1: (0.75, 1.5), 2: (0.75, 1.5), 3: (0.75, 1.5), 4: (0.75, 1.5)}
_CACHE = {}


# ---------------------------------------------------------------- geometry
def setup(g):
    if g in _CACHE:
        return _CACHE[g]
    ell, L = CFG[g]
    S = R.build_surface(g, ell, L, NB)
    e1, e2, _ = R.tri_geometry(S)
    T, V = S["T"], S["V"]
    l0 = np.stack([np.linalg.norm(e2 - e1, axis=1), np.linalg.norm(e2, axis=1),
                   np.linalg.norm(e1, axis=1)], 1)      # edge opposite vertex 0, 1, 2
    G = R.build_graph(S).tocoo()
    rng = np.random.default_rng(1234 + g)
    db = dijkstra(G.tocsr(), indices=np.arange(NB), min_only=True)
    cut = 1 - np.exp(-(db / 0.15) ** 2)
    centers = rng.choice(np.where(db > 0.2)[0], NBASIS, replace=False)
    Dc = dijkstra(G.tocsr(), indices=centers)
    B = np.exp(-(Dc.T / 0.45) ** 2) * cut[:, None]
    th = 2 * PI * np.arange(NB) / NB
    src = np.arange(0, NB, 4)
    dS = R.circ(th[src][:, None], th[None, :])
    isb = np.zeros(V, bool)
    isb[:NB] = True
    st = dict(S=S, T=T, V=V, l0=l0, G=G, B=B, dS=dS, src=src, isb=isb, th=th)
    _CACHE[g] = st
    return st


def lengths(st, u):
    T = st["T"]
    s = np.exp(0.5 * (u[T[:, [1, 2, 0]]] + u[T[:, [2, 0, 1]]]))
    return st["l0"] * s


def heron(l):
    a, b, c = l[:, 0], l[:, 1], l[:, 2]
    q = (a + b + c) * (-a + b + c) * (a - b + c) * (a + b - c) / 16
    return q


def graph(st, u):
    G = st["G"]
    w = G.data * np.exp(0.5 * (u[G.row] + u[G.col]))
    return sp.csr_matrix((w, (G.row, G.col)), shape=G.shape)


def evaluate(st, theta, full=False):
    u = st["B"] @ theta
    q = heron(lengths(st, u))
    invalid = float(np.sum(np.minimum(q, 0) ** 2)) + float((q <= 0).sum())
    area = float(np.sqrt(np.maximum(q, 0)).sum())
    src = np.arange(NB) if full else st["src"]
    D = dijkstra(graph(st, u), indices=src)[:, :NB]
    dS = R.circ(st["th"][src][:, None], st["th"][None, :])
    gap = np.maximum(dS - D, 0)
    pen = float((gap ** 2).mean())
    return dict(area=area, pen=pen, defect=float(gap.max()), invalid=invalid,
                obj=area + LAM * pen + LAM_MAX * float(gap.max()) ** 2 + 1e3 * invalid)


# ---------------------------------------------------------------- curvature flow
def angle_defect(st, u):
    l = lengths(st, u)
    a, b, c = l[:, 0], l[:, 1], l[:, 2]
    ang = np.stack([np.arccos(np.clip((b * b + c * c - a * a) / (2 * b * c), -1, 1)),
                    np.arccos(np.clip((a * a + c * c - b * b) / (2 * a * c), -1, 1)),
                    np.arccos(np.clip((a * a + b * b - c * c) / (2 * a * b), -1, 1))], 1)
    K = np.full(st["V"], 2 * PI)
    np.subtract.at(K, st["T"].ravel(), ang.ravel())
    K[st["isb"]] = 0.0
    A = np.zeros(st["V"])
    np.add.at(A, st["T"].ravel(), np.repeat(np.sqrt(np.maximum(heron(l), 0)) / 3, 3))
    return K, A


def yamabe_step(st, theta, tau=0.05):
    """u <- u - tau (K/A - mean K/A), projected onto the bump basis (Yamabe-type flow)."""
    u = st["B"] @ theta
    K, A = angle_defect(st, u)
    k = K / np.maximum(A, 1e-12)
    inner = ~st["isb"]
    du = np.zeros_like(u)
    du[inner] = -tau * (k[inner] - np.average(k[inner], weights=A[inner]))
    dth, *_ = np.linalg.lstsq(st["B"], du, rcond=None)
    return theta + np.clip(dth, -0.2, 0.2)


# ---------------------------------------------------------------- spectra
def spectra(st, theta):
    u = st["B"] @ theta
    l = lengths(st, u)
    T, V = st["T"], st["V"]
    q = np.sqrt(np.maximum(heron(l), 1e-30))
    a2, b2, c2 = l[:, 0] ** 2, l[:, 1] ** 2, l[:, 2] ** 2
    cot = np.stack([(b2 + c2 - a2), (a2 + c2 - b2), (a2 + b2 - c2)], 1) / (4 * q[:, None])
    # weight of edge opposite vertex k is cot_k / 2
    I = np.concatenate([T[:, 1], T[:, 2], T[:, 0]])
    J = np.concatenate([T[:, 2], T[:, 0], T[:, 1]])
    w = 0.5 * np.concatenate([cot[:, 0], cot[:, 1], cot[:, 2]])
    W = sp.coo_matrix((w, (I, J)), shape=(V, V)).tocsr()
    W = W + W.T
    K = sp.diags(np.asarray(W.sum(1)).ravel()) - W
    m = np.zeros(V)
    np.add.at(m, T.ravel(), np.repeat(q / 3, 3))
    M = sp.diags(m)
    lap = np.sort(eigsh(K.tocsc(), k=25, M=M.tocsc(), sigma=-1e-2, which="LM",
                        return_eigenvectors=False))
    b = np.arange(NB)
    i = np.arange(NB, V)
    Kii = splu(K[i][:, i].tocsc())
    Kib = K[i][:, b].toarray()
    Sch = K[b][:, b].toarray() - Kib.T @ Kii.solve(Kib)
    Sch = 0.5 * (Sch + Sch.T)
    bl = l  # boundary lumped mass: half of each adjacent boundary edge
    nxt = (b + 1) % NB
    th = st["th"]
    edge = np.abs(np.exp(1j * th) - np.exp(1j * th[nxt]))   # boundary edges keep u = 0
    mb = 0.5 * (edge + np.roll(edge, 1))
    del bl
    stek = eigh(Sch, np.diag(mb), eigvals_only=True)[:25]
    return lap.tolist(), stek.tolist()


# ---------------------------------------------------------------- one task
def run_chain(g, seed, theta0, budget):
    t_start = time.time()
    st = setup(g)
    rng = np.random.default_rng(seed)
    theta = np.array(theta0) if theta0 is not None else np.zeros(NBASIS)
    cur = evaluate(st, theta)
    best_th, best = theta.copy(), cur
    trace = []
    T0 = 0.05
    it = 0
    while time.time() - t_start < budget:
        it += 1
        phase = it % 10
        if phase == 0:
            res = minimize(lambda x: evaluate(st, x)["obj"], best_th, method="L-BFGS-B",
                           options=dict(maxfun=4 * (NBASIS + 1), eps=1e-3))
            cand = res.x
        elif phase == 5:
            cand = yamabe_step(st, theta)
        else:
            cand = theta + rng.normal(scale=0.08, size=NBASIS) * rng.random()
        ev = evaluate(st, cand)
        frac = (time.time() - t_start) / budget
        temp = T0 * (1 - frac) + 1e-4
        if ev["obj"] < cur["obj"] or rng.random() < math.exp(-(ev["obj"] - cur["obj"]) / temp):
            theta, cur = cand, ev
        if ev["obj"] < best["obj"]:
            best_th, best = cand.copy(), ev
        trace.append([time.time() - t_start, ev["area"], ev["defect"], cur["obj"]])
    full = evaluate(st, best_th, full=True)
    lap, stek = spectra(st, best_th)
    return dict(g=g, seed=seed, theta=best_th.tolist(), best=best, full=full, lap=lap,
                stek=stek, V=int(st["V"]), iters=it, trace=trace[::5],
                secs=time.time() - t_start)


# ---------------------------------------------------------------- reporting / git
def write_report(state, elapsed, final=False):
    lines = ["# Seven-hour adversarial filling search — results", "",
             f"*{'Final' if final else 'Interim'} report, {elapsed / 3600:.2f} h of compute. "
             "Script `experiments/run_7hr_adversarial_search.py` (2 workers under memguard). Lean: "
             "`GromovFillingArea/AdversarialMetric/DiscreteTriangleAreaFloor.lean`. "
             f"Figure: `{FIG}`.*", "",
             "Each best state is re-validated against all 256 boundary sources. "
             "*Admissible* means a maximum boundary-distance defect of at most 0.02. The "
             "graph metric slightly overestimates distances, so admissibility is approximate.",
             "",
             "| g | V | tasks | best obj | Area (full check) | defect | admissible | "
             "Area − 2π | λ₁ LB | σ₁ Steklov |", "|" + "---|" * 10]
    for g in sorted(state):
        s = state[g]
        if not s.get("full"):
            continue
        f = s["full"]
        lam1 = s["lap"][1] if len(s["lap"]) > 1 else float("nan")
        sig1 = s["stek"][1] if len(s["stek"]) > 1 else float("nan")
        lines.append(f"| {g} | {s['V']} | {s['tasks']} | {s['best']['obj']:.4f} | "
                     f"{f['area']:.4f} | {f['defect']:.3f} | "
                     f"{'Y' if f['defect'] <= 0.02 else 'N'} | {f['area'] - 2 * PI:+.4f} | "
                     f"{lam1:.4f} | {sig1:.4f} |")
    lines += ["", "**Discretization floor.** The undeformed hemisphere mesh has area 6.2824 "
              "(chordal triangles), and graph distances overestimate true distances by about "
              "0.4% on average and 2% at most. Lowering distances lowers area at roughly twice "
              "the relative rate, so admissible areas within about 1% below 2π (above about "
              "6.22) cannot be separated from mesh error."]
    lines += ["", "All findings are about "
              "this deformation family only (48-dimensional conformal deformations of fixed "
              "meshes). It is not a proof. A state below 2π with a defect of at most 0.02 "
              "would need exact re-checking before anyone reads it as a counterexample."]
    open(REPORT, "w").write("\n".join(lines) + "\n")


def git_push(msg, paths):
    if NOGIT:
        return
    paths = [p for p in paths if os.path.exists(p)]
    try:
        subprocess.run(["git", "add", "--"] + paths, check=True)
        r = subprocess.run(["git", "commit", "-m", msg + "\n\nCo-Authored-By: Claude Opus 5.5 "
                            "<noreply@anthropic.com>", "--"] + paths)
        if r.returncode == 0:
            subprocess.run(["git", "push", "origin", "main"], timeout=300)
    except Exception as exc:  # keep computing even if git fails
        print("git failed:", exc, flush=True)


def main():
    os.makedirs(OUT, exist_ok=True)
    ck = os.path.join(OUT, "state.json")
    state = {}
    if os.path.exists(ck):
        state = {int(k): v for k, v in json.load(open(ck)).items()}
    t0 = time.time()
    last_push = t0
    genera = [0, 1, 2, 3, 4]
    nxt = 0
    seed = int(t0)
    with ProcessPoolExecutor(max_workers=2) as ex:
        running = {}
        while time.time() - t0 < WALL or running:
            while len(running) < 2 and time.time() - t0 < WALL:
                g = genera[nxt % 5]
                nxt += 1
                seed += 1
                th0 = state.get(g, {}).get("theta")
                budget = min(TASK, max(60, WALL - (time.time() - t0)))
                running[ex.submit(run_chain, g, seed, th0, budget)] = g
            done, _ = wait(running, return_when=FIRST_COMPLETED)
            for fut in done:
                g = running.pop(fut)
                res = fut.result()
                old = state.get(g)
                res["tasks"] = (old["tasks"] if old else 0) + 1
                res["history"] = (old.get("history", []) if old else []) + [
                    [time.time() - t0, res["best"]["obj"], res["full"]["area"],
                     res["full"]["defect"]]]
                if old is None or res["best"]["obj"] <= old["best"]["obj"]:
                    state[g] = res
                else:
                    old["tasks"], old["history"] = res["tasks"], res["history"]
                with open(os.path.join(OUT, "tasks.jsonl"), "a") as fh:
                    fh.write(json.dumps({k: v for k, v in res.items()
                                         if k not in ("theta", "trace")}) + "\n")
                json.dump(state, open(ck, "w"))
                print(f"[{(time.time() - t0) / 60:.1f} min] g={g} obj={res['best']['obj']:.4f}"
                      f" area={res['full']['area']:.4f} defect={res['full']['defect']:.3f}",
                      flush=True)
            if time.time() - last_push > 2700:
                write_report(state, time.time() - t0)
                git_push("Intense 7h attack: interim checkpoint", [OUT, REPORT])
                last_push = time.time()
    write_report(state, time.time() - t0, final=True)
    subprocess.run([sys.executable, "experiments/render_7hr_adversarial_visuals.py"], env=os.environ)
    git_push("Intense 7h attack: final results and figure", [OUT, REPORT, FIG])
    print("DONE", flush=True)


if __name__ == "__main__":
    main()
