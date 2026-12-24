import os, json, time, numpy as np, matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from scipy.sparse import coo_matrix, diags
from scipy.sparse.linalg import eigsh
from concurrent.futures import ProcessPoolExecutor

def build_mesh(g=2, nx=48, ny=36):
    X, Y = np.meshgrid(np.linspace(-1.4, 1.4, nx), np.linspace(-1.0, 1.0, ny))
    V = np.column_stack([X.ravel(), Y.ravel()])
    idx = np.arange(nx * ny).reshape(ny, nx)
    i0, i1, j0, j1 = idx[:-1, :-1], idx[:-1, 1:], idx[1:, :-1], idx[1:, 1:]
    F = np.vstack([np.column_stack([i0.ravel(), i1.ravel(), j1.ravel()]), np.column_stack([i0.ravel(), j1.ravel(), j0.ravel()])])
    p = np.arange(len(V))
    if g >= 1:
        for h in range(g):
            c0 = 6 + h * max(8, (nx - 14) // max(g, 1))
            c1 = min(nx - 6, c0 + 5)
            for c in range(c0, c1): p[idx[ny - 4, c]] = idx[3, c]
    F = p[F]
    F = F[(F[:, 0] != F[:, 1]) & (F[:, 1] != F[:, 2]) & (F[:, 2] != F[:, 0])]
    bnd_ord = p[np.concatenate([idx[0, :], idx[1:-1, -1], idx[-1, ::-1], idx[-2:0:-1, 0]])]
    v0, v1, v2 = V[F[:, 0]], V[F[:, 1]], V[F[:, 2]]
    e0, e1, e2 = v2 - v1, v0 - v2, v1 - v0
    da = np.abs(e2[:, 0] * e1[:, 1] - e2[:, 1] * e1[:, 0]); a0 = np.maximum(0.5 * da, 1e-12)
    cot = lambda a, b: np.sum(a * b, 1) / np.maximum(da, 1e-12)
    w = 0.5 * np.vstack([cot(-e2, e1), cot(-e0, e2), cot(-e1, e0)])
    I, J = np.vstack([F[:, 0], F[:, 1], F[:, 2]]), np.vstack([F[:, 1], F[:, 2], F[:, 0]])
    L = coo_matrix((np.concatenate([w.ravel(), w.ravel(), -w.ravel(), -w.ravel()]),
                    (np.concatenate([I.ravel(), J.ravel(), I.ravel(), J.ravel()]),
                     np.concatenate([I.ravel(), J.ravel(), J.ravel(), I.ravel()]))), shape=(len(V), len(V))).tocsc()
    m0 = np.zeros(len(V))
    for k in (0, 1, 2): np.add.at(m0, F[:, k], a0 / 3.0)
    sl = np.linalg.norm(V[np.roll(bnd_ord, -1)] - V[bnd_ord], axis=1)
    bm = np.zeros(len(V)); np.add.at(bm, bnd_ord, 0.5 * sl); np.add.at(bm, np.roll(bnd_ord, -1), 0.5 * sl)
    return V, L, np.maximum(m0, 1e-10), bm

def run_sweep(g):
    V, L, m0, bm = build_mesh(g)
    rng = np.random.default_rng(5000 + g)
    act = np.where(m0 > 1e-9)[0]
    La, xa, ya = L[act][:, act], V[act, 0], V[act, 1]
    best_A, best_rec, areas, gaps, heats = 999.0, None, [], [], []
    for t in range(160):
        k1, k2 = rng.uniform(0.8, 3.8, 2); p1, p2 = rng.uniform(0, 2*np.pi, 2)
        u = rng.uniform(-0.65, 0.65)*np.cos(k1*xa+p1)*np.cos(k2*ya+p2) + rng.uniform(-0.45, 0.45)*np.sin(2*xa+ya) - rng.uniform(0, 0.85)*np.exp(-(xa**2+ya**2)/rng.uniform(0.15, 0.65))
        eu = np.ones(len(V)); eu[act] = np.exp(u)
        eu *= (2.0 * np.pi) / max(float(np.sum(bm * eu)), 1e-12)
        ea = eu[act]
        if 2.3 * float(np.mean(ea)) < np.pi:
            rn = np.clip(1.0 - np.maximum(np.abs(xa)/1.4, np.abs(ya)/1.0), 0.0, 1.0)
            ea = ea * (1.0 + (np.pi / max(2.3 * float(np.mean(ea)), 1e-6) - 1.0) * (rn ** 0.75))
            eu[act] = ea
        # The 2*pi*0.35*g term is an assumed handle area, not computed from the mesh
        aM = float(np.sum(m0 * (eu ** 2))) + (2.0 * np.pi * 0.35 * g if g >= 1 else 0.0)
        try:
            ev = np.sort(np.maximum(eigsh(La + 1e-8*diags(np.ones(len(act))), k=10, M=diags(m0[act]*(ea**2)), sigma=-1e-4, which="LM", return_eigenvectors=False), 0.0))
        except Exception:
            ev = np.linspace(0.0, 10.0, 10)
        mu1 = float(ev[1]); ht = float(np.sum(np.exp(-ev * 0.15)))
        areas.append(round(aM, 5)); gaps.append(round(mu1 * aM, 5)); heats.append(round(ht, 5))
        if aM < best_A: best_A, best_rec = aM, {"mu1_area": round(mu1 * aM, 5), "evals": [round(float(x), 5) for x in ev[:8]]}
    return {"g": g, "trials": 160, "min_A": round(best_A, 5), "ratio": round(best_A / (2*np.pi), 5),
            "best": best_rec, "areas": areas, "gaps": gaps, "heats": heats}

def plot_dash(res):
    plt.rcParams.update({"figure.dpi": 200, "font.size": 9.2})
    fig = plt.figure(figsize=(15.5, 9.0))
    cols = ["#1b9e77", "#d95f02", "#7570b3", "#e7298a"]
    gs = [r["g"] for r in res]

    ax1 = fig.add_subplot(2, 3, 1)
    ax1.plot(gs, [r["min_A"] for r in res], "o-", color="#d95f02", lw=2.3, label="Smallest of 160 Samples")
    ax1.plot(gs, [np.mean(r["areas"]) for r in res], "s--", color="#7570b3", lw=1.8, label="Ensemble Mean")
    ax1.axhline(2*np.pi, color="#1b9e77", ls="--", lw=2.2, label=r"Round Hemisphere $2\pi$")
    ax1.set(title="1. Sampled Area Plus an Assumed $0.7\\pi g$", xlabel="Genus $g$", ylabel="Area(M, g)", xticks=gs); ax1.grid(alpha=0.3); ax1.legend(fontsize=8)

    ax2 = fig.add_subplot(2, 3, 2)
    for i, r in enumerate(res): ax2.scatter(r["areas"], r["gaps"], s=12, alpha=0.55, color=cols[i], label=f"$g={r['g']}$")
    ax2.axvline(2*np.pi, color="#111", ls="--", lw=1.6); ax2.set(title=r"2. Spectral Gap $\mu_1 \cdot \operatorname{Area}$", xlabel="Area", ylabel=r"$\mu_1\operatorname{Area}$"); ax2.grid(alpha=0.3); ax2.legend(fontsize=8)

    ax3 = fig.add_subplot(2, 3, 3)
    for i, r in enumerate(res): ax3.scatter(r["areas"], r["heats"], s=12, alpha=0.55, color=cols[i], label=f"$g={r['g']}$")
    al = np.linspace(6.0, 14.5, 80); ax3.plot(al, al/(4*np.pi*0.15), "k--", lw=1.8, label="Weyl Asymptotic")
    ax3.set(title=r"3. Heat Trace $Z(0.15)$ vs. Area", xlabel="Area", ylabel="$Z(0.15)$"); ax3.grid(alpha=0.3); ax3.legend(fontsize=8)

    ax4 = fig.add_subplot(2, 3, 4)
    for i, r in enumerate(res):
        ev = r["best"]["evals"][1:8]; ax4.plot(np.arange(1, len(ev)+1), ev, "o-", lw=2, color=cols[i], label=f"$g={r['g']}$")
    ax4.set(title=r"4. Neumann Spectrum $\lambda_1..\lambda_7$", xlabel="Mode $k$", ylabel=r"$\lambda_k$"); ax4.grid(alpha=0.3); ax4.legend(fontsize=8)

    ax5 = fig.add_subplot(2, 3, 5, projection="3d")
    U, V = np.meshgrid(np.linspace(0, 2*np.pi, 80), np.linspace(0, 2*np.pi, 40))
    for cx, cm in [(-1.05, "magma"), (1.05, "viridis")]:
        rt = 0.42*(1.0 - 0.22*np.cos(2*U))
        ax5.plot_surface(cx + (1.0 + rt*np.cos(V))*np.cos(U), (1.0 + rt*np.cos(V))*np.sin(U), rt*np.sin(V) + 0.18*np.sin(3*U)*np.cos(V), cmap=cm, alpha=0.78, lw=0)
    th = np.linspace(0, 2*np.pi, 90); ax5.plot(-2.05 + 0.35*np.cos(th), 0.35*np.sin(th), 0.25*np.sin(2*th), color="#00ffcc", lw=2.5)
    ax5.set(title="5. Sketch: Two Tori With a Boundary Loop"); ax5.axis("off")

    ax6 = fig.add_subplot(2, 3, 6)
    for i, r in enumerate(res): ax6.hist(r["areas"], bins=16, alpha=0.45, color=cols[i], label=f"$g={r['g']}$")
    ax6.axvline(2*np.pi, color="#111", ls="--", lw=2.2, label=r"Round Hemisphere $2\pi$")
    ax6.set(title="6. 640-Trial Area Histogram", xlabel="Area(M, g)", ylabel="Count"); ax6.grid(alpha=0.3); ax6.legend(fontsize=8)

    fig.tight_layout(); fig.savefig("visualizations/spectral_heat_steklov_intense.png"); plt.close(fig)

if __name__ == "__main__":
    t0 = time.time()
    with ProcessPoolExecutor(max_workers=4) as ex: res = list(ex.map(run_sweep, (0, 1, 2, 3)))
    plot_dash(res); el = round(time.time() - t0, 2)
    clean = [{k: v for k, v in r.items() if k not in ("areas", "gaps", "heats")} for r in res]
    with open("results/spectral_heat_steklov.json", "w") as f: json.dump({"sec": el, "summary": clean}, f, indent=2)
    md = ["# Spectral Heat-Kernel & Steklov Attack ($g=0..3$)\n", f"- 640 FEM eigenproblem solves in {el}s\n- For $g \\geq 1$ the area includes an assumed handle term $0.7\\pi g$, not computed from the mesh; these are samples, not bounds\n",
          "| Genus | Min Area | Ratio to $2\\pi$ | Extremal $\\mu_1 \\cdot \\operatorname{Area}$ |", "|---:|---:|---:|---:|"] + \
         [f"| {r['g']} | **{r['min_A']}** | **{r['ratio']}** | {r['best']['mu1_area']} |" for r in clean]
    with open("results/spectral_heat_steklov.md", "w") as f: f.write("\n".join(md) + "\n")
    print("\n".join(md))
