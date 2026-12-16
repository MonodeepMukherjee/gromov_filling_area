import os, json, numpy as np, matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from scipy.optimize import linprog, minimize
from concurrent.futures import ProcessPoolExecutor

def solve_kernel(N):
    ang = np.linspace(0, np.pi, N, endpoint=False)
    pairs = [(i, j) for i in range(N) for j in range(i + 1, N)]
    ii, jj = np.array([p[0] for p in pairs]), np.array([p[1] for p in pairs])
    bnd_a = np.pi * np.sin(ang[jj] - ang[ii])
    rng = np.random.default_rng(42 + N)
    samples = [ang.copy()] + [np.r_[np.zeros(k), np.full(N - k, np.pi/2)] for k in range(1, N)] + list(rng.uniform(0, np.pi, (400, N)))
    A_ub = np.vstack([np.abs(np.sin(s[jj] - s[ii])) for s in samples])
    w_opt = np.zeros(len(pairs))
    for _ in range(30):
        w_opt = linprog(-bnd_a, A_ub=A_ub, b_ub=np.ones(len(A_ub)), bounds=(0, None), method="highs").x
        best_v, best_p = 0.0, None
        for p0 in [ang.copy()] + list(rng.uniform(0, np.pi, (20, N))):
            opt = minimize(lambda p: -float(np.sum(w_opt * np.abs(np.sin(p[jj] - p[ii])))), p0, method="BFGS", options={"maxiter": 60})
            if -opt.fun > best_v: best_v, best_p = -opt.fun, opt.x % np.pi
        if best_v <= 1.0 + 1e-6: break
        A_ub = np.vstack([A_ub, np.abs(np.sin(best_p[jj] - best_p[ii]))])
    rp = rng.uniform(0, np.pi, (4000, N))
    tests = np.vstack([A_ub, np.abs(np.sin(rp[:, jj] - rp[:, ii]))])
    w_cert = w_opt / max(float(np.max(tests @ w_opt)), 1.0)
    w_unif = np.ones(len(pairs)) / float(np.max(tests @ np.ones(len(pairs))))
    W = np.zeros((N, N))
    for k, (i, j) in enumerate(pairs): W[i, j] = W[j, i] = w_cert[k]
    lp_b, u_b = float(bnd_a @ w_cert), float(bnd_a @ w_unif)
    return {"N": N, "pairs": len(pairs), "unif": round(u_b, 5), "lp": round(lp_b, 5),
            "ratio": round(lp_b / (2*np.pi), 5), "slack_pct": round(100*(2*np.pi - lp_b)/(2*np.pi), 3), "W": W.tolist()}

def plot_all(res):
    plt.rcParams.update({"figure.dpi": 180, "font.size": 9.5})
    r = res[-1]; N, W = r["N"], np.array(r["W"]) * (r["N"]*(r["N"]-1)/2)
    fig, ax = plt.subplots(1, 2, figsize=(11.5, 4.6))
    im = ax[0].imshow(W, extent=[0, np.pi, np.pi, 0], cmap="magma")
    ax[0].set(title=f"Extremal $S_x M$ Kernel $\\binom{{N}}{{2}} w^*$ ($N={N}$)", xlabel=r"$\theta_j$", ylabel=r"$\theta_i$")
    fig.colorbar(im, ax=ax[0], fraction=0.046)
    bins = {}
    for i in range(N):
        for j in range(i + 1, N):
            bins.setdefault(round(min(j - i, N - (j - i))*(np.pi/N), 6), []).append(W[i, j])
    dv = np.array(sorted(bins))
    ax[1].errorbar(dv, [np.mean(bins[k]) for k in dv], yerr=[np.std(bins[k]) for k in dv], fmt="o-", color="#d95f02", label="Extremal LP $w^*(\\Delta\\theta)$")
    df = np.linspace(0, np.pi/2, 150)
    ax[1].plot(df, (np.pi/2)*np.sin(df), "--", color="#1b9e77", label=r"Crofton $\frac{\pi}{2}\sin(\Delta\theta)$")
    ax[1].axhline(1.0, ls=":", color="#7570b3", label="Uniform (1.0)")
    ax[1].set(title=r"Angular Profile $w^*(\Delta\theta)$", xlabel=r"$\Delta\theta$", ylabel="Normalized Weight"); ax[1].grid(alpha=0.3); ax[1].legend()
    fig.tight_layout(); fig.savefig("visualizations/signed_coarea_kernel_matrix.png"); plt.close(fig)

    fig = plt.figure(figsize=(14.5, 4.4))
    u, v = np.linspace(0, 2*np.pi, 60), np.linspace(0, np.pi/2, 30)
    X, Y, Z = np.outer(np.cos(u), np.sin(v)), np.outer(np.sin(u), np.sin(v)), np.outer(np.ones_like(u), np.cos(v))
    ax1 = fig.add_subplot(1, 3, 1, projection="3d")
    ax1.plot_surface(X, Y, Z, cmap="Blues", alpha=0.32, lw=0); ax1.plot(np.cos(u), np.sin(u), 0, color="#111", lw=2)
    p0 = np.array([np.sin(0.55)*np.cos(0.45), np.sin(0.55)*np.sin(0.45), np.cos(0.55)])
    e1, e2 = np.array([-np.sin(0.45), np.cos(0.45), 0]), np.array([-np.cos(0.55)*np.cos(0.45), -np.cos(0.55)*np.sin(0.45), np.sin(0.55)])
    for th in np.linspace(0, np.pi, 8, endpoint=False):
        vec = 0.36*(np.cos(th)*e1 + np.sin(th)*e2); ax1.quiver(*p0, *vec, color="#d95f02", lw=1.4)
    ax1.set(title=r"Hemisphere $S^2_+$ & Rotating $v(\theta_j)$"); ax1.set_box_aspect([1, 1, 0.55]); ax1.axis("off")

    ax2 = fig.add_subplot(1, 3, 2); dth = np.pi/3
    UU, VV = np.meshgrid(np.linspace(0, 2*np.pi, 120), np.linspace(0, np.pi/2, 60))
    XX, YY, ZZ = np.cos(UU)*np.sin(VV), np.sin(UU)*np.sin(VV), np.cos(VV)
    P1, P2 = np.arcsin(np.clip(XX, -1, 1)), np.arcsin(np.clip(np.cos(dth)*XX + np.sin(dth)*YY, -1, 1))
    jac = np.sin(dth)*ZZ / np.sqrt(np.maximum((1 - XX**2)*(1 - (np.cos(dth)*XX + np.sin(dth)*YY)**2), 1e-3))
    cf = ax2.contourf(P1, P2, np.log1p(jac), levels=24, cmap="viridis")
    ax2.plot(np.arcsin(np.cos(u)), np.arcsin(np.cos(u - dth)), color="#f33", lw=2, label=r"$\partial M$ Image ($\pi\sin\frac{\pi}{3}$)")
    ax2.set(title=r"Coarea Image $(\Phi_i, \Phi_j)(S^2_+)$", xlabel=r"$\Phi_i$", ylabel=r"$\Phi_j$", aspect="equal"); ax2.legend(loc="lower right")
    fig.colorbar(cf, ax=ax2, fraction=0.046)

    ax3 = fig.add_subplot(1, 3, 3); Ns = [x["N"] for x in res]
    ax3.plot(Ns, [x["lp"] for x in res], "o-", color="#d95f02", lw=2, label="Extremal LP Kernel")
    ax3.plot(Ns, [x["unif"] for x in res], "s--", color="#7570b3", label="Uniform Kernel")
    ax3.axhline(2*np.pi, color="#1b9e77", lw=2, label=r"Gromov $2\pi \approx 6.2832$")
    ax3.fill_between(Ns, [x["lp"] for x in res], 2*np.pi, color="#d95f02", alpha=0.12)
    ax3.set(title="Topology-Free Area Bound", xlabel="Angles $N$", ylabel="Area Lower Bound", xticks=Ns); ax3.grid(alpha=0.3); ax3.legend()
    fig.tight_layout(); fig.savefig("visualizations/coarea_hemisphere_geometry.png"); plt.close(fig)

if __name__ == "__main__":
    with ProcessPoolExecutor(max_workers=4) as ex: res = list(ex.map(solve_kernel, [4, 6, 8, 12, 16, 24]))
    plot_all(res)
    summary = [{k: v for k, v in r.items() if k != "W"} for r in res]
    with open("results/signed_coarea_kernel.json", "w") as f: json.dump(summary, f, indent=2)
    md = ["# Signed Coarea & Pointwise $S_xM$ Kernel Optimization\n", "| $N$ | Pairs | Uniform | Extremal LP | Ratio to $2\\pi$ | Slack |", "|---:|---:|---:|---:|---:|---:|"] + \
         [f"| {r['N']} | {r['pairs']} | {r['unif']} | **{r['lp']}** | **{r['ratio']}** | {r['slack_pct']}% |" for r in summary]
    with open("results/signed_coarea_kernel.md", "w") as f: f.write("\n".join(md) + "\n")
    print("\n".join(md))
