import os, json, time, numpy as np, matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from scipy.optimize import minimize
from scipy.sparse import coo_matrix
from scipy.sparse.linalg import spsolve
from concurrent.futures import ProcessPoolExecutor

def solve_dual(task):
    N, lam = task
    ds = np.pi / N
    s = np.linspace(0, np.pi, N, endpoint=False)
    K = (4.0 / np.pi**2) * np.sin(np.abs(s[:, None] - s[None, :])) * ds**2
    eps = 1e-6

    def obj_grad(phi):
        dphi = phi[:, None] - phi[None, :]
        sd, cd = np.sin(dphi), np.cos(dphi)
        sq = np.sqrt(sd**2 + eps**2)
        psi = float(np.sum(K * (sq - eps)))
        fn = np.roll(phi, -1); fn[-1] += np.pi
        fp = np.roll(phi, 1); fp[0] -= np.pi
        curl = lam * float(np.sum(2.0 * (1.0 - np.cos(fn - phi)) / ds))
        g_psi = 2.0 * np.sum(K * (sd * cd / sq), axis=1)
        g_curl = (2.0 * lam / ds) * (np.sin(phi - fp) - np.sin(fn - phi))
        return -(psi - curl), -(g_psi - g_curl)

    rng = np.random.default_rng(2026 + int(lam * 10000))
    inits = [s.copy()] + [np.linspace(0, np.pi, k, endpoint=False)[np.floor(s/np.pi*k).astype(int)%k] for k in (2, 3, 4, 5)] + \
            [s + sum(rng.normal(0, 0.4/f)*np.sin(2*f*s + rng.uniform(0, 2*np.pi)) for f in range(1, 7)) for _ in range(32)]
    best_v, best_p = -1e9, s.copy()
    for p0 in inits:
        r = minimize(obj_grad, p0, jac=True, method="L-BFGS-B", options={"maxiter": 500, "ftol": 1e-12})
        if -r.fun > best_v: best_v, best_p = -r.fun, r.x.copy()

    psi_ex = float(np.sum(K * np.abs(np.sin(best_p[:, None] - best_p[None, :]))))
    fn = np.roll(best_p, -1); fn[-1] += np.pi
    mk = psi_ex - lam * float(np.sum(2.0 * (1.0 - np.cos(fn - best_p)) / ds))
    lb = np.pi**2 / max(mk, 1e-9)
    return {"N": N, "lam": round(lam, 5), "M_K": round(mk, 6), "lb": round(lb, 6),
            "ratio": round(lb / (2*np.pi), 6), "defect": round(float(np.mean(np.abs(np.sin(best_p - s)))), 6), "phi": best_p.tolist()}

def disk_fem_check(nr=22, na=96, n_ang=24):
    t, th = np.linspace(0, 1, nr+1)[:, None], np.linspace(0, 2*np.pi, na, endpoint=False)[None, :]
    V = np.column_stack([(t*np.cos(th)).ravel(), (t*np.sin(th)).ravel()])
    idx = np.arange((nr+1)*na).reshape(nr+1, na)
    i0, i1, j0, j1 = idx[:-1], np.roll(idx[:-1], -1, 1), idx[1:], np.roll(idx[1:], -1, 1)
    F = np.vstack([np.column_stack([i0.ravel(), j0.ravel(), j1.ravel()]), np.column_stack([i0.ravel(), j1.ravel(), i1.ravel()])])
    p = np.arange(len(V)); p[idx[0, 1:]] = idx[0, 0]; F = p[F]; bnd = idx[-1]
    v0, v1, v2 = V[F[:, 0]], V[F[:, 1]], V[F[:, 2]]
    e0, e1, e2 = v2 - v1, v0 - v2, v1 - v0
    da = np.abs(e2[:, 0]*e1[:, 1] - e2[:, 1]*e1[:, 0]); area = np.maximum(0.5*da, 1e-14)
    cot = lambda a, b: np.sum(a*b, 1) / np.maximum(da, 1e-14)
    w = 0.5 * np.vstack([cot(-e2, e1), cot(-e0, e2), cot(-e1, e0)])
    I, J = np.vstack([F[:, 0], F[:, 1], F[:, 2]]), np.vstack([F[:, 1], F[:, 2], F[:, 0]])
    L = coo_matrix((np.concatenate([w.ravel(), w.ravel(), -w.ravel(), -w.ravel()]),
                    (np.concatenate([I.ravel(), J.ravel(), I.ravel(), J.ravel()]),
                     np.concatenate([I.ravel(), J.ravel(), J.ravel(), I.ravel()]))), shape=(len(V), len(V))).tocsc()
    rot = lambda e: np.column_stack([-e[:, 1], e[:, 0]])
    g0, g1, g2 = rot(e0)/(2*area[:, None]), rot(e1)/(2*area[:, None]), rot(e2)/(2*area[:, None])
    ba, sv, ds = th.ravel(), np.linspace(0, np.pi, n_ang, endpoint=False), np.pi / n_ang
    is_b = np.zeros(len(V), dtype=bool); is_b[bnd] = True
    free = np.where((~is_b) & (np.asarray(L.diagonal()) > 1e-12))[0]
    U = np.zeros((len(V), n_ang))
    for m, s0 in enumerate(sv):
        gb = 0.5*(np.minimum(np.abs(ba-s0), 2*np.pi-np.abs(ba-s0)) - np.minimum(np.abs(ba-s0-np.pi), 2*np.pi-np.abs(ba-s0-np.pi)))
        U[bnd, m], U[free, m] = gb, np.asarray(spsolve(L[free][:, free], -L[free][:, bnd].toarray() @ gb))
    W = g0[:, :, None]*U[F[:, 0]][:, None, :] + g1[:, :, None]*U[F[:, 1]][:, None, :] + g2[:, :, None]*U[F[:, 2]][:, None, :]
    Km = (4.0/np.pi**2) * np.abs(np.sin(sv[:, None] - sv[None, :])) * ds**2
    mk = float(np.max(np.einsum("fst,st->f", np.abs(W[:, 0, :, None]*W[:, 1, None, :] - W[:, 1, :, None]*W[:, 0, None, :]), Km)))
    return {"disk_M_K": round(mk, 6), "disk_lb": round(np.pi**2 / mk, 6)}

def plot_res(res):
    plt.rcParams.update({"figure.dpi": 180, "font.size": 9.5})
    fig, ax = plt.subplots(1, 3, figsize=(15, 4.5))
    lams, mks, lbs = [r["lam"] for r in res], [r["M_K"] for r in res], [r["lb"] for r in res]
    ax[0].plot(lams, mks, "o-", color="#d95f02", lw=2, label=r"$M_K(\lambda)$"); ax[0].axhline(np.pi/2, color="#1b9e77", ls="--", label=r"$\pi/2$")
    ax[0].set(title=r"Dual Supremum $M_K(\lambda)$", xlabel=r"$\lambda$", ylabel=r"$M_K$"); ax[0].grid(alpha=0.3); ax[0].legend()
    ax[1].plot(lams, lbs, "s-", color="#7570b3", lw=2, label=r"$\pi^2/M_K(\lambda)$"); ax[1].axhline(2*np.pi, color="#1b9e77", ls="--", label=r"$2\pi$")
    ax[1].fill_between(lams, lbs, 2*np.pi, color="#7570b3", alpha=0.12); ax[1].set(title=r"$\pi^2/M_K(\lambda)$: Not an Area Bound for $\lambda > 0$", xlabel=r"$\lambda$", ylabel=r"$\pi^2/M_K(\lambda)$"); ax[1].grid(alpha=0.3); ax[1].legend()
    s = np.linspace(0, np.pi, res[0]["N"], endpoint=False)
    ax[2].plot(s, s, "--", color="#1b9e77", label=r"$\phi(s)=s$"); ax[2].plot(s, np.array(res[0]["phi"])%np.pi, ".", color="#d95f02", ms=4, label=r"$\lambda=0$")
    ax[2].plot(s, np.array(res[-1]["phi"])%np.pi, "-", color="#7570b3", lw=2, label=f"$\\lambda={res[-1]['lam']}$")
    ax[2].set(title=r"Angle Field $\phi(s)$", xlabel="$s$", ylabel=r"$\phi(s)$"); ax[2].grid(alpha=0.3); ax[2].legend()
    fig.tight_layout(); fig.savefig("visualizations/beckmann_dual_phase_transition.png"); plt.close(fig)

if __name__ == "__main__":
    t0 = time.time()
    with ProcessPoolExecutor(max_workers=4) as ex:
        res = list(ex.map(solve_dual, [(128, l) for l in (0.0, 0.002, 0.005, 0.01, 0.02, 0.035, 0.05, 0.08, 0.12, 0.2)]))
    dm = disk_fem_check(); plot_res(res)
    clean = [{k: v for k, v in r.items() if k != "phi"} for r in res]
    with open("results/beckmann_curl_attack.json", "w") as f: json.dump({"sec": round(time.time()-t0, 2), "disk": dm, "sweep": clean}, f, indent=2)
    md = ["# Beckmann Dual + Curl Regularization Attack ($N=128$)\n", f"- Disk FEM: $M_K = {dm['disk_M_K']}$, $\\pi^2/M_K = {dm['disk_lb']}$\n- For $\\lambda > 0$ the penalty lowers $M_K(\\lambda)$, so $\\pi^2/M_K(\\lambda)$ is not an area bound\n",
          "| $\\lambda$ | $M_K(\\lambda)$ | $\\pi^2/M_K$ | Ratio to $2\\pi$ | Defect |", "|---:|---:|---:|---:|---:|"] + \
         [f"| {r['lam']} | {r['M_K']} | **{r['lb']}** | **{r['ratio']}** | {r['defect']} |" for r in clean]
    with open("results/beckmann_curl_attack.md", "w") as f: f.write("\n".join(md) + "\n")
    print("\n".join(md))
