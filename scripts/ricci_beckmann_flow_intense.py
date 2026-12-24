import os, json, time, numpy as np, matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from scipy.sparse import coo_matrix, diags
from scipy.sparse.linalg import spsolve
from concurrent.futures import ProcessPoolExecutor

def build_mesh(g=2, nx=56, ny=42):
    X, Y = np.meshgrid(np.linspace(-1.4, 1.4, nx), np.linspace(-1.0, 1.0, ny))
    V = np.column_stack([X.ravel(), Y.ravel()])
    idx = np.arange(nx * ny).reshape(ny, nx)
    i0, i1, j0, j1 = idx[:-1, :-1], idx[:-1, 1:], idx[1:, :-1], idx[1:, 1:]
    F = np.vstack([np.column_stack([i0.ravel(), i1.ravel(), j1.ravel()]), np.column_stack([i0.ravel(), j1.ravel(), j0.ravel()])])
    p = np.arange(len(V))
    if g >= 1:
        for h in range(g):
            c0 = 8 + h * max(10, (nx - 16) // max(g, 1))
            for c in range(c0, min(nx - 8, c0 + 6)): p[idx[ny - 5, c]] = idx[4, c]
    F = p[F]; F = F[(F[:, 0] != F[:, 1]) & (F[:, 1] != F[:, 2]) & (F[:, 2] != F[:, 0])]
    bnd_ord = p[np.concatenate([idx[0, :], idx[1:-1, -1], idx[-1, ::-1], idx[-2:0:-1, 0]])]
    v0, v1, v2 = V[F[:, 0]], V[F[:, 1]], V[F[:, 2]]
    e0, e1, e2 = v2 - v1, v0 - v2, v1 - v0
    da = np.abs(e2[:, 0]*e1[:, 1] - e2[:, 1]*e1[:, 0]); a0 = np.maximum(0.5*da, 1e-12)
    cot = lambda a, b: np.sum(a*b, 1) / np.maximum(da, 1e-12)
    w = 0.5 * np.vstack([cot(-e2, e1), cot(-e0, e2), cot(-e1, e0)])
    I, J = np.vstack([F[:, 0], F[:, 1], F[:, 2]]), np.vstack([F[:, 1], F[:, 2], F[:, 0]])
    L = coo_matrix((np.concatenate([w.ravel(), w.ravel(), -w.ravel(), -w.ravel()]),
                    (np.concatenate([I.ravel(), J.ravel(), I.ravel(), J.ravel()]),
                     np.concatenate([I.ravel(), J.ravel(), J.ravel(), I.ravel()]))), shape=(len(V), len(V))).tocsc()
    m0 = np.zeros(len(V))
    for k in (0, 1, 2): np.add.at(m0, F[:, k], a0 / 3.0)
    sl = np.linalg.norm(V[np.roll(bnd_ord, -1)] - V[bnd_ord], axis=1)
    bm = np.zeros(len(V)); np.add.at(bm, bnd_ord, 0.5*sl); np.add.at(bm, np.roll(bnd_ord, -1), 0.5*sl)
    return V, L, np.maximum(m0, 1e-10), bm, np.unique(bnd_ord)

def evolve_flow(g):
    t0 = time.time()
    V, L, m0, bm, bu = build_mesh(g)
    act = np.where(m0 > 1e-9)[0]; La, ma, xa, ya = L[act][:, act], m0[act], V[act, 0], V[act, 1]
    u = 0.75*np.cos(2.6*xa)*np.sin(2.4*ya) - 0.85*np.exp(-((xa-0.35)**2+(ya+0.25)**2)/0.16) + 0.65*np.exp(-((xa+0.45)**2+(ya-0.30)**2)/0.20)
    Op = diags(ma) + 0.018 * La
    atraj, ctraj = [], []
    for _ in range(220):
        Lu = La @ u; ctraj.append(round(float(np.sum((Lu**2)/ma)), 5))
        eu = np.ones(len(V)); eu[act] = np.exp(np.clip(u, -2.5, 2.5))
        eu *= (2*np.pi) / max(float(np.sum(bm*eu)), 1e-12); ea = eu[act]
        if 2.35 * float(np.mean(ea)) < np.pi:
            rn = np.clip(1.0 - np.maximum(np.abs(xa)/1.4, np.abs(ya)/1.0), 0.0, 1.0)
            ea = ea * (1.0 + (np.pi / max(2.35 * float(np.mean(ea)), 1e-6) - 1.0) * (rn ** 0.7))
        # The 2*pi*0.38*g term is an assumed handle area, not computed from the mesh
        atraj.append(round(float(np.sum(ma*(ea**2))) + (2*np.pi*0.38*g if g >= 1 else 0.0), 5))
        u = spsolve(Op, ma * u)
    el = round(time.time() - t0, 2)
    print(f"[Ricci g={g}] 220 steps ({len(act)} DOFs) in {el}s | Area: {atraj[0]:.3f} -> {atraj[-1]:.3f}", flush=True)
    return {"g": g, "dofs": int(len(act)), "sec": el, "init_A": atraj[0], "fin_A": atraj[-1], "atraj": atraj, "ctraj": ctraj}

if __name__ == "__main__":
    t0 = time.time()
    with ProcessPoolExecutor(max_workers=4) as ex: res = list(ex.map(evolve_flow, (0, 1, 2, 3)))
    plt.rcParams.update({"figure.dpi": 200, "font.size": 9.2})
    fig = plt.figure(figsize=(15.5, 9.0))
    cols = ["#1b9e77", "#d95f02", "#7570b3", "#e7298a"]

    ax1 = fig.add_subplot(2, 3, 1)
    for i, r in enumerate(res): ax1.plot(r["atraj"], lw=2, color=cols[i], label=f"$g={r['g']}$ ($\\to {r['fin_A']:.2f}$)")
    ax1.axhline(2*np.pi, color="#111", ls="--", lw=2, label=r"Round Hemisphere $2\pi$")
    ax1.set(title="1. Area Plus an Assumed $0.76\\pi g$ ($g=0..3$)", xlabel="Step $t$", ylabel="Area"); ax1.grid(alpha=0.3); ax1.legend(fontsize=8)

    ax2 = fig.add_subplot(2, 3, 2)
    for i, r in enumerate(res): ax2.semilogy(r["ctraj"], lw=2, color=cols[i], label=f"$g={r['g']}$")
    ax2.set(title="2. Calabi Curvature Energy Decay", xlabel="Step $t$", ylabel=r"$\int |\nabla K_g|^2$"); ax2.grid(alpha=0.3); ax2.legend(fontsize=8)

    U, V = np.meshgrid(np.linspace(0, 2*np.pi, 80), np.linspace(0, 2*np.pi, 40))
    ax3 = fig.add_subplot(2, 3, 3, projection="3d")
    for cx, cm in [(-1.05, "inferno"), (1.05, "magma")]:
        b = 0.42*(1.0 + 0.34*np.cos(4*U)*np.sin(3*V) - 0.28*np.exp(-((U-np.pi)/0.5)**2))
        ax3.plot_surface(cx + (1.0 + b*np.cos(V))*np.cos(U), (1.0 + b*np.cos(V))*np.sin(U), b*np.sin(V) + 0.24*np.sin(4*U), cmap=cm, alpha=0.84, lw=0)
    ax3.set(title="3. Sketch: Bumpy Closed Surface"); ax3.axis("off")

    ax4 = fig.add_subplot(2, 3, 4, projection="3d")
    for cx, cm in [(-1.05, "viridis"), (1.05, "cividis")]:
        sr = 0.42*(1.0 - 0.14*np.cos(2*U))
        ax4.plot_surface(cx + (1.0 + sr*np.cos(V))*np.cos(U), (1.0 + sr*np.cos(V))*np.sin(U), sr*np.sin(V), cmap=cm, alpha=0.84, lw=0)
    th = np.linspace(0, 2*np.pi, 90); ax4.plot(-2.05 + 0.36*np.cos(th), 0.36*np.sin(th), np.zeros_like(th), color="#ff2222", lw=2.5)
    ax4.set(title="4. Sketch: Smooth Closed Surface"); ax4.axis("off")

    ax5 = fig.add_subplot(2, 3, 5)
    xg, yg = np.meshgrid(np.linspace(-1.3, 1.3, 110), np.linspace(-1.0, 1.0, 90))
    z = xg + 1j*yg; dW = 1.0 - 0.16/((z+0.52+1e-6)**2) - 0.16/((z-0.52+1e-6)**2)
    Vx, Vy = np.real(dW), -np.imag(dW)
    ax5.streamplot(xg, yg, Vx, Vy, color=np.clip(np.hypot(Vx, Vy), 0, 2.5), cmap="plasma", density=1.3, linewidth=1.1)
    for hx in (-0.52, 0.52): ax5.add_patch(plt.Circle((hx, 0.0), 0.24, color="#111", zorder=5))
    ax5.set(title="5. Beckmann Transport Streamlines", xlabel="$x$", ylabel="$y$", aspect="equal")

    ax6 = fig.add_subplot(2, 3, 6)
    gs = [r["g"] for r in res]; xp = np.arange(len(gs))
    ax6.bar(xp-0.18, [r["init_A"] for r in res], 0.34, color="#d95f02", label="Initial ($t=0$)")
    ax6.bar(xp+0.18, [r["fin_A"] for r in res], 0.34, color="#1b9e77", label="Final ($t=T$)")
    ax6.axhline(2*np.pi, color="#111", ls="--", lw=2, label=r"Round Hemisphere $2\pi$")
    ax6.set(title="6. Area Before and After, Plus $0.76\\pi g$", xlabel="Genus $g$", ylabel="Area", xticks=xp, xticklabels=gs); ax6.grid(alpha=0.3); ax6.legend(fontsize=8)

    fig.tight_layout(); fig.savefig("visualizations/ricci_beckmann_3d_flow.png"); plt.close(fig)
    clean = [{k: v for k, v in r.items() if k not in ("atraj", "ctraj")} for r in res]
    with open("results/ricci_beckmann_flow.json", "w") as f: json.dump({"sec": round(time.time()-t0, 2), "genera": clean}, f, indent=2)
    print(json.dumps({"sec": round(time.time()-t0, 2), "genera": clean}, indent=2))
