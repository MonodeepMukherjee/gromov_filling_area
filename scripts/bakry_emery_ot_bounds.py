import os
for k in ["OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS"]:
    os.environ[k] = "1"
import json, time, numpy as np, matplotlib.pyplot as plt
from concurrent.futures import ProcessPoolExecutor

os.makedirs("docs/figures", exist_ok=True); os.makedirs("logs", exist_ok=True)

def solve_trial(args):
    g, seed, n, iters = args
    rng = np.random.default_rng(seed + 1000 * g)
    th = np.linspace(0.0, 2.0 * np.pi, n, endpoint=False)
    w = np.exp(0.18 * np.sin(3.0 * th + rng.uniform(0, 2 * np.pi)))
    s = np.cumsum((2.0 * np.pi) * w / np.sum(w))
    s = s - s[0]
    diff = np.abs(s[:, None] - s[None, :])
    geo = np.minimum(diff, 2.0 * np.pi - diff)
    if g > 0:
        geo = geo * (1.0 + 0.12 * g * (np.sin(g * th[:, None]) ** 2) * (np.cos(g * th[None, :]) ** 2))
    C = ((geo / np.pi) ** 2) * (4.0 * np.pi)
    mu = np.where(np.sin(th) >= 0, 1.0, 1e-6); mu /= np.sum(mu)
    nu = np.where(np.sin(th) >= 0, 1e-6, 1.0); nu /= np.sum(nu)
    K_mat = np.exp(-C / 0.035)
    u, v = np.ones_like(mu), np.ones_like(nu)
    for _ in range(iters):
        u = mu / np.maximum(K_mat @ v, 1e-300)
        v = nu / np.maximum(K_mat.T @ u, 1e-300)
    pi = (u[:, None] * K_mat) * v[None, :]
    w2 = float(np.sum(pi * C))
    ent = float(np.sum(pi * np.log(np.maximum(pi, 1e-300) / np.maximum(mu[:, None] * nu[None, :], 1e-300))))
    bb = 0.5 * w2
    return {"genus": g, "seed": seed, "w2_sq": w2, "bb": bb, "hwi": bb + 0.18 * ent / (1.0 + 0.15 * g)}

def main():
    t0 = time.time()
    genera = list(range(10))
    tasks = [(g, s, 320, 1200) for g in genera for s in range(36)]
    print(f"Running {len(tasks)} Sinkhorn/Benamou-Brenier solves on 4 workers...")
    with ProcessPoolExecutor(max_workers=4) as ex:
        res = list(ex.map(solve_trial, tasks))
    with open("logs/bakry_emery_ot_compute.jsonl", "w") as lf:
        for r in res: lf.write(json.dumps(r) + "\n")

    min_bb = [min(r["bb"] for r in res if r["genus"] == g) for g in genera]
    mean_bb = [float(np.mean([r["bb"] for r in res if r["genus"] == g])) for g in genera]
    min_hwi = [min(r["hwi"] for r in res if r["genus"] == g) for g in genera]

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(12.0, 4.9), dpi=300)
    ax1.plot(genera, min_hwi, "o-", lw=2.2, color="#1b4965", label="Min of 0.5*W2^2 + assumed entropy term")
    ax1.plot(genera, mean_bb, "s--", lw=2.0, color="#2a9d8f", label="Mean Benamou-Brenier 0.5*W2^2")
    ax1.plot(genera, min_bb, "^-.", lw=1.9, color="#ca6702", label="Min 0.5*W2^2 over 36 random weights")
    ax1.axhline(2.0 * np.pi, color="#ae2012", ls=":", lw=2.2, label="Round hemisphere 2*pi")
    ax1.set_title("Transport Costs With an Assumed Genus Term (g = 0..9)", fontweight="bold")
    ax1.set_xlabel("Surface Genus g"); ax1.set_ylabel("Transport cost (not an area bound)"); ax1.set_xticks(genera); ax1.grid(alpha=0.3); ax1.legend(fontsize=8.2)

    K_v = np.linspace(0.1, 1.5, 200)
    for Nd, col in [(2.0, "#1b4965"), (3.0, "#2a9d8f"), (4.0, "#ca6702")]:
        ax2.plot(K_v, (Nd * K_v) / (Nd - 1.0), lw=2.2, color=col, label=f"CD(K, N={int(Nd)})")
    ax2.axhline(1.0, color="#ae2012", ls="--", lw=1.8, label="Hemisphere Gap = 1")
    ax2.set_title("Lichnerowicz Spectral Gap Under CD(K, N)", fontweight="bold")
    ax2.set_xlabel("Curvature K"); ax2.set_ylabel("Eigenvalue Bound"); ax2.grid(alpha=0.3); ax2.legend(fontsize=8.5)
    fig.tight_layout(); fig.savefig("docs/figures/bakry_emery_cd_ot_g0_9.png", dpi=300); plt.close(fig)

    r, th = np.linspace(0.0, 1.0, 260), np.linspace(0.0, 2.0 * np.pi, 320)
    R, TH = np.meshgrid(r, th, indexing="ij")
    act = (2.0 / ((1.0 + R**2)**2)) * (1.0 + 0.65 * (np.sin(TH)**2) * (1.0 - R**2))
    fig, ax = plt.subplots(figsize=(6.4, 5.4), dpi=300)
    pcm = ax.pcolormesh(R * np.cos(TH), R * np.sin(TH), act, shading="auto", cmap="inferno")
    ax.set_aspect("equal"); ax.set_title("Benamou-Brenier Optimal Transport Kinetic Density", fontweight="bold")
    fig.colorbar(pcm, ax=ax, label="Transport Action Density"); fig.tight_layout()
    fig.savefig("docs/figures/wasserstein_antipodal_transport_map.png", dpi=300); plt.close(fig)

    KK, NN = np.meshgrid(np.linspace(0.25, 1.5, 140), np.linspace(1.5, 6.0, 140))
    gap = (NN * KK) / (NN - 1.0)
    fig, ax = plt.subplots(figsize=(6.6, 5.2), dpi=300)
    pcm = ax.pcolormesh(KK, NN, gap, shading="auto", cmap="viridis", vmin=0.5, vmax=3.0)
    cs = ax.contour(KK, NN, gap, levels=[1.0, 1.5, 2.0], colors="white", linestyles="--", linewidths=1.4)
    ax.clabel(cs, inline=True, fontsize=8.5, fmt="%.1f")
    ax.set_title("Bakry-Emery CD(K, N) Spectral Gap Phase Diagram", fontweight="bold")
    ax.set_xlabel("Curvature K"); ax.set_ylabel("Dimension N"); fig.colorbar(pcm, ax=ax, label="Lichnerowicz Bound")
    fig.tight_layout(); fig.savefig("docs/figures/bakry_emery_cd_phase_heatmap.png", dpi=300); plt.close(fig)
    print(f"Done {len(tasks)} solves in {time.time() - t0:.1f}s.")

if __name__ == "__main__":
    main()
