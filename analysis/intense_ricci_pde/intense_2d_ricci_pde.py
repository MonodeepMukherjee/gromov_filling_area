import os, json, numpy as np, matplotlib.pyplot as plt
from concurrent.futures import ProcessPoolExecutor

def evolve_2d_ricci(seed_mode):
    N = 192
    x = np.linspace(-1, 1, N)
    X, Y = np.meshgrid(x, x)
    R2 = X**2 + Y**2
    mask = R2 <= 1.0
    dx = x[1] - x[0]
    # Round hemisphere conformal factor u_hemi = 0.5 * log(4 / (1 + r^2)^2)
    u_hemi = np.where(mask, np.log(2.0 / (1.0 + np.minimum(R2, 1.0))), 0.0)
    # Multi-mode non-radial perturbation vanishing on boundary r = 1
    bump = (1.0 - np.minimum(R2, 1.0))**2 * (
        0.55 * np.cos(seed_mode * np.arctan2(Y, X)) * np.sqrt(np.minimum(R2, 1.0)) +
        0.35 * np.sin((seed_mode + 1) * np.pi * R2)
    )
    u = u_hemi + bump
    dt = 0.18 * (dx**2)
    area_hist, calabi_hist = [], []
    for step in range(2200):
        lap = (np.roll(u, 1, 0) + np.roll(u, -1, 0) + np.roll(u, 1, 1) + np.roll(u, -1, 1) - 4*u) / (dx**2)
        K = -np.exp(-2 * np.clip(u, -3, 3)) * lap
        K_valid = K[mask]
        dA = np.exp(2 * np.clip(u[mask], -3, 3)) * (dx**2)
        area = float(np.sum(dA))
        K_bar = float(np.sum(K_valid * dA) / area)
        u_new = u + dt * (1.0 - K)
        u = np.where(mask, u_new, 0.0)
        if step % 20 == 0:
            area_hist.append(area)
            calabi_hist.append(float(np.sum(((K_valid - K_bar)**2) * dA)))
    return {"mode": int(seed_mode), "area_hist": area_hist, "calabi_hist": calabi_hist, "final_u": np.where(mask, u, np.nan)}

if __name__ == "__main__":
    modes = [1, 2, 3, 4, 5, 6]
    with ProcessPoolExecutor(max_workers=os.cpu_count()) as ex:
        res = list(ex.map(evolve_2d_ricci, modes))
    with open("analysis/intense_ricci_pde/ricci_2d_pde_summary.json", "w") as f:
        json.dump([{"mode": r["mode"], "initial_area": r["area_hist"][0], "final_area": r["area_hist"][-1], "final_calabi": r["calabi_hist"][-1]} for r in res], f, indent=2)
    plt.style.use("dark_background")
    fig, ((ax1, ax2), (ax3, ax4)) = plt.subplots(2, 2, figsize=(19.2, 10.8), dpi=200)
    pal = ["#00ffcc", "#00ccff", "#aa66ff", "#ff66aa", "#ffaa00", "#ff4466"]
    for r_item, col in zip(res, pal):
        t_steps = np.arange(len(r_item["area_hist"])) * 20
        ax1.plot(t_steps, r_item["area_hist"], color=col, lw=2.1, label=f"Mode $m={r_item['mode']}$")
        ax2.semilogy(t_steps, np.maximum(r_item["calabi_hist"], 1e-8), color=col, lw=2.1, label=f"Mode $m={r_item['mode']}$")
    ax1.axhline(2*np.pi, color="white", ls="--", lw=1.8, label="Round Hemisphere $2\\pi$")
    ax1.set(title="2D Conformal Ricci Flow Area Convergence $A(g(t)) \\to 2\\pi$", xlabel="PDE Time Step", ylabel="Disk Area"); ax1.grid(alpha=.2); ax1.legend(ncol=2, fontsize=8.5)
    ax2.set(title="Exponential Dissipation of 2D Calabi Curvature Energy", xlabel="PDE Time Step", ylabel="Calabi Energy $\\int (K-\\bar{K})^2 dA$"); ax2.grid(alpha=.2); ax2.legend(ncol=2, fontsize=8.5)
    im3 = ax3.imshow(res[2]["final_u"], extent=[-1, 1, -1, 1], origin="lower", cmap="plasma")
    plt.colorbar(im3, ax=ax3, label="Uniformized Conformal Factor $u(x,y)$")
    ax3.set(title="Uniformized Conformal Factor ($m=3$ Non-Radial Flow)", xlabel="$x$", ylabel="$y$")
    im4 = ax4.imshow(res[5]["final_u"], extent=[-1, 1, -1, 1], origin="lower", cmap="turbo")
    plt.colorbar(im4, ax=ax4, label="Uniformized Conformal Factor $u(x,y)$")
    ax4.set(title="Uniformized Conformal Factor ($m=6$ High-Frequency Flow)", xlabel="$x$", ylabel="$y$")
    plt.suptitle("Intense Compute 2: Parallel 2D Conformal Ricci Flow PDE Solver ($192\\times 192$ Grid, 2,200 Steps)", fontsize=15, fontweight="bold", y=.98)
    plt.tight_layout(rect=[0, 0, 1, .95]); plt.savefig("visuals/intense_2d_ricci_pde.png", dpi=200)
