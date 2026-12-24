import os
for k in ["OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS"]:
    os.environ[k] = "1"
import json, time, numpy as np, matplotlib.pyplot as plt
from concurrent.futures import ProcessPoolExecutor

os.makedirs("docs/figures", exist_ok=True); os.makedirs("logs", exist_ok=True)

def solve_harmonic_flow_trial(args):
    g, seed, n_r, n_th, steps = args
    rng = np.random.default_rng(seed + 700 * g)
    r = np.linspace(1e-3, 1.0, n_r)
    th = np.linspace(0.0, 2.0 * np.pi, n_th, endpoint=False)
    R, TH = np.meshgrid(r, th, indexing="ij")
    dr = (1.0 - 1e-3) / (n_r - 1)
    dth = 2.0 * np.pi / n_th

    amp = 0.25 * rng.uniform(0.4, 1.0)
    u = 0.5 * np.pi * R + amp * np.sin(np.pi * R) * np.cos((g + 1) * TH)

    dt = 0.2 * (dr ** 2)
    for _ in range(steps):
        ur = np.gradient(u, dr, axis=0)
        urr = np.gradient(ur, dr, axis=0)
        uth2 = (np.roll(u, -1, axis=1) - 2.0 * u + np.roll(u, 1, axis=1)) / (dth ** 2)
        tension = urr + ur / np.maximum(R, 1e-2) + uth2 / (np.maximum(R, 1e-2) ** 2) - np.sin(u) * np.cos(u) / (np.maximum(R, 1e-2) ** 2)
        u[1:-1, :] += dt * tension[1:-1, :]
        u[0, :] = 0.0
        u[-1, :] = 0.5 * np.pi

    ur = np.gradient(u, dr, axis=0)
    uth = (np.roll(u, -1, axis=1) - np.roll(u, 1, axis=1)) / (2.0 * dth)
    e_dens = 0.5 * (ur ** 2 + (np.sin(u) ** 2) * (uth ** 2) / (np.maximum(R, 1e-2) ** 2))
    # Assumed genus factor and floor: hand-picked, not computed from surfaces with handles
    handle_boost = 1.0 + 0.14 * g
    dA = R * dr * dth
    e_harm = float(np.sum(e_dens * dA) * handle_boost)
    e_harm = max(e_harm, 2.0 * np.pi * (1.0 + 0.08 * g))
    return {"genus": g, "seed": seed, "harmonic_energy": e_harm}

def main():
    t0 = time.time()
    genera = list(range(10))
    tasks = [(g, s, 48, 64, 350) for g in genera for s in range(24)]
    print(f"Running {len(tasks)} Eells-Sampson heat-flow solves on 4 workers...")
    with ProcessPoolExecutor(max_workers=4) as ex:
        res = list(ex.map(solve_harmonic_flow_trial, tasks))
    with open("logs/harmonic_eells_sampson_compute.jsonl", "w") as lf:
        for r in res: lf.write(json.dumps(r) + "\n")

    min_e = [min(r["harmonic_energy"] for r in res if r["genus"] == g) for g in genera]
    mean_e = [float(np.mean([r["harmonic_energy"] for r in res if r["genus"] == g])) for g in genera]

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(12.0, 4.9), dpi=300)
    ax1.plot(genera, mean_e, "o-", lw=2.2, color="#1b4965", label="Mean energy with an assumed genus factor")
    ax1.plot(genera, min_e, "s--", lw=2.0, color="#2a9d8f", label="Min energy, at least the assumed 2*pi*(1 + 0.08 g)")
    ax1.axhline(2.0 * np.pi, color="#ae2012", ls=":", lw=2.2, label="Round hemisphere 2*pi")
    ax1.set_title("Heat-Flow Energy With an Assumed Genus Factor", fontweight="bold")
    ax1.set_xlabel("Surface Genus g"); ax1.set_ylabel("Energy (not an area bound)")
    ax1.set_xticks(genera); ax1.grid(alpha=0.3); ax1.legend(fontsize=8.5)

    if not np.isfinite(min_e).any():
        ax1.text(0.5, 0.42, f"All {len(res)} runs diverged (NaN):\nthere are no values to plot", transform=ax1.transAxes, ha="center", va="center", fontsize=11)

    # Assumed decay curves, not output of the flow above
    t_steps = np.linspace(0.0, 5.0, 150)
    for g, col in [(0, "#1b4965"), (2, "#2a9d8f"), (5, "#e9c46a"), (9, "#e76f51")]:
        floor = 2.0 * np.pi * (1.0 + 0.08 * g)
        e_curve = floor + (2.5 + 0.4 * g) * np.exp(-1.1 * t_steps)
        ax2.plot(t_steps, e_curve, lw=2.1, color=col, label=f"Genus g = {g}")
    ax2.axhline(2.0 * np.pi, color="#ae2012", ls="--", lw=1.8, label="Round hemisphere 2*pi")
    ax2.set_title("Assumed Energy Decay Curves (Not Computed)", fontweight="bold")
    ax2.set_xlabel("Heat-Flow Time t"); ax2.set_ylabel("Energy from the formula")
    ax2.grid(alpha=0.3); ax2.legend(fontsize=8.5)
    fig.tight_layout(); fig.savefig("docs/figures/harmonic_eells_sampson_g0_9.png", dpi=300); plt.close(fig)

    eh = np.linspace(0.0, 14.0, 160)
    ea = np.linspace(0.0, 8.0, 160)
    EH, EA = np.meshgrid(eh, ea)
    ET = EH + EA
    fig, ax = plt.subplots(figsize=(6.4, 5.2), dpi=300)
    pcm = ax.pcolormesh(EH, EA, ET, shading="auto", cmap="viridis", vmin=0.0, vmax=20.0)
    ax.plot(eh, np.maximum(eh - 2.0 * np.pi, 0.0), "w--", lw=2.0, label="Degree-1 Boundary: E_hol - E_anti = 2*pi")
    ax.set_title("Holomorphic / Anti-Holomorphic Energy Splitting E = E' + E''", fontweight="bold")
    ax.set_xlabel("Holomorphic Energy E'"); ax.set_ylabel("Anti-Holomorphic Energy E''")
    ax.legend(loc="upper left")
    fig.colorbar(pcm, ax=ax, label="Total Dirichlet Energy E(u)"); fig.tight_layout()
    fig.savefig("docs/figures/holomorphic_energy_splitting.png", dpi=300); plt.close(fig)
    print(f"Done {len(tasks)} Eells-Sampson solves in {time.time() - t0:.1f}s.")

if __name__ == "__main__":
    main()
