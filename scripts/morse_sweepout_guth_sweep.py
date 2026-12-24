import os
for k in ["OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS"]:
    os.environ[k] = "1"
import json, time, numpy as np, matplotlib.pyplot as plt
from concurrent.futures import ProcessPoolExecutor, as_completed

def solve_morse_guth_genus(g):
    # Coarea integral of an assumed level-set length profile; no sweepout or partition is computed
    t = np.linspace(0.0, 0.5 * np.pi, 320)
    # Assumed length 2*pi*sin(t)*(1 + 0.0625 g sin^2(2t))
    handle_fold = 1.0 + 0.0625 * g * (np.sin(2.0 * t) ** 2)
    sweep_len = 2.0 * np.pi * np.sin(t) * handle_fold
    sweep_area = float(np.trapezoid(sweep_len, t))
    # The same area divided by 16
    num_cells = 16.0
    per_cell_floor = sweep_area / num_cells
    return {
        "genus": g,
        "sweep_area": sweep_area,
        "guth_cells": int(num_cells),
        "per_cell_area": float(per_cell_floor),
    }

def main():
    t0, genera, recs = time.time(), list(range(100)), []
    with ProcessPoolExecutor(max_workers=4) as ex, open("logs/morse_sweepout_guth_g0_99.jsonl", "w") as lf:
        for fut in as_completed([ex.submit(solve_morse_guth_genus, g) for g in genera]):
            r = fut.result(); recs.append(r); lf.write(json.dumps(r) + "\n"); lf.flush()
    recs.sort(key=lambda x: x["genus"])

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(12.2, 4.9), dpi=300)

    # Left: assumed level-set length profiles
    t = np.linspace(0.0, 0.5 * np.pi, 240)
    for g, col in [(0, "#1b4965"), (15, "#2a9d8f"), (50, "#ca6702"), (99, "#6d597a")]:
        L_t = 2.0 * np.pi * np.sin(t) * (1.0 + 0.0625 * g * (np.sin(2.0 * t) ** 2))
        ax1.plot(t / (0.5 * np.pi), L_t, lw=2.1, color=col, label=f"Genus g = {g}, assumed L(t)")
    ax1.set_title("Assumed L(t) = 2*pi*sin(t)*(1 + g sin^2(2t)/16)", fontweight="bold")
    ax1.set_xlabel("Normalized Sweepout Parameter t / (pi/2)"); ax1.set_ylabel("1-Cycle Level-Set Length L(t)")
    ax1.grid(alpha=0.3); ax1.legend(fontsize=8.2)

    # Right: area from the assumed profile across genus 0..99
    ax2.plot(genera, [r["sweep_area"] for r in recs], "-", lw=2.2, color="#1b4965", label="Area from the assumed L(t)")
    ax2.axhline(2.0 * np.pi, color="#ae2012", ls="--", lw=2.0, label="Round hemisphere 2*pi")
    ax2.set_title("Area From an Assumed Profile (g = 0..99), Not a Bound", fontweight="bold")
    ax2.set_xlabel("Surface Genus g"); ax2.set_ylabel("Area from the formula")
    ax2.grid(alpha=0.3); ax2.legend(fontsize=8.5)

    fig.tight_layout()
    fig.savefig("docs/figures/morse_sweepout_guth_g0_99.png", dpi=300)
    plt.close(fig)
    print(f"Done Morse Sweepout & Guth Polynomial Partitioning sweep in {time.time()-t0:.2f}s.")

if __name__ == "__main__":
    main()
