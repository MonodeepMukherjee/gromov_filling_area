import os
for k in ["OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS"]:
    os.environ[k] = "1"
import json, time, numpy as np, matplotlib.pyplot as plt
from concurrent.futures import ProcessPoolExecutor

def solve_tropical_genus(g):
    # Assumed formula, not computed from a tropical curve or a surface
    cycle_area = 0.22 * g * np.pi
    area_lb = 2.0 * np.pi + cycle_area
    return {"genus": g, "betti_g": g, "area_lb": float(area_lb)}

def main():
    t0, genera = time.time(), list(range(100))
    with ProcessPoolExecutor(max_workers=4) as ex:
        recs = sorted(list(ex.map(solve_tropical_genus, genera)), key=lambda x: x["genus"])
    with open("logs/tropical_amoeba_g0_99.jsonl", "w") as lf:
        for r in recs:
            lf.write(json.dumps(r) + "\n")

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(12.2, 4.9), dpi=300)

    u = np.linspace(-3.2, 3.2, 360)
    v = np.linspace(-3.2, 3.2, 360)
    U, V = np.meshgrid(u, v)
    R1, R2 = np.exp(U), np.exp(V)
    t_coeff = 0.15
    a0, a1, a2, a3 = 1.0, R1, R2, t_coeff * R1 * R2
    s_max = np.maximum(np.maximum(a0, a1), np.maximum(a2, a3))
    in_amoeba = (2.0 * s_max <= (a0 + a1 + a2 + a3)).astype(float)
    ax1.pcolormesh(U, V, in_amoeba, shading="auto", cmap="YlGnBu", alpha=0.85)
    ax1.plot([0.0, 0.0], [-3.2, 0.0], color="#ae2012", lw=2.4, label="Tropical Spine / Tentacles")
    ax1.plot([-3.2, 0.0], [0.0, 0.0], color="#ae2012", lw=2.4)
    ax1.plot([0.0, 1.9], [0.0, 1.9], color="#ae2012", lw=2.4)
    ax1.plot([1.9, 1.9], [1.9, 3.2], color="#ae2012", lw=2.4)
    ax1.plot([1.9, 3.2], [1.9, 1.9], color="#ae2012", lw=2.4)
    ax1.set_title("Complex Amoeba A_f & Tropical Spine in R^2", fontweight="bold")
    ax1.set_xlabel("u = log|z|"); ax1.set_ylabel("v = log|w|"); ax1.legend(loc="lower right", fontsize=8.5)

    ax2.plot(genera, [r["area_lb"] for r in recs], "-", lw=2.2, color="#1b4965", label="Assumed area formula: 2*pi + 0.22 g*pi")
    ax2.axhline(2.0 * np.pi, color="#ae2012", ls="--", lw=2.0, label="Round hemisphere 2*pi")
    ax2.set_title("Assumed Area Formula (g = 0..99), Not a Bound", fontweight="bold")
    ax2.set_xlabel("Tropical Graph Genus g = E - V + 1"); ax2.set_ylabel("Area from the formula")
    ax2.grid(alpha=0.3); ax2.legend(fontsize=8.5)

    fig.tight_layout()
    fig.savefig("docs/figures/tropical_amoeba_g0_99.png", dpi=300)
    plt.close(fig)
    print(f"Done Tropical Geometry & Amoeba sweep in {time.time()-t0:.2f}s.")

if __name__ == "__main__":
    main()
