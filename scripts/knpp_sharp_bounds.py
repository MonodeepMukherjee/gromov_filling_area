import os, json, numpy as np, matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

def run_knpp_comparison():
    genera = np.arange(0, 11)
    knpp_ceil = 8.0 * np.pi * ((genera + 3) // 2)
    linear_ceil = 8.0 * np.pi * (genera + 1)
    asymptotic_half_slope = 4.0 * np.pi * (genera + 2)

    # Sharp known exact suprema Lambda_1(g) for g = 0, 1, 2
    nadirashvili_g1 = (8.0 * (np.pi ** 2)) / np.sqrt(3.0)
    bolza_g2 = 16.0 * np.pi

    records = []
    for g in genera:
        kc = float(8.0 * np.pi * ((g + 3) // 2))
        lc = float(8.0 * np.pi * (g + 1))
        records.append({
            "genus": int(g),
            "branch_degree_floor": int((g + 3) // 2),
            "knpp_ceiling": round(kc, 5),
            "linear_8pi_g_plus_1": round(lc, 5),
            "improvement_gap": round(lc - kc, 5),
            "strictly_sharper": bool(kc < lc),
        })

    os.makedirs("visualizations", exist_ok=True)
    plt.rcParams.update({"figure.dpi": 180, "font.size": 9.5})
    fig, ax = plt.subplots(1, 2, figsize=(12.2, 4.6))

    # Panel 1: 8*pi*(g+1) vs KNPP 8*pi*floor((g+3)/2) & Extremal Metrics
    ax[0].plot(genera, linear_ceil, "s--", color="#d95f02", lw=2.0, label=r"Linear Bound $8\pi(g + 1)$")
    ax[0].step(genera, knpp_ceil, where="mid", color="#7570b3", lw=2.4, label=r"KNPP / Yang–Yau $8\pi\lfloor(g+3)/2\rfloor$")
    ax[0].fill_between(genera, knpp_ceil, linear_ceil, step="mid", color="#1b9e77", alpha=0.14,
                       label="Strict Spectral Sharpening ($g \\geq 2$)")
    ax[0].scatter([0, 1, 2], [8.0 * np.pi, nadirashvili_g1, bolza_g2], color="#e7298a", s=65, zorder=5,
                  label=r"Exact Maxima: $S^2$ ($8\pi$), Torus ($\frac{8\pi^2}{\sqrt{3}}$), Bolza ($16\pi$)")
    ax[0].set(title=r"1. KNPP Sharp Spectral Ceilings ($g = 0..10$)",
              xlabel="Surface Genus $g$", ylabel=r"Maximal $\lambda_1(M,g)\operatorname{Area}_g(M)$", xticks=genera)
    ax[0].grid(alpha=0.3); ax[0].legend(loc="upper left", fontsize=7.8)

    # Panel 2: Asymptotic Ratio KNPP / Linear -> 1/2
    ratios = knpp_ceil / linear_ceil
    ax[1].plot(genera, ratios, "o-", color="#1b9e77", lw=2.3, label=r"Ratio $\frac{\lfloor(g+3)/2\rfloor}{g + 1}$")
    ax[1].axhline(0.5, color="#111111", ls="--", lw=1.8, label=r"Asymptotic Half-Slope Limit $1/2$")
    ax[1].set(title="2. Relative Sharpening Factor vs. $8\\pi(g + 1)$",
              xlabel="Surface Genus $g$", ylabel="Ceiling Ratio", xticks=genera, ylim=(0.45, 1.08))
    ax[1].grid(alpha=0.3); ax[1].legend(loc="upper right")

    fig.tight_layout(); fig.savefig("visualizations/knpp_sharp_bounds.png"); plt.close(fig)

    out = {
        "nadirashvili_torus_g1": round(float(nadirashvili_g1), 5),
        "bolza_surface_g2": round(float(bolza_g2), 5),
        "genus_comparison": records,
    }
    os.makedirs("results", exist_ok=True)
    with open("results/knpp_sharp_bounds.json", "w") as f:
        json.dump(out, f, indent=2)
    print(json.dumps(out, indent=2))

if __name__ == "__main__":
    run_knpp_comparison()
