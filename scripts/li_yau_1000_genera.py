import os, json, time
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

def run_li_yau_1000_genera():
    t0 = time.time()
    genera = np.arange(0, 1000, dtype=int)
    branch_deg = (genera + 3) // 2
    # Branched cover conformal volume V_c(2, [g]) <= 4*pi * floor((g + 3)/2)
    vc_2 = 4.0 * np.pi * branch_deg
    # Li-Yau spectral product ceiling 2 * V_c(2, [g]) = 8*pi * floor((g + 3)/2)
    li_yau_ceil = 2.0 * vc_2
    # Normalized slope (2 * V_c(2, [g])) / (4 * pi * (g + 1)) -> 1.0 as g -> 999
    norm_slope = li_yau_ceil / (4.0 * np.pi * (genera + 1))

    milestones = [0, 1, 2, 10, 50, 100, 250, 500, 750, 999]
    table = [
        {
            "genus": int(g),
            "branched_degree": int(branch_deg[g]),
            "conformal_volume_Vc": round(float(vc_2[g]), 5),
            "li_yau_spectral_ceiling": round(float(li_yau_ceil[g]), 5),
            "normalized_slope": round(float(norm_slope[g]), 6),
        }
        for g in milestones
    ]

    os.makedirs("visualizations", exist_ok=True)
    plt.rcParams.update({"figure.dpi": 180, "font.size": 9.5})
    fig, ax = plt.subplots(1, 3, figsize=(15.2, 4.6))

    # Panel 1: Low-Genus Step Structure (g = 0..20)
    g_low = genera[:21]
    ax[0].step(g_low, vc_2[:21], where="mid", color="#1b9e77", lw=2.2, label=r"$V_c(2, [g]) \leq 4\pi\lfloor(g+3)/2\rfloor$")
    ax[0].step(g_low, li_yau_ceil[:21], where="mid", color="#7570b3", lw=2.2, label=r"$2 V_c(2, [g]) = 8\pi\lfloor(g+3)/2\rfloor$")
    ax[0].set(title="1. Low-Genus Conformal Volume Steps ($g = 0..20$)",
              xlabel="Surface Genus $g$", ylabel="Conformal Volume / Spectral Ceiling")
    ax[0].grid(alpha=0.3); ax[0].legend(loc="upper left", fontsize=8)

    # Panel 2: Full 1,000-Genus Scaling (g = 0..999)
    ax[1].plot(genera, li_yau_ceil, "-", color="#d95f02", lw=2.3, label=r"Li–Yau Ceiling $2V_c(2,[g])$ ($g=0..999$)")
    ax[1].plot(genera, 4.0 * np.pi * (genera + 2), "--", color="#111111", lw=1.6, label=r"Asymptotic Line $4\pi(g + 2)$")
    ax[1].set(title="2. 1,000-Genus Li–Yau Spectral Scaling ($g = 0..999$)",
              xlabel="Surface Genus $g$", ylabel=r"Maximal $\lambda_1(M,g)\operatorname{Area}_g(M)$")
    ax[1].grid(alpha=0.3); ax[1].legend(loc="upper left", fontsize=8)

    # Panel 3: Asymptotic Slope Convergence to 4*pi across 1,000 Genera
    ax[2].plot(genera, norm_slope, "-", color="#7570b3", lw=2.2, label=r"$\frac{2 V_c(2, [g])}{4\pi(g + 1)} \to 1$")
    ax[2].axhline(1.0, color="#1b9e77", ls="--", lw=1.8, label="Asymptotic Limit $1.0000$")
    ax[2].set(title="3. Asymptotic Conformal Slope Convergence ($g = 0..999$)",
              xlabel="Surface Genus $g$", ylabel="Normalized Slope Ratio", ylim=(0.98, 2.05))
    ax[2].grid(alpha=0.3); ax[2].legend(loc="upper right", fontsize=8)

    fig.tight_layout()
    fig.savefig("visualizations/li_yau_conformal_1000g.png")
    plt.close(fig)

    out = {
        "genera_count": 1000,
        "elapsed_sec": round(time.time() - t0, 4),
        "genus_999_Vc": round(float(vc_2[999]), 5),
        "genus_999_li_yau_ceiling": round(float(li_yau_ceil[999]), 5),
        "milestones": table,
    }
    os.makedirs("results", exist_ok=True)
    with open("results/li_yau_1000_genera.json", "w") as f:
        json.dump(out, f, indent=2)
    print(json.dumps(out, indent=2))

if __name__ == "__main__":
    run_li_yau_1000_genera()
