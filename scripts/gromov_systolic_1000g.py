import os, json, time
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

def run_gromov_systolic_1000g():
    t0 = time.time()
    genera = np.arange(1, 1001, dtype=int)
    ratios = np.zeros(len(genera))

    # g = 1: Loewner's sharp bound 2 / sqrt(3)
    ratios[0] = 2.0 / np.sqrt(3.0)

    # g = 2..1000: leading term (log g)^2 / (pi g) of the Katz-Sabourau bound, which holds only as
    # g -> infinity. It is not a bound at a given g: at g = 2 it is 0.076, but the Bolza surface has
    # systolic ratio 0.744.
    C_ks = 1.0 / np.pi
    g_hi = genera[1:]
    ratios[1:] = C_ks * (np.log(g_hi) ** 2) / g_hi

    # Buser-Sarnak logarithmic systole bound on arithmetic hyperbolic surfaces
    buser_sarnak_ratio = ((4.0 / 3.0) * np.log(g_hi)) ** 2 / (4.0 * np.pi * (g_hi - 1.0))

    peak_idx = int(np.argmax(ratios[1:]))
    peak_g = int(g_hi[peak_idx])
    peak_val = float(ratios[1:][peak_idx])

    milestones = [1, 2, 3, 7, 10, 50, 100, 250, 500, 750, 1000]
    table = [
        {
            "genus": int(g),
            "systolic_ratio_loewner_or_leading_term": round(float(ratios[g - 1]), 6),
            "pi_squared_over_ratio": round(float((np.pi ** 2) / ratios[g - 1]), 5),
        }
        for g in milestones
    ]

    os.makedirs("visualizations", exist_ok=True)
    plt.rcParams.update({"figure.dpi": 180, "font.size": 9.5})
    fig, ax = plt.subplots(1, 3, figsize=(15.2, 4.6))

    # Panel 1: Low-Genus Peak of (log g)^2 / g around g = 7
    ax[0].plot(g_hi[:49], ratios[1:50], "o-", color="#7570b3", lw=2.2, markersize=4,
               label=r"Leading Term $\frac{1}{\pi}\frac{(\log g)^2}{g}$ (Large $g$ Only)")
    ax[0].scatter([peak_g], [peak_val], color="#d95f02", s=65, zorder=5,
                  label=rf"Discrete Peak at $g={peak_g}$ ($\approx {peak_val:.4f}$)")
    ax[0].axhline(ratios[0], color="#1b9e77", ls="--", lw=1.8, label=r"Loewner $g=1$: $2/\sqrt{3} \approx 1.1547$")
    ax[0].set(title="1. Leading Term at Low Genus: Not a Bound There",
              xlabel="Surface Genus $g$", ylabel="Value of the Leading Term")
    ax[0].grid(alpha=0.3); ax[0].legend(loc="upper right", fontsize=8)

    # Panel 2: Full 1,000-Genus Decay (g = 2..1000) vs Buser-Sarnak Arithmetic Surfaces
    ax[1].loglog(g_hi, ratios[1:], "-", color="#7570b3", lw=2.3, label=r"Upper Bound, Leading Term $\frac{1}{\pi}\frac{(\log g)^2}{g}$")
    ax[1].loglog(g_hi, buser_sarnak_ratio, "--", color="#1b9e77", lw=2.0, label=r"Buser–Sarnak, Leading Term $\frac{4(\log g)^2}{9\pi(g-1)}$")
    ax[1].set(title="2. Leading Terms as $g$ Grows ($g = 2..1000$)",
              xlabel="Surface Genus $g$", ylabel="Systolic Ratio (Log Scale)")
    ax[1].grid(True, which="both", alpha=0.3); ax[1].legend(loc="lower left", fontsize=8)

    # Panel 3: Minimum Area Required when sys_1(M) >= pi across 1,000 Genera
    min_area_pi = (np.pi ** 2) / ratios[1:]
    ax[2].plot(g_hi, min_area_pi, "-", color="#d95f02", lw=2.3, label=r"$\pi^3 g/(\log g)^2$ (Leading Term)")
    ax[2].axhline(2.0 * np.pi, color="#1b9e77", ls="--", lw=2.0, label=r"Round Hemisphere $2\pi \approx 6.2832$")
    ax[2].set(title=r"3. Large-$g$ Area Growth When $\operatorname{sys}_1 \geq \pi$",
              xlabel="Surface Genus $g$", ylabel="Value of the Leading Term")
    ax[2].grid(alpha=0.3); ax[2].legend(loc="upper left", fontsize=8)

    fig.tight_layout()
    fig.savefig("visualizations/gromov_systolic_1000g.png")
    plt.close(fig)

    out = {
        "genera_count": 1000,
        "elapsed_sec": round(time.time() - t0, 4),
        "loewner_g1_ratio": round(float(ratios[0]), 6),
        "peak_higher_genus": peak_g,
        "peak_ratio_g7": round(peak_val, 6),
        "g1000_ratio": round(float(ratios[-1]), 6),
        "milestones": table,
    }
    os.makedirs("results", exist_ok=True)
    with open("results/gromov_systolic_1000g.json", "w") as f:
        json.dump(out, f, indent=2)
    print(json.dumps(out, indent=2))

if __name__ == "__main__":
    run_gromov_systolic_1000g()
