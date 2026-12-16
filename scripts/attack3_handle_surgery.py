import os, json, numpy as np, matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

def run_collar_surgery_sweep():
    # Hyperbolic collar lemma: a simple closed geodesic of length L has an embedded collar of half-width w
    # satisfying sinh(w) * sinh(L / 2) = 1  =>  w(L) = arcsinh(1 / sinh(L / 2)).
    # Hyperbolic collar area: A_collar(L) = 2 * L * sinh(w(L)) = 2 * L / sinh(L / 2).
    # Two spherical caps of boundary length L have combined area: A_caps(L) = 2 * (L^2 / (2 * pi)) = L^2 / pi.
    Ls = np.linspace(0.15, 3.2, 300)
    sinh_w = 1.0 / np.sinh(Ls / 2.0)
    area_collar = 2.0 * Ls * sinh_w
    area_two_caps = (Ls ** 2) / np.pi
    net_savings = area_collar - area_two_caps

    # Find critical systole threshold L* where area_collar(L*) = area_two_caps(L*)
    idx_cross = int(np.where(net_savings <= 0)[0][0])
    L_star = float(Ls[idx_cross])

    sample_Ls = [0.3, 0.6, 1.0, 1.4, round(L_star, 4), 2.0]
    table = []
    for L in sample_Ls:
        ac = float(2.0 * L / np.sinh(L / 2.0))
        acap = float((L ** 2) / np.pi)
        table.append({
            "systole_L": L,
            "hyperbolic_collar_area": round(ac, 5),
            "two_caps_area_L2_pi": round(acap, 5),
            "net_area_saved": round(ac - acap, 5),
            "reduces_to_g_minus_1": bool(ac >= acap),
        })

    os.makedirs("visualizations", exist_ok=True)
    plt.rcParams.update({"figure.dpi": 180, "font.size": 9.5})
    fig, ax = plt.subplots(figsize=(8.6, 4.6))
    ax.plot(Ls, area_collar, "-", color="#1b9e77", lw=2.3, label=r"Excised Hyperbolic Collar Area $2\ell / \sinh(\ell/2)$")
    ax.plot(Ls, area_two_caps, "--", color="#d95f02", lw=2.2, label=r"Two Glued Hemisphere Caps $\ell^2 / \pi$")
    ax.fill_between(Ls, area_two_caps, area_collar, where=(area_collar >= area_two_caps),
                    color="#1b9e77", alpha=0.14, label=f"Net Area Saved ($\\ell \\leq \\ell^* \\approx {L_star:.3f}$)")
    ax.axvline(L_star, color="#7570b3", ls=":", lw=1.8, label=f"Critical Systole $\\ell^* \\approx {L_star:.3f}$")
    ax.set(title="Attack 3: Inductive Handle Surgery Collar Area vs. Two-Cap Cost",
           xlabel=r"Non-Separating Systole Length $\ell(\sigma)$", ylabel="Riemannian Area")
    ax.set_ylim([0, 4.8]); ax.grid(alpha=0.3); ax.legend(loc="upper right")
    fig.tight_layout(); fig.savefig("visualizations/attack3_collar_surgery.png"); plt.close(fig)

    os.makedirs("results", exist_ok=True)
    with open("results/attack3_handle_surgery.json", "w") as f: json.dump({"L_star": round(L_star, 5), "samples": table}, f, indent=2)
    print(json.dumps({"L_star": round(L_star, 5), "samples": table}, indent=2))

if __name__ == "__main__":
    run_collar_surgery_sweep()
