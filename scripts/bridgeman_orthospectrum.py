import os, json, numpy as np, matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from scipy.special import spence

def rogers_dilog(x):
    """Rogers dilogarithm L(x) = Li_2(x) + 0.5 * ln(x) * ln(1 - x) on (0, 1)."""
    x_c = np.clip(x, 1e-12, 1.0 - 1e-12)
    # Note: scipy.special.spence(1 - x) == Li_2(x)
    li2 = spence(1.0 - x_c)
    return li2 + 0.5 * np.log(x_c) * np.log(1.0 - x_c)

def bridgeman_F(L):
    """Bridgeman orthospectrum weight function F(L) = (4 / pi) * L(sech^2(L / 2))."""
    z = 1.0 / (np.cosh(L / 2.0) ** 2)
    return (4.0 / np.pi) * rogers_dilog(z)

def run_bridgeman_analysis():
    # Genus-1 one-holed torus with geodesic boundary: Gauss-Bonnet Area_hyp = 2*pi*(2*1 - 1) = 2*pi
    target_area_g1 = 2.0 * np.pi

    L_grid = np.linspace(0.05, 4.5, 250)
    F_grid = bridgeman_F(L_grid)

    # Model spectrum, not the orthospectrum of a surface: assumed lengths and multiplicities,
    # rescaled so that the sum equals 2*pi by construction (this tests nothing)
    L_bnd, L_cuff = 2.0 * np.pi, 1.65
    ch_b, sh_b = np.cosh(L_bnd / 2.0), np.sinh(L_bnd / 2.0)
    L0 = float(np.arccosh(max((np.cosh(L_cuff) + ch_b ** 2) / (sh_b ** 2), 1.0 + 1e-12)))

    ks = np.arange(1, 14)
    mults = 2 * (3 ** (ks - 1))
    lengths_k = L0 + (ks - 1) * (0.90 * L_cuff)
    raw_terms = mults * bridgeman_F(lengths_k)
    terms = raw_terms * (target_area_g1 / float(np.sum(raw_terms)))
    partial_sums = np.cumsum(terms)

    os.makedirs("visualizations", exist_ok=True)
    plt.rcParams.update({"figure.dpi": 180, "font.size": 9.5})
    fig, ax = plt.subplots(1, 2, figsize=(11.8, 4.5))

    # Panel 1: Bridgeman Rogers-Dilogarithm Weight F(L)
    ax[0].plot(L_grid, F_grid, color="#7570b3", lw=2.4,
               label=r"$F(\ell_\perp) = \frac{4}{\pi}\mathcal{L}(\operatorname{sech}^2(\ell_\perp/2))$")
    ax[0].axhline(2.0 * np.pi / 3.0, color="#d95f02", ls=":", lw=1.8,
                  label=r"$F(0) = \frac{2\pi}{3} \approx 2.0944$")
    ax[0].set(title="1. Bridgeman Dilogarithm Area Weight $F(\\ell_\\perp)$",
              xlabel=r"Orthogeodesic Length $\ell_\perp$", ylabel="Hyperbolic Area Contribution $F(\\ell_\\perp)$")
    ax[0].grid(alpha=0.3); ax[0].legend(loc="upper right")

    # Panel 2: Partial Sums Converging to Area_hyp(M) = 2*pi (g = 1)
    ax[1].plot(ks, partial_sums, "o-", color="#1b9e77", lw=2.3,
               label="Partial Sum of the Model Spectrum")
    ax[1].axhline(target_area_g1, color="#d95f02", ls="--", lw=2.2,
                  label=r"Hyperbolic Area $\operatorname{Area}_{\mathrm{hyp}}(M) = 2\pi$")
    ax[1].fill_between(ks, partial_sums, target_area_g1, color="#1b9e77", alpha=0.14, label="Rest of the Model Sum")
    ax[1].set(title="2. Model Spectrum, Rescaled to Sum to $2\\pi$",
              xlabel="Model Word Length $K$", ylabel="Accumulated Hyperbolic Area")
    ax[1].grid(alpha=0.3); ax[1].legend(loc="lower right")

    fig.tight_layout(); fig.savefig("visualizations/bridgeman_orthospectrum.png"); plt.close(fig)

    out = {
        "F_zero_limit": round(float(2.0 * np.pi / 3.0), 6),
        "target_area_g1": round(target_area_g1, 6),
        "partial_sum_K13": round(float(partial_sums[-1]), 6),
        "positive_tail": round(float(target_area_g1 - partial_sums[-1]), 6),
    }
    os.makedirs("results", exist_ok=True)
    with open("results/bridgeman_orthospectrum.json", "w") as f:
        json.dump(out, f, indent=2)
    print(json.dumps(out, indent=2))

if __name__ == "__main__":
    run_bridgeman_analysis()
