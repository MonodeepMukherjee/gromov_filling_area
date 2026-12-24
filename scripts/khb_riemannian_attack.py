import os, json, numpy as np, matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from scipy.optimize import brentq, minimize
from concurrent.futures import ProcessPoolExecutor

# On a variable-curvature Riemannian surface (M, g) uniformized to g_hyp = e^{-2u} g:
# Each hyperbolic cuff of length l_k has Keen-Halpern-Buser collar half-width w_k = arcsinh(1 / sinh(l_k / 2)).
# By Cauchy-Schwarz on every radial slice, any Riemannian curve in the homotopy class has length >= Lambda_k,
# forcing Area_g(C_k) >= Lambda_k^2 * (2 / l_k) * sech(l_k / 2).
# Comparing against two glued hemisphere caps of area Lambda_k^2 / pi cancels Lambda_k^2 identically!
khb_riem_factor = lambda l: (2.0 / np.maximum(l, 1e-12)) / np.cosh(np.maximum(l, 1e-12) / 2.0)
l_riem_star = float(brentq(lambda l: khb_riem_factor(l) - (1.0 / np.pi), 0.2, 4.0, xtol=1e-14))

def analyze_riemannian_genus(g):
    rng = np.random.default_rng(7700 + g)
    cuffs = 3 * g - 2
    bers = float(2.0 * np.arccosh(6 * g - 3))

    # Boundary collar (k = 0): L_g(0) = 2*pi on ∂M.
    # Optimize variable conformal profile u(r) on boundary collar [0, w_0] (with l_0 = 2*pi)
    # balancing radial distance d_g(∂M, core) vs slice area int_0^{w_0} L_g(r)^2 / (l_0 cosh r) dr.
    l0 = 2.0 * np.pi
    w0 = float(np.arcsinh(1.0 / np.sinh(l0 / 2.0)))
    r_grid = np.linspace(0.0, w0, 120)
    dr = r_grid[1] - r_grid[0]

    # Sample conformal profiles e^{u(r)} on boundary collar
    bnd_areas = []
    for decay in np.linspace(0.0, 2.5, 40):
        eu = np.exp(-decay * r_grid)
        L_r = 2.0 * np.pi * eu * np.cosh(r_grid)
        area_c0 = float(np.sum((L_r ** 2) / (l0 * np.cosh(r_grid))) * dr)
        bnd_areas.append(area_c0)
    min_bnd_collar_area = float(min(bnd_areas))

    # Thick-regime Riemannian collar packing when all 3g-2 cuffs have l_k > l_riem_star
    # and Riemannian systole Lambda_k >= l_riem_star (or bounded below by antipodal non-shortcutting):
    # Minimize min_bnd_collar_area + sum_{k=1}^{3g-2} Lambda_k^2 * khb_riem_factor(l_k)
    # subject to l_riem_star <= l_k <= bers and Lambda_k >= l_riem_star.
    def thick_riem_obj(l_vec):
        # ASSUMES Lambda_k >= l_riem_star on every cuff; without that this sum bounds nothing
        return min_bnd_collar_area + float(np.sum((l_riem_star ** 2) * khb_riem_factor(l_vec)))

    best_pack = 999.0
    for _ in range(40):
        x0 = rng.uniform(l_riem_star, min(bers, 4.5), size=cuffs)
        res = minimize(thick_riem_obj, x0, method="L-BFGS-B", bounds=[(l_riem_star, bers)] * cuffs)
        best_pack = min(best_pack, float(res.fun))

    return {
        "genus": g,
        "disjoint_cuffs": cuffs,
        "bers_bound": round(bers, 4),
        "min_bnd_collar_area": round(min_bnd_collar_area, 5),
        "thick_riem_collar_pack": round(best_pack, 5),
        "two_pi_target": round(2.0 * np.pi, 5),
        "margin_over_2pi": round(best_pack - 2.0 * np.pi, 5),
    }

def plot_khb_riemannian(results):
    os.makedirs("visualizations", exist_ok=True)
    plt.rcParams.update({"figure.dpi": 180, "font.size": 9.5})
    fig, ax = plt.subplots(1, 2, figsize=(12.0, 4.6))

    ls = np.linspace(0.15, 3.2, 260)
    ax[0].plot(ls, khb_riem_factor(ls), "-", color="#1b9e77", lw=2.3,
               label=r"Riemannian Collar Efficiency $\frac{2}{\ell}\operatorname{sech}(\ell/2)$")
    ax[0].axhline(1.0 / np.pi, color="#d95f02", ls="--", lw=2.0,
                  label=r"Two-Cap Gluing Threshold $1/\pi \approx 0.3183$")
    ax[0].fill_between(ls, 1.0 / np.pi, khb_riem_factor(ls), where=(khb_riem_factor(ls) >= 1.0 / np.pi),
                       color="#1b9e77", alpha=0.14,
                       label=f"Scale-Free Surgery Surplus ($\\ell \\leq {l_riem_star:.3f}$)")
    ax[0].axvline(l_riem_star, color="#7570b3", ls=":", lw=1.8, label=f"$\\ell_{{\\mathrm{{Riem}}}}^* \\approx {l_riem_star:.4f}$")
    ax[0].set(title="Variable-Curvature Cauchy-Schwarz Collar Bound",
              xlabel=r"Uniformized Hyperbolic Cuff Length $\ell_k$",
              ylabel=r"Collar Area / $\Lambda_k^2$")
    ax[0].set_ylim([0, 1.5]); ax[0].grid(alpha=0.3); ax[0].legend(loc="upper right")

    gs = [r["genus"] for r in results]
    packs = [r["thick_riem_collar_pack"] for r in results]
    ax[1].plot(gs, packs, "o-", color="#7570b3", lw=2.3, markersize=7,
               label="Smallest Collar Sum if Every $\\Lambda_k \\geq \\ell^*$")
    ax[1].axhline(2.0 * np.pi, color="#1b9e77", ls="--", lw=2.2, label=r"Round Hemisphere $2\pi \approx 6.2832$")
    ax[1].set(title="Collar Sum Under an Assumed Cuff-Length Bound",
              xlabel="Surface Genus $g$", ylabel="Collar Sum", xticks=gs)
    ax[1].grid(alpha=0.3); ax[1].legend(loc="upper left")

    fig.tight_layout(); fig.savefig("visualizations/khb_riemannian_collars.png"); plt.close(fig)

if __name__ == "__main__":
    with ProcessPoolExecutor(max_workers=4) as ex:
        results = list(ex.map(analyze_riemannian_genus, (2, 3, 4, 5)))
    plot_khb_riemannian(results)

    os.makedirs("results", exist_ok=True)
    with open("results/khb_riemannian_attack.json", "w") as f:
        json.dump({"l_riem_star": round(l_riem_star, 6), "results": results}, f, indent=2)

    md = [
        "# Variable-Curvature Keen-Halpern-Buser Riemannian Attack ($g = 2..5$)\n",
        f"- **Scale-Free Riemannian Surgery Threshold $\\ell_{{\\mathrm{{Riem}}}}^*$:** `{l_riem_star:.6f}` (where $\\frac{{2}}{{\\ell}}\\operatorname{{sech}}(\\ell/2) = 1/\\pi$)\n- The collar pack assumes every cuff has Riemannian length at least $\\ell_{{\\mathrm{{Riem}}}}^*$, so it is not a bound for all fillings\n",
        "| Genus $g$ | Cuffs $3g-2$ | Bers Bound | Bnd Collar Area | Thick Riem Collar Pack | $2\\pi$ Target | Margin |",
        "|---:|---:|---:|---:|---:|---:|---:|",
    ] + [
        f"| {r['genus']} | {r['disjoint_cuffs']} | {r['bers_bound']} | {r['min_bnd_collar_area']} | "
        f"**{r['thick_riem_collar_pack']}** | {r['two_pi_target']} | +{r['margin_over_2pi']} |"
        for r in results
    ]
    with open("results/khb_riemannian_attack.md", "w") as f:
        f.write("\n".join(md) + "\n")
    print("\n".join(md))
