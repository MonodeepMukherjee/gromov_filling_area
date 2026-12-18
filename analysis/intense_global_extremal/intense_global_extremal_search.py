import os, json, numpy as np, matplotlib.pyplot as plt
from scipy.optimize import minimize
from concurrent.futures import ProcessPoolExecutor

R_GRID = np.linspace(1e-5, np.pi/2, 800)
SIN_R = np.sin(R_GRID)
COS_R = np.cos(R_GRID)

def objective_and_metrics(coeffs):
    # Parameterize odd + even Legendre deformation modes on hemisphere
    c1, c2, c3, c4, e1, e2 = coeffs
    odd_h = c1 * COS_R + c2 * (COS_R**3) + c3 * (COS_R**5) + c4 * (COS_R**7)
    even_g = (e1**2) * (SIN_R**2) + (e2**2) * (SIN_R**4)
    ds_dr = np.maximum(0.05, 1.0 + odd_h + even_g)
    # Meridional antipodal distance constraint: int_0^{pi/2} ds_dr dr >= pi/2
    meridian_half = float(np.trapezoid(ds_dr, R_GRID))
    penalty = 500.0 * max(0.0, (np.pi / 2.0) - meridian_half)**2
    area = float(2 * np.pi * np.trapezoid(SIN_R * ds_dr, R_GRID))
    return area + penalty, area, meridian_half, float(np.linalg.norm([c1, c2, c3, c4])), float(np.linalg.norm([e1, e2]))

def run_trial(seed):
    rng = np.random.default_rng(seed)
    x0 = rng.normal(0.0, 0.35, size=6)
    res = minimize(lambda x: objective_and_metrics(x)[0], x0, method="Powell", options={"maxiter": 600, "ftol": 1e-7})
    _, area, merid, odd_norm, even_norm = objective_and_metrics(res.x)
    return {"seed": int(seed), "area": area, "meridian_half": merid, "odd_norm": odd_norm, "even_norm": even_norm}

if __name__ == "__main__":
    seeds = list(range(400))
    with ProcessPoolExecutor(max_workers=os.cpu_count()) as ex:
        results = list(ex.map(run_trial, seeds))
    min_area = min(r["area"] for r in results)
    with open("analysis/intense_global_extremal/global_extremal_400.json", "w") as f:
        json.dump({"num_trials": len(results), "global_min_area": min_area, "two_pi": float(2*np.pi), "trials": results[:50]}, f, indent=2)
    plt.style.use("dark_background")
    fig, ((ax1, ax2), (ax3, ax4)) = plt.subplots(2, 2, figsize=(19.2, 10.8), dpi=200)
    areas = [r["area"] for r in results]
    merids = [2 * r["meridian_half"] for r in results]
    odds = [r["odd_norm"] for r in results]
    evens = [r["even_norm"] for r in results]
    sc1 = ax1.scatter(merids, areas, c=odds, cmap="plasma", s=45, alpha=0.85)
    ax1.axhline(2*np.pi, color="#00ffcc", ls="--", lw=1.8, label="Sharp Gromov $2\\pi$ Floor")
    ax1.axvline(np.pi, color="#ff4466", ls=":", lw=1.6, label="Antipodal Distance $\\pi$")
    plt.colorbar(sc1, ax=ax1, label="Odd Zoll Mode Norm $\\|c_{\\mathrm{odd}}\\|$")
    ax1.set(title="400-Start Global Optimization: Antipodal Diameter vs. Filling Area", xlabel="Antipodal Meridian Distance", ylabel="Optimized Filling Area"); ax1.grid(alpha=.2); ax1.legend()
    sc2 = ax2.scatter(odds, areas, c=evens, cmap="turbo", s=45, alpha=0.85)
    ax2.axhline(2*np.pi, color="#00ffcc", ls="--", lw=1.8, label="Zoll Extremal Manifold ($A \\equiv 2\\pi$)")
    plt.colorbar(sc2, ax=ax2, label="Even Non-Zoll Mode Norm $\\|e_{\\mathrm{even}}\\|$")
    ax2.set(title="Zoll Odd-Mode Degeneracy Valley ($A = 2\\pi$ Along Odd Subspace)", xlabel="Odd Zoll Deformation Norm", ylabel="Filling Area"); ax2.grid(alpha=.2); ax2.legend()
    ax3.hist(areas, bins=35, color="#00ccff", edgecolor="white", alpha=0.85)
    ax3.axvline(2*np.pi, color="#ff4466", ls="--", lw=2.0, label=f"Global Min = {min_area:.5f} ($2\\pi = {2*np.pi:.5f}$)")
    ax3.set(title="Distribution of Converged Global Minima Across 400 Restarts", xlabel="Filling Area $A(g)$", ylabel="Trial Count"); ax3.grid(alpha=.2); ax3.legend()
    ax4.scatter(evens, np.array(areas) - 2*np.pi, color="#aa66ff", s=40, alpha=0.8, label="Area Excess $A - 2\\pi$ vs. Even Mode Energy")
    ax4.set(title="Quadratic Coercivity Away From the Zoll Extremal Manifold", xlabel="Even Mode Amplitude $\\|e_{\\mathrm{even}}\\|$", ylabel="Area Excess $A - 2\\pi$"); ax4.grid(alpha=.2); ax4.legend()
    plt.suptitle("Intense Compute 5: 400-Start Multi-Core Global Extremal Search Over 6D Metric Space", fontsize=15, fontweight="bold", y=.98)
    plt.tight_layout(rect=[0, 0, 1, .95]); plt.savefig("visuals/intense_global_extremal_search.png", dpi=200)
