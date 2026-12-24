import os, json, time, numpy as np, matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from scipy.optimize import minimize, brentq
from concurrent.futures import ProcessPoolExecutor

collar_A = lambda L: 2.0 * np.maximum(L, 1e-12) / np.sinh(np.maximum(L, 1e-12) / 2.0)
caps_A = lambda L: (L ** 2) / np.pi
l_star = float(brentq(lambda L: collar_A(L) - caps_A(L), 0.5, 4.0, xtol=1e-14))

def sweep_genus(g):
    rng = np.random.default_rng(9000 + g)
    cuffs = 3 * g - 2
    bnd_c = float(2.0 * np.pi / np.sinh(np.pi))
    bers = float(2.0 * np.arccosh(6 * g - 3))
    L_all = np.vstack([rng.uniform(0.15, 4.2, (15000, cuffs)), rng.uniform(l_star, l_star + 0.85, (5000, cuffs))])
    packs = bnd_c + np.sum(collar_A(L_all), axis=1)
    thick = packs[np.min(L_all, axis=1) > l_star]
    best = float(np.min(thick)) if len(thick) else 99.0
    for _ in range(36):
        r = minimize(lambda x: bnd_c + float(np.sum(collar_A(x))) + 25.0 * max(0.0, float(np.min(x)) - bers)**2,
                     rng.uniform(l_star, min(bers, 5.5), cuffs), method="L-BFGS-B", bounds=[(l_star, 8.0)]*cuffs)
        best = min(best, float(r.fun))
    return {"g": g, "cuffs": cuffs, "bers": round(bers, 4), "thick_pack": round(best, 5),
            "gb_area": round(2*np.pi*(2*g-1), 5), "margin_2pi": round(best - 2*np.pi, 5), "n": len(L_all)}

def plot_all(res):
    plt.rcParams.update({"figure.dpi": 180, "font.size": 9.5})
    fig, ax = plt.subplots(1, 3, figsize=(15, 4.5))
    Ls = np.linspace(0.2, 3.6, 250)
    ax[0].plot(Ls, collar_A(Ls), "-", color="#1b9e77", lw=2, label=r"Collar $2\ell/\sinh(\ell/2)$")
    ax[0].plot(Ls, caps_A(Ls), "--", color="#d95f02", lw=2, label=r"2 Caps $\ell^2/\pi$")
    ax[0].axvline(l_star, color="#7570b3", ls=":", label=f"$\\ell^*\\approx{l_star:.3f}$")
    ax[0].set(title="Thin Regime: Surgery Surplus", xlabel=r"$\ell$", ylabel="Area", ylim=(0, 4.8)); ax[0].grid(alpha=0.3); ax[0].legend()

    gs = [r["g"] for r in res]
    ax[1].plot(gs, [r["thick_pack"] for r in res], "o-", color="#7570b3", lw=2, label="Thick Collar Pack")
    ax[1].plot(gs, [r["gb_area"] for r in res], "s--", color="#d95f02", label=r"Gauss-Bonnet $2\pi(2g-1)$")
    ax[1].axhline(2*np.pi, color="#1b9e77", ls="--", lw=2, label=r"Round Hemisphere $2\pi$")
    ax[1].set(title="Thick Regime: Collar Pack ($g\\geq 2$)", xlabel="Genus $g$", ylabel="Area", xticks=gs); ax[1].grid(alpha=0.3); ax[1].legend()

    L2 = np.random.default_rng(42).uniform(0.2, 4.5, (3000, 4))
    mL, pA = np.min(L2, axis=1), (2*np.pi/np.sinh(np.pi)) + np.sum(collar_A(L2), axis=1)
    ax[2].scatter(mL[mL <= l_star], pA[mL <= l_star], s=5, alpha=0.45, color="#1b9e77", label=r"Thin ($\ell_{\min}\leq\ell^*$)")
    ax[2].scatter(mL[mL > l_star], pA[mL > l_star], s=5, alpha=0.45, color="#7570b3", label=r"Thick ($\ell_{\min}>\ell^*$)")
    ax[2].axvline(l_star, color="#e7298a", ls="--"); ax[2].axhline(2*np.pi, color="#111", ls=":")
    ax[2].set(title="Genus-2 Moduli Dichotomy", xlabel=r"$\min_k \ell_k$", ylabel="Collar Sum", ylim=(2, 16)); ax[2].grid(alpha=0.3); ax[2].legend()
    fig.tight_layout(); fig.savefig("visualizations/hyperbolic_collar_intense.png"); plt.close(fig)

if __name__ == "__main__":
    t0 = time.time()
    with ProcessPoolExecutor(max_workers=4) as ex: res = list(ex.map(sweep_genus, (2, 3, 4, 5)))
    plot_all(res)
    with open("results/hyperbolic_collar_intense.json", "w") as f: json.dump({"L_star": round(l_star, 6), "sec": round(time.time()-t0, 2), "res": res}, f, indent=2)
    md = ["# Hyperbolic Collar Packing & Surgery Sweep ($g=2..5$)\n", f"- Critical Systole $\\ell^* = {l_star:.6f}$\n",
          "| Genus | Cuffs | Bers Cap | Thick Collar Pack | Hyperbolic $2\\pi(2g-1)$ | Margin Over $2\\pi$ |", "|---:|---:|---:|---:|---:|---:|"] + \
         [f"| {r['g']} | {r['cuffs']} | {r['bers']} | **{r['thick_pack']}** | {r['gb_area']} | +{r['margin_2pi']} |" for r in res]
    with open("results/hyperbolic_collar_intense.md", "w") as f: f.write("\n".join(md) + "\n")
    print("\n".join(md))
