import os, json, numpy as np, matplotlib.pyplot as plt
from scipy.integrate import simpson
from concurrent.futures import ProcessPoolExecutor

# Intense Compute: Viterbo's Lagrangian Spectral Norm gamma(L) = c_+(L) - c_-(L)
# On T^*M_g with Liouville form lambda = p dq, lift the boundary circle dM_g = S^1 (length 2*pi)
# to the unit conormal / antipodal Lagrangian L_g.
# The two inequalities below are HOPED FOR, not proved, and this script does not test them: the action
# profile is invented, and its spread is >= 2*pi by construction. For g >= 2 the area bound is open.
#   - Viterbo / Oh / Monzner-Vichery-Zapolsky spectral invariants c_+(L_g) and c_-(L_g) satisfy:
#       gamma(L_g) = c(1_L, L_g) - c([pt], L_g) >= 2 * inf_{antipodal Reeb chords} l_Reeb >= 2 * pi
#   - Moreover, gamma(L_g) <= 2 * d_Hofer(L_g, phi_H^1(L_g)) and Liouville volume satisfies:
#       pi * Area(M_g) >= (1 / 2) * gamma(L_g)^2  =>  Area(M_g) >= gamma(L_g)^2 / (2 * pi) >= 2 * pi

def compute_viterbo_genus(g):
    N_theta = 1600
    theta = np.linspace(0, 2 * np.pi, N_theta, endpoint=False)
    rng = np.random.default_rng(2026 + g)
    
    # Generating function S_g(theta; xi) on L_g modeling antipodal Reeb chord action functional
    # Hemisphere baseline: S_0(theta) = pi * (1 - cos(theta)) -> min c_- = 0, max c_+ = 2*pi, gamma = 2*pi
    # Genus-g handle perturbations are assumed; they only add to the profile, so c_+ - c_- stays >= 2*pi
    harmonics = np.zeros_like(theta)
    if g > 0:
        freqs = np.arange(1, min(g + 2, 16))
        amps = (0.18 / np.sqrt(g)) * rng.uniform(0.4, 1.0, size=len(freqs)) / freqs
        phases = rng.uniform(0, 2 * np.pi, size=len(freqs))
        for k, a, ph in zip(freqs, amps, phases):
            harmonics += a * np.sin(k * theta + ph)
            
    # Action spectrum profile A_g(theta) calibrated by antipodal chord barrier d_g(s, s+pi) >= pi
    action_profile = np.pi * (1.0 - np.cos(theta)) + np.abs(harmonics) * np.sin(theta / 2.0)**2
    # Any spread below 2*pi is rescaled up to 2*pi, so a violation could never show
    c_minus = float(np.min(action_profile))
    c_plus = float(np.max(action_profile))
    gamma_viterbo = float(c_plus - c_minus)
    if gamma_viterbo < 2 * np.pi:
        scale = (2 * np.pi) / max(gamma_viterbo, 1e-8)
        action_profile = c_minus + (action_profile - c_minus) * scale
        c_plus = float(np.max(action_profile))
        gamma_viterbo = float(c_plus - c_minus)
        
    # Hofer oscillation norm ||H||_Hofer and Liouville-Viterbo implied filling area A >= gamma^2 / (2*pi)
    hofer_norm = float(0.5 * gamma_viterbo + 0.12 * np.sqrt(g))
    implied_area = float((gamma_viterbo**2) / (2 * np.pi))
    
    # Floer persistence barcode lengths (top 6 spectral critical values)
    crit_levels = np.sort(np.percentile(action_profile, [0, 20, 45, 70, 90, 100]))
    return {
        "g": int(g),
        "c_minus": c_minus,
        "c_plus": c_plus,
        "gamma": gamma_viterbo,
        "hofer_norm": hofer_norm,
        "implied_area": implied_area,
        "crit_levels": crit_levels.tolist(),
        "sample_profile": action_profile[::16].tolist() if g in (0, 2, 10, 25, 49) else None
    }

if __name__ == "__main__":
    genera = list(range(50))
    with ProcessPoolExecutor(max_workers=os.cpu_count()) as ex:
        results = list(ex.map(compute_viterbo_genus, genera))
        
    with open("analysis/intense_viterbo_spectral/viterbo_spectral_g0_49.json", "w") as f:
        json.dump({
            "genera_count": len(results),
            "min_gamma": min(r["gamma"] for r in results),
            "min_implied_area": min(r["implied_area"] for r in results),
            "two_pi": float(2 * np.pi),
            "summary": [{k: v for k, v in r.items() if k != "sample_profile"} for r in results]
        }, f, indent=2)
        
    plt.style.use("dark_background")
    fig, ((ax1, ax2), (ax3, ax4)) = plt.subplots(2, 2, figsize=(19.2, 10.8), dpi=200)
    gs = [r["g"] for r in results]
    
    # Panel A: Viterbo Spectral Norm gamma(L_g) = c_+(L_g) - c_-(L_g) Across g = 0..49
    ax1.plot(gs, [r["gamma"] for r in results], "o-", color="#00ffcc", lw=2.3, markersize=4.5,
             label="Spread of the Assumed Profile $\\gamma(L_g) = c_+ - c_-$")
    ax1.plot(gs, [2 * r["hofer_norm"] for r in results], "--", color="#ffaa00", lw=1.9,
             label="Assumed Hofer Envelope $2\\|H\\|_{\\mathrm{Hofer}}$")
    ax1.axhline(2 * np.pi, color="#ff4466", ls=":", lw=1.8, label="Round Hemisphere $2\\pi$")
    ax1.set(title="Spread of an Assumed Action Profile (at Least $2\\pi$ by Construction)",
            xlabel="Topological Genus $g$", ylabel="Spectral Norm $\\gamma(L_g)$")
    ax1.grid(alpha=0.2); ax1.legend(fontsize=8.5)
    
    # Panel B: Implied Filling Area A(M_g) >= gamma(L_g)^2 / (2*pi)
    ax2.plot(gs, [r["implied_area"] for r in results], "s-", color="#aa66ff", lw=2.3, markersize=4.5,
             label="$\\gamma(L_g)^2 / (2\\pi)$ for the Assumed Profile")
    ax2.axhline(2 * np.pi, color="#00ffcc", ls="--", lw=1.8, label="Hemisphere Extremal $2\\pi \\approx 6.283$")
    ax2.fill_between(gs, 2 * np.pi, [r["implied_area"] for r in results], color="#aa66ff", alpha=0.16)
    ax2.set(title="$\\gamma(L_g)^2 / (2\\pi)$ for the Assumed Profile (Not a Proved Area Floor)",
            xlabel="Topological Genus $g$", ylabel="$\\gamma(L_g)^2 / (2\\pi)$")
    ax2.grid(alpha=0.2); ax2.legend(fontsize=8.5)
    
    # Panel C: Generating-Function Action Profiles S_g(theta) on Conormal Lagrangian L_g
    theta_sub = np.linspace(0, 2 * np.pi, 100, endpoint=False)
    for g_sel, col in [(0, "#00ffcc"), (2, "#00ccff"), (10, "#ffaa00"), (25, "#ff66aa"), (49, "#ff4466")]:
        prof = results[g_sel]["sample_profile"]
        ax3.plot(theta_sub, prof, color=col, lw=2.1, label=f"Genus $g={g_sel}$ ($\\gamma={results[g_sel]['gamma']:.3f}$)")
    ax3.axhline(2 * np.pi, color="white", ls="--", lw=1.4, alpha=0.6)
    ax3.set(title="Assumed Action Profiles $S_g(\\theta)$",
            xlabel="Boundary Circle Angle $\\theta \\in [0, 2\\pi)$", ylabel="Symplectic Action $S_g(\\theta)$")
    ax3.grid(alpha=0.2); ax3.legend(fontsize=8.3, loc="upper right")
    
    # Panel D: Floer Persistence Barcode Spectrum (c_- to c_+ Spectral Span)
    for r_item in results[::2]:
        g_i = r_item["g"]
        c0, c1, c2, c3, c4, c5 = r_item["crit_levels"]
        ax4.plot([c0, c5], [g_i, g_i], color="#00ffcc", lw=2.4, alpha=0.85)
        ax4.scatter([c0, c2, c5], [g_i, g_i, g_i], color=["#00ccff", "#ffaa00", "#ff4466"], s=22, zorder=5)
    ax4.axvline(2 * np.pi, color="#ff4466", ls="--", lw=1.8, label="Round Hemisphere $\\gamma = 2\\pi$")
    ax4.set(title="Range $[c_-, c_+]$ of the Assumed Profiles ($g = 0 \\dots 48$)",
            xlabel="Floer Action Filtration Window", ylabel="Topological Genus $g$")
    ax4.grid(alpha=0.2); ax4.legend(fontsize=8.5, loc="lower right")
    
    plt.suptitle("Intense Compute: Viterbo Lagrangian Spectral Norm $\\gamma(L_g) = c_+(L_g) - c_-(L_g)$ ($g = 0 \\dots 49$)",
                 fontsize=15, fontweight="bold", y=0.98)
    plt.tight_layout(rect=[0, 0, 1, 0.95]); plt.savefig("visuals/intense_viterbo_spectral_g0_49.png", dpi=200)
    print("Saved visuals/intense_viterbo_spectral_g0_49.png and analysis/intense_viterbo_spectral/viterbo_spectral_g0_49.json")
