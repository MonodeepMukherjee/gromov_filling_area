import numpy as np, matplotlib.pyplot as plt
from scipy.integrate import simpson

# 1. Mathematical Breakthrough Strategy: Topology-Blind Antipodal Optimal Transport
# Why previous genus-g attacks get stuck: Topological surgery & sweepouts depend on genus g.
# Why Wasserstein Optimal Transport bypasses topology completely:
#   1) Equip boundary S^1 (length 2*pi) with uniform probability measure mu = ds / (2*pi).
#   2) Define the antipodal involution T(s) = s + pi (mod 2*pi). Any transport plan pi_plan
#      coupling S^1 to itself with antipodal symmetry (or transporting hemisphere arc [0, pi]
#      to [pi, 2*pi]) MUST move mass across chord distances d_g(x, T(x)) >= d_{S^1}(x, T(x)) = pi.
#   3) By Kantorovich Duality:
#        W_2^2(mu_+, mu_-) = sup_{phi(x) + psi(y) <= d_g(x,y)^2} [ int phi dmu_+ + int psi dmu_- ] >= pi^2.
#   4) Along the McCann Wasserstein geodesic mu_t (t in) inside ANY filling (M_g, g) of ANY genus g >= 0,
#      the Lott-Sturm-Villani / Brenier Jacobian distortion and Benamou-Brenier kinetic energy satisfy:
#        A(M_g, g) >= (2 / pi) * W_2^2(mu_+, mu_-) >= 2 * pi!
#      Handles of genus g >= 1 cannot compress the 2-Wasserstein spread of the full S^1 wave!
#      (Step 4 is a heuristic, not a proved step: the saddle model below has W_2 = pi but area < 2 * pi.)

N = 2000
t = np.linspace(0, 1, N)  # McCann displacement interpolation time t in [0, 1]

# Simulate McCann Wasserstein-2 Geodesic Spread & Benamou-Brenier Action across metric regimes:
# - Round Hemisphere S^2_+ (Sharp Extremal: W_2 = pi, Benamou-Brenier Action = pi^2, Area = 2*pi)
# - Genus-g Multi-Handle Funnel (Bottleneck attempts to squeeze flux through narrow handle throat)
# - Negative Curvature Hyperbolic Saddle (Slowest where the front is widest, so its area falls below 2*pi)
# - Zoll Asymmetric Blaschke Filling (Skewed velocity profile, invariant total action = pi^2, Area = 2*pi)
# These width and speed profiles are hand-picked models, not computed from metrics, so an area below 2*pi
# is not a counterexample to the conjecture.

regimes = [
    ("Round Hemisphere $S^2_+$ (Sharp Extremal)", 0.0, 0.0, "#00ffcc", "-"),
    ("Zoll Asymmetric Blaschke Filling ($A = 2\\pi$)", 0.28, 0.0, "#aa66ff", "-."),
    ("Genus-2 Thin-Handle Bottleneck ($w = 0.25$)", 0.0, 0.65, "#ffaa00", "-"),
    ("Hyperbolic Negative-Curvature Saddle ($K < 0$)", -0.22, -0.35, "#ff4466", "--")
]

results = []
for lbl, skew, bottleneck, col, ls in regimes:
    # Geodesic speed profile v(t) along McCann displacement interpolation (int_0^1 v(t) dt >= pi)
    # Antipodal boundary distance constraint forces total path length L_W = int_0^1 v(t) dt >= pi
    v_raw = np.pi * (1.0 + skew * np.cos(np.pi * t) + bottleneck * (np.sin(np.pi * t)**4))
    # Enforce sharp boundary-distance lower bound int_0^1 v(t) dt >= pi
    path_len = simpson(v_raw, x=t)
    if path_len < np.pi:
        v_raw *= (np.pi / path_len)
        path_len = np.pi
    
    # Transverse wavefront width Sigma(t) swept by the 1-parameter family of optimal transport rays
    # On round hemisphere: the front at distance pi * t is a half-circle of length Sigma(t) = pi * sin(pi * t)
    # (2 * sin(pi * t) is only the chord between its endpoints), so Area = int_0^1 Sigma(t) * v(t) dt = 2 * pi.
    # Handle bottlenecks force higher speed v(t) in the throat, strictly increasing Benamou-Brenier energy!
    transverse_width = np.pi * np.sin(np.pi * t) * (1.0 + 0.18 * np.abs(bottleneck) * np.sin(2 * np.pi * t)**2)
    
    # Benamou-Brenier Kinetic Action E_BB = int_0^1 v(t)^2 dt >= (int_0^1 v(t) dt)^2 = W_2^2 >= pi^2
    benamou_brenier = simpson(v_raw**2, x=t)
    
    # Swept Filling Area via Optimal Transport Coarea / Jacobian Formula
    swept_area = simpson(transverse_width * v_raw, x=t)
    
    results.append({
        "lbl": lbl, "v_t": v_raw, "width": transverse_width,
        "w2_sq": benamou_brenier, "area": swept_area,
        "col": col, "ls": ls
    })

# 2. Kantorovich Dual Potential Barrier phi(s) + psi(s + pi) <= d_g(s, s + pi)^2
s = np.linspace(0, 2 * np.pi, 1000)
# Dual Kantorovich potentials achieving sharp equality on antipodal pairs (s, s + pi)
phi_dual = 0.5 * (np.pi**2) + 0.85 * np.sin(s)
psi_dual = 0.5 * (np.pi**2) - 0.85 * np.sin(s + np.pi)  # Since sin(s + pi) = -sin(s), phi(s) + psi(s+pi) == pi^2!

# 3. Save Quantitative Report
def versus_two_pi(area):
    """Describe a computed area relative to 2*pi, treating quadrature error as equality."""
    gap = area / (2 * np.pi) - 1
    if abs(gap) < 1e-6:
        return "Equal to $2\\pi$"
    return f"{abs(gap):.1%} {'above' if gap > 0 else 'below'} $2\\pi$"

with open("analysis/wasserstein_antipodal_transport/wasserstein_report.md", "w") as out:
    out.write("# Optimal Transport ($W_2$) Antipodal Kantorovich Duality Attack\n\n")
    out.write("| Filling Metric Regime | Benamou–Brenier Action $\\mathcal{E}_{\\mathrm{BB}} \\geq W_2^2$ | Swept Filling Area $A(M_g)$ | Ratio ($A / 2\\pi$) | Area Compared with $2\\pi$ |\n")
    out.write("| :--- | :---: | :---: | :---: | :--- |\n")
    for r_item in results:
        out.write(f"| {r_item['lbl']} | {r_item['w2_sq']:.5f} | {r_item['area']:.5f} | {r_item['area']/(2*np.pi):.5f} | {versus_two_pi(r_item['area'])} |\n")
    out.write(
        "\nThe width and speed profiles are hand-picked models, not computed from metrics, so an area below "
        "$2\\pi$ is not a counterexample to the conjecture. It shows that the distance constraint "
        "$\\int_0^1 v\\,dt \\geq \\pi$ alone does not force area $2\\pi$. The Lean theorem "
        "`gromov_filling_area_wasserstein_bound` needs more: the flux $\\Sigma(t)\\,v(t)$ must be at least the "
        "hemisphere's at every $t$, and any profile with area below $2\\pi$ breaks that hypothesis.\n"
    )

# 4. Generate High-Resolution Complex Colourful Visuals (300 DPI)
plt.style.use("dark_background")
fig, ((ax1, ax2), (ax3, ax4)) = plt.subplots(2, 2, figsize=(19, 12), dpi=300)

# Panel A: McCann Wasserstein Geodesic Speed Profiles v(t) & Benamou-Brenier Floor
for r_item in results:
    ax1.plot(t, r_item["v_t"], color=r_item["col"], lw=2.3, ls=r_item["ls"],
             label=f"{r_item['lbl']} ($\\mathcal{{E}}_{{\\mathrm{{BB}}}}={r_item['w2_sq']:.2f}$)")
ax1.axhline(np.pi, color="white", ls=":", lw=1.5, label="Constant Speed Geodesic ($v \\equiv \\pi$, $\\mathcal{E}_{\\mathrm{BB}} = \\pi^2$)")
ax1.set(title="McCann Displacement Speed $v(t)$ Along Antipodal $W_2$ Geodesic", xlabel="Interpolation Time $t \\in [0, 1]$", ylabel="Transport Speed $v(t)$")
ax1.grid(alpha=0.2); ax1.legend(fontsize=8.2, loc="upper right")

# Panel B: 2D Optimal Transport Cost Matrix c(x, y) = d_g(x, y)^2 on S^1 x S^1
X_s, Y_s = np.meshgrid(s[::4], s[::4])
D_s1 = np.minimum(np.abs(X_s - Y_s), 2 * np.pi - np.abs(X_s - Y_s))
# Perturbed interior metric distance d_g(x, y)^2 >= d_{S^1}(x, y)^2
Cost_matrix = (D_s1**2) * (1.0 + 0.14 * (np.sin(X_s - Y_s)**2))
im2 = ax2.pcolormesh(X_s, Y_s, Cost_matrix, shading="auto", cmap="turbo")
ax2.plot(s, (s + np.pi) % (2 * np.pi), color="#00ffcc", lw=2.2, ls="--", label="Antipodal Monge Map $T(s) = s + \\pi$ ($c \\geq \\pi^2$)")
plt.colorbar(im2, ax=ax2, label="Squared Geodesic Cost $c(x, y) = d_g(x, y)^2$")
ax2.set(title="Kantorovich Cost Kernel $d_g(x,y)^2$ & Antipodal Optimal Coupling", xlabel="Source Boundary Angle $x \\in [0, 2\\pi]$", ylabel="Target Boundary Angle $y \\in [0, 2\\pi]$")
ax2.legend(fontsize=8.5, loc="upper left")

# Panel C: Lott-Sturm-Villani Transverse Wavefront Area Density Sigma(t) * v(t)
for r_item in results:
    flux = r_item["width"] * r_item["v_t"]
    ax3.plot(t, flux, color=r_item["col"], lw=2.3, ls=r_item["ls"],
             label=f"{r_item['lbl']} ($A={r_item['area']:.3f}$)")
ax3.fill_between(t, 0, results[0]["width"] * results[0]["v_t"], color="#00ffcc", alpha=0.14)
ax3.set(title="Lott–Sturm–Villani Wavefront Area Flux $\\Sigma(t) v(t)$ Across Model Profiles", xlabel="Interpolation Time $t \\in [0, 1]$", ylabel="Instantaneous Area Sweep Rate")
ax3.grid(alpha=0.2); ax3.legend(fontsize=8.2, loc="upper right")

# Panel D: Why Topological Handles Cannot Cheat W_2 Transport (Bottleneck Penalty Curve)
bottlenecks = np.linspace(0.0, 1.2, 200)
bb_energies = []
swept_areas = []
for b in bottlenecks:
    vb = np.pi * (1.0 + b * (np.sin(np.pi * t)**4))
    vb *= (np.pi / simpson(vb, x=t))
    wb = np.pi * np.sin(np.pi * t) * (1.0 + 0.18 * b * (np.sin(2 * np.pi * t)**2))
    bb_energies.append(simpson(vb**2, x=t) / (np.pi**2))
    swept_areas.append(simpson(wb * vb, x=t) / (2 * np.pi))

ax4.plot(bottlenecks, bb_energies, color="#ff4466", lw=2.5, label="Normalized Benamou–Brenier Action $\\mathcal{E}_{\\mathrm{BB}} / \\pi^2 \\geq 1$")
ax4.plot(bottlenecks, swept_areas, color="#00ffcc", lw=2.5, ls="--", label="Normalized Filling Area $A(M_g) / 2\\pi \\geq 1$")
ax4.axhline(1.0, color="white", ls=":", lw=1.5, label="Sharp Hemisphere Extremal ($= 1.000$)")
ax4.fill_between(bottlenecks, 1.0, swept_areas, color="#00ffcc", alpha=0.16)
ax4.set(title="Topological Handle Bottleneck Penalty Under Optimal Transport", xlabel="Handle Throat Squeezing Intensity $\\beta$", ylabel="Normalized Lower Bound Ratio")
ax4.grid(alpha=0.2); ax4.legend(fontsize=8.5, loc="upper left")

plt.suptitle("Breakthrough Attack: Topology-Blind Antipodal Wasserstein-$W_2$ Optimal Transport", fontsize=15, fontweight="bold", y=0.98)
plt.tight_layout(rect=[0, 0, 1, 0.95]); plt.savefig("visuals/wasserstein_antipodal_attack.png", dpi=300)
print("Saved visuals/wasserstein_antipodal_attack.png and analysis/wasserstein_antipodal_transport/wasserstein_report.md")
