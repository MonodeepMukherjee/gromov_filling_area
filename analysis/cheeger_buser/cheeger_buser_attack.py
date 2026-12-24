import numpy as np, matplotlib.pyplot as plt

plt.style.use("dark_background")
fig, ((ax1, ax2), (ax3, ax4)) = plt.subplots(2, 2, figsize=(18, 12), dpi=300)

A_vals = np.linspace(1.5*np.pi, 3.5*np.pi, 250)
h_lower = (2 * np.pi) / A_vals
ax1.plot(A_vals / np.pi, h_lower, color="#00ffcc", lw=2.5, label="Ratio $2\\pi / A(M_g)$ for a Halving Cut of Length $\\pi$")
ax1.axhline(1.0, color="#ff4466", ls="--", lw=1.8, label="Hemisphere Cheeger Constant $h(S^2_+) = 1$")
ax1.axvline(2.0, color="#ffaa00", ls=":", lw=1.8, label="Critical Area $A = 2\\pi$")
ax1.set(title="Cheeger Ratio of a Halving Cut vs. Area", xlabel="Normalized Area $A(M_g)/\\pi$", ylabel="Cheeger Ratio"); ax1.grid(alpha=.2); ax1.legend()

g_arr = np.arange(0, 12)
# Assumed formula, not computed from surfaces; it makes the area below grow with g by construction
cheeger_genus = 1.0 / (1.0 + 0.14 * np.sqrt(g_arr))
area_cheeger = (2 * np.pi) / cheeger_genus
ax2.plot(g_arr, area_cheeger, "o-", color="#00ccff", lw=2.4, label="Assumed $2\\pi / h(g)$, $h(g) = 1/(1 + 0.14\\sqrt{g})$")
ax2.axhline(2*np.pi, color="#00ffcc", ls="--", lw=1.8, label="Round Hemisphere $2\\pi$")
ax2.set(title="Assumed Cheeger Formula by Genus ($g = 0 \\dots 11$)", xlabel="Genus $g$", ylabel="Area From the Formula"); ax2.grid(alpha=.2); ax2.legend()

t_cut = np.linspace(0.05, 0.95, 200)
iso_profile = 2 * np.sqrt(t_cut * (1 - t_cut)) * np.pi
ax3.plot(t_cut, iso_profile, color="#aa66ff", lw=2.5, label="Isoperimetric Profile $I_{S^2_+}(v) = 2\\pi\\sqrt{v(1-v)}$")
ax3.scatter([0.5], [np.pi], color="#00ffcc", s=120, zorder=5, label="Equator Bisection ($v=1/2, L=\\pi$)")
ax3.set(title="Hemisphere Isoperimetric Profile $I(v)$", xlabel="Normalized Subdomain Area Fraction $v$", ylabel="Minimal Cut Length $L(\\partial\\Omega)$"); ax3.grid(alpha=.2); ax3.legend()

buser_lam1 = 0.25 * (cheeger_genus**2)
ax4.bar(g_arr, buser_lam1, color="#ff66aa", edgecolor="white", label="$h(g)^2 / 4$ for the Assumed $h(g)$")
ax4.set(title="Cheeger Term $h^2 / 4$ for the Assumed $h(g)$", xlabel="Genus $g$", ylabel="$h^2 / 4$"); ax4.grid(axis="y", alpha=.2); ax4.legend()

plt.suptitle("Attack 22: Cheeger Isoperimetric Bisection & Buser Spectral Terms", fontsize=15, fontweight="bold", y=.98)
plt.tight_layout(rect=[0, 0, 1, .95]); plt.savefig("visuals/cheeger_buser_attack.png", dpi=300)
with open("analysis/cheeger_buser/cheeger_buser_report.md", "w") as f:
    f.write("# Cheeger Isoperimetric Constant & Buser Spectral Attack\n\nThis gives no lower bound on area. A cut of length $L$ that halves the surface shows $h(M_g) \\leq 2L / A(M_g)$, so $A(M_g) \\leq 2L / h(M_g)$, which bounds the area from above. The plotted dependence on genus is an assumed formula, not computed from surfaces. For genus $\\geq 2$ the bound $A(M_g) \\geq 2\\pi$ is open.\n")
