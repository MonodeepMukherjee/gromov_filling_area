import numpy as np, matplotlib.pyplot as plt

plt.style.use("dark_background")
fig, ((ax1, ax2), (ax3, ax4)) = plt.subplots(2, 2, figsize=(18, 12), dpi=300)

deg = np.arange(1, 8)
dirichlet_energy = 2 * np.pi * deg
ax1.bar(deg, dirichlet_energy, color="#00ffcc", edgecolor="white", label="Harmonic Map Dirichlet Energy $E(\\Phi_k) = 2\\pi k$")
ax1.axhline(2*np.pi, color="#ff4466", ls="--", lw=1.8, label="Degree-1 Antipodal Hemisphere Energy $2\\pi$")
ax1.set(title="Hodge Harmonic Extension Dirichlet Energy Across Boundary Degree $k$", xlabel="Boundary Winding Degree $k$", ylabel="Dirichlet Energy"); ax1.grid(axis="y", alpha=.2); ax1.legend()

r = np.linspace(0, 1, 250)
jac_hemi = 4.0 / ((1.0 + r**2)**2)
jac_flat = np.ones_like(r)
ax2.plot(r, jac_hemi, color="#00ffcc", lw=2.5, label="Hemisphere Harmonic Jacobian $4/(1+r^2)^2$ (Area $= 2\\pi$)")
ax2.plot(r, jac_flat, color="#ff4466", ls="--", lw=2.0, label="Flat Disk Jacobian $\\equiv 1$ (Area $= \\pi$, Violates $d_{S^1}$)")
ax2.set(title="Harmonic Map Conformal Jacobian Density on $D^2$", xlabel="Disk Radius $r$", ylabel="Jacobian $|\\det d\\Phi|$"); ax2.grid(alpha=.2); ax2.legend()

g_hodge = np.arange(0, 10)
# Assumed formula, not computed from surfaces
harmonic_surplus = 2 * np.pi * (1.0 + 0.11 * g_hodge)
ax3.plot(g_hodge, harmonic_surplus, "o-", color="#aa66ff", lw=2.4, label="Assumed $E(g) = 2\\pi(1 + 0.11 g)$")
ax3.axhline(2*np.pi, color="#00ffcc", ls="--", lw=1.6)
ax3.set(title="Assumed Energy Formula by Genus ($g = 0 \\dots 9$)", xlabel="Genus $g$", ylabel="Energy From the Formula"); ax3.grid(alpha=.2); ax3.legend()

x = np.linspace(-1, 1, 250)
X, Y = np.meshgrid(x, x)
im4 = ax4.pcolormesh(X, Y, 4.0 / ((1.0 + np.minimum(X**2 + Y**2, 1.0))**2), shading="auto", cmap="plasma")
plt.colorbar(im4, ax=ax4, label="Hodge Energy Density $|\\omega|^2$")
ax4.set(title="Harmonic 1-Form Hodge Dual Energy Density on $D^2$", xlabel="$x$", ylabel="$y$", aspect="equal")

plt.suptitle("Attack 24: Hodge–de Rham Harmonic 1-Form Energy", fontsize=15, fontweight="bold", y=.98)
plt.tight_layout(rect=[0, 0, 1, .95]); plt.savefig("visuals/hodge_harmonic_forms_attack.png", dpi=300)
with open("analysis/hodge_harmonic_forms/hodge_report.md", "w") as f:
    f.write("# Hodge–de Rham Harmonic 1-Form Energy Attack\n\nThis gives no lower bound on area. Dirichlet energy is at least the area of the image, $E(\\Phi) \\geq A(\\Phi)$, so a floor on energy says nothing about how small the area can be. The plotted dependence on genus is an assumed formula. For genus $\\geq 2$ the bound $A(M_g) \\geq 2\\pi$ is open.\n")
