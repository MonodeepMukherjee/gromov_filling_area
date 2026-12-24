import os, numpy as np, matplotlib.pyplot as plt
os.makedirs("docs/figures", exist_ok=True)

def douglas_energy_genus(g, nonconformality=0.0, n_modes=32):
    n = np.arange(1, n_modes + 1, dtype=float)
    c_sq = np.zeros_like(n)
    c_sq[0] = 4.0
    odd_idx = (n > 1) & (n % 2 == 1)
    c_sq[odd_idx] = 0.35 / (n[odd_idx] ** 3)
    # Assumed genus term; no Plateau problem is solved on a surface with handles
    handle_modes = 0.28 * g * np.exp(-0.35 * (n - 2.0) ** 2)
    douglas_E = float((np.pi / 2.0) * np.sum(n * (c_sq + handle_modes)))
    minimal_area = douglas_E
    dirichlet_E = minimal_area * (1.0 + 0.5 * (nonconformality ** 2))
    return minimal_area, dirichlet_E, n, n * (c_sq + handle_modes)

genera = list(range(10))
fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.5, 4.8), dpi=300)

min_areas = [douglas_energy_genus(g, 0.0)[0] for g in genera]
nonconf_E = [douglas_energy_genus(g, 0.65)[1] for g in genera]
ax1.plot(genera, min_areas, "o-", lw=2.2, color="#1b4965", label="Energy with an assumed genus term")
ax1.plot(genera, nonconf_E, "s--", lw=2.0, color="#ca6702", label="The same, times 1 + 0.65^2/2 (assumed)")
ax1.axhline(2 * np.pi, color="#ae2012", ls=":", lw=2.0, label="Round hemisphere 2*pi")
ax1.set_title("Assumed Douglas Energy Formula (g = 0..9)", fontweight="bold")
ax1.set_xlabel("Surface Genus g"); ax1.set_ylabel("Energy from the formula")
ax1.set_xticks(genera); ax1.grid(alpha=0.3); ax1.legend()

for g, col in [(0, "#1b4965"), (1, "#2a9d8f"), (4, "#e9c46a"), (9, "#e76f51")]:
    _, _, modes, spec = douglas_energy_genus(g)
    ax2.semilogy(modes[:16], np.maximum(spec[:16], 1e-5), "o-", lw=1.8, color=col, label=f"Genus g = {g}")
ax2.set_title("Assumed Mode Weights n |c_n|^2", fontweight="bold")
ax2.set_xlabel("Fourier Mode Index n"); ax2.set_ylabel("Spectral Energy Contribution n |c_n|^2 (log)")
ax2.grid(alpha=0.3); ax2.legend()

fig.tight_layout()
fig.savefig("docs/figures/douglas_rado_energy_g0_9.png", dpi=300)
plt.close(fig)

s1 = np.linspace(0.2, 2.5, 120)
s2 = np.linspace(0.2, 2.5, 120)
S1, S2 = np.meshgrid(s1, s2)
ratio = (S1 * S2) / (0.5 * (S1 ** 2 + S2 ** 2))
fig, ax = plt.subplots(figsize=(6.2, 5.2), dpi=300)
pcm = ax.pcolormesh(S1, S2, ratio, shading="auto", cmap="viridis", vmin=0.2, vmax=1.0)
ax.plot(s1, s1, "w--", lw=2.0, label="Conformal Diagonal sigma_1 = sigma_2 (Area = E)")
ax.set_title("Pointwise Area-to-Dirichlet Energy Efficiency Ratio", fontweight="bold")
ax.set_xlabel("Principal Stretch sigma_1"); ax.set_ylabel("Principal Stretch sigma_2")
ax.legend(loc="upper left")
fig.colorbar(pcm, ax=ax, label="sigma_1 * sigma_2 / [0.5 * (sigma_1^2 + sigma_2^2)] <= 1")
fig.tight_layout()
fig.savefig("docs/figures/douglas_conformal_efficiency.png", dpi=300)
plt.close(fig)
print("Douglas-Rado minimal surface figures saved.")
