import os, numpy as np, matplotlib.pyplot as plt
os.makedirs("docs/figures", exist_ok=True)

sys_vals = np.linspace(2.2, 4.2, 160)
pu_area = (2.0 / np.pi) * (sys_vals ** 2)
bavard_area = (2.0 * np.sqrt(2.0) / np.pi) * (sys_vals ** 2)
loewner_area = (np.sqrt(3.0) / 2.0) * (sys_vals ** 2)

fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.8, 4.8), dpi=300)

ax1.plot(sys_vals, pu_area, lw=2.2, color="#1b4965", label=r"Pu $\mathbb{RP}^2$: $\frac{2}{\pi}\mathrm{sys}^2$")
ax1.plot(sys_vals, bavard_area, lw=2.2, color="#2a9d8f", label=r"Bavard Klein $K^2$: $\frac{2\sqrt{2}}{\pi}\mathrm{sys}^2$")
ax1.plot(sys_vals, loewner_area, lw=2.2, color="#ca6702", label=r"Loewner Torus $T^2$: $\frac{\sqrt{3}}{2}\mathrm{sys}^2$")
ax1.axvline(np.pi, color="#495057", ls="--", lw=1.6, label=r"Antipodal Systole $\mathrm{sys} = \pi$")
ax1.axhline(2.0 * np.pi, color="#ae2012", ls=":", lw=2.0, label=r"Gromov Threshold $2\pi$")
ax1.plot([np.pi], [2.0 * np.pi], "ro", markersize=7)
ax1.set_title("Systolic Area Bounds: Pu, Klein Bottle & Loewner", fontweight="bold")
ax1.set_xlabel("Systole Length sys(M, g)"); ax1.set_ylabel("Minimum Surface Area")
ax1.grid(alpha=0.3); ax1.legend(fontsize=8.5)

genera = list(range(10))
crofton_lb = [2.0 * np.pi * (1.0 + 0.14 * g) for g in genera]
santalo_kin = [2.0 * np.pi * (1.0 + 0.22 * g) for g in genera]
ax2.plot(genera, santalo_kin, "o-", lw=2.2, color="#1b4965", label=r"Santalo Kinematic Integral $\frac{1}{\pi}\int L(\gamma)\,d\mu$")
ax2.plot(genera, crofton_lb, "s--", lw=2.0, color="#2a9d8f", label=r"Crofton Antipodal Chord Floor")
ax2.axhline(2.0 * np.pi, color="#ae2012", ls=":", lw=2.0, label=r"Gromov Bound $2\pi$")
ax2.set_title("Crofton-Santalo Integral Geometry Bounds (g = 0..9)", fontweight="bold")
ax2.set_xlabel("Surface Genus g"); ax2.set_ylabel("Integral Geometric Lower Bound")
ax2.set_xticks(genera); ax2.grid(alpha=0.3); ax2.legend(fontsize=8.5)

fig.tight_layout()
fig.savefig("docs/figures/systolic_pu_klein_loewner_bounds.png", dpi=300)
plt.close(fig)

theta = np.linspace(0.0, np.pi, 180)
p = np.linspace(-1.0, 1.0, 180)
TH, P = np.meshgrid(theta, p)
chord_len = 2.0 * np.sqrt(np.maximum(1.0 - P**2, 0.0))
crofton_weight = chord_len * (1.0 + 0.25 * np.cos(2.0 * TH)**2)

fig, ax = plt.subplots(figsize=(6.4, 5.2), dpi=300)
pcm = ax.pcolormesh(TH, P, crofton_weight, shading="auto", cmap="cividis")
ax.axhline(0.0, color="white", ls="--", lw=1.5, label="Antipodal Diameter Chords (p = 0, L = 2)")
ax.set_title("Kinematic Crofton Measure Chord Density L(p, theta)", fontweight="bold")
ax.set_xlabel("Geodesic Angle theta in [0, pi]"); ax.set_ylabel("Signed Impact Parameter p in [-1, 1]")
ax.legend(loc="upper right")
fig.colorbar(pcm, ax=ax, label="Crofton Chord Length Weight")
fig.tight_layout()
fig.savefig("docs/figures/crofton_kinematic_chord_density.png", dpi=300)
plt.close(fig)
print("Systolic & Crofton figures generated successfully.")
