import os, numpy as np, matplotlib.pyplot as plt
os.makedirs("docs/figures", exist_ok=True)

signatures = [
    ("Teardrop (0; 2)", 0, [2]),
    ("Spindle (0; 3, 3)", 0, [3, 3]),
    ("Tetrahedral (0; 2, 3, 3)", 0, [2, 3, 3]),
    ("Octahedral (0; 2, 3, 4)", 0, [2, 3, 4]),
    ("Icosahedral (0; 2, 3, 5)", 0, [2, 3, 5]),
    ("Hurwitz (0; 2, 3, 7)", 0, [2, 3, 7]),
    ("Triangle (0; 2, 3, 8)", 0, [2, 3, 8]),
    ("Triangle (0; 2, 4, 5)", 0, [2, 4, 5]),
]

def chi_orb(g0, cones):
    return 2.0 - 2.0 * g0 - sum(1.0 - 1.0 / m for m in cones)

genera = list(range(10))
fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.8, 4.8), dpi=300)

for label, cones, col in [
    ("Hurwitz (2,3,7) Quotient", [2, 3, 7], "#1b4965"),
    ("Triangle (2,3,8) Quotient", [2, 3, 8], "#2a9d8f"),
    ("Spindle (3,3) Collar", [3, 3], "#e9c46a"),
    ("Teardrop (2) Base", [2], "#e76f51"),
]:
    defect = sum(1.0 - 1.0 / m for m in cones)
    # Assumed formula, not computed from surfaces
    areas = [2.0 * np.pi + np.pi * defect * (1.0 + 0.25 * g) for g in genera]
    ax1.plot(genera, areas, "o-", lw=2.1, color=col, label=label)
ax1.axhline(2 * np.pi, color="#ae2012", ls="--", lw=2.0, label="Round hemisphere 2*pi")
ax1.set_title("Assumed Area 2*pi + pi*defect*(1 + g/4)", fontweight="bold")
ax1.set_xlabel("Covering Surface Genus g"); ax1.set_ylabel("Area from the formula")
ax1.set_xticks(genera); ax1.grid(alpha=0.3); ax1.legend(fontsize=8.5)

names = [s[0] for s in signatures]
chis = [chi_orb(s[1], s[2]) for s in signatures]
colors = ["#2a9d8f" if c > 0 else ("#e9c46a" if abs(c) < 1e-9 else "#1b4965") for c in chis]
ax2.barh(names, chis, color=colors)
ax2.axvline(0.0, color="black", lw=1.0)
ax2.axvline(-1.0 / 42.0, color="#ae2012", ls=":", lw=1.8, label="Hurwitz Max -1/42")
ax2.set_title("Orbifold Euler Characteristic chi_orb Spectrum", fontweight="bold")
ax2.set_xlabel("chi_orb(O)"); ax2.grid(alpha=0.3, axis="x"); ax2.legend()

fig.tight_layout()
fig.savefig("docs/figures/orbifold_hurwitz_area_bounds_g0_9.png", dpi=300)
plt.close(fig)

x = np.linspace(-1.0, 1.0, 180)
X, Y = np.meshgrid(x, x)
R_disk = np.sqrt(X**2 + Y**2)
mask = R_disk <= 1.0
poles = [(-0.45, 0.0, 2), (0.25, 0.38, 3), (0.25, -0.38, 7)]
density = np.where(mask, 4.0 / ((1.0 + R_disk**2)**2), np.nan)
for px, py, m in poles:
    dist = np.maximum(np.sqrt((X - px)**2 + (Y - py)**2), 0.04)
    density = density * (dist ** (-2.0 * (1.0 - 1.0 / m) * 0.25))

fig, ax = plt.subplots(figsize=(6.4, 5.4), dpi=300)
pcm = ax.pcolormesh(X, Y, np.log1p(density), shading="auto", cmap="magma")
for px, py, m in poles:
    ax.plot(px, py, "wo", markersize=7, markeredgecolor="black")
    ax.text(px + 0.04, py + 0.04, f"m={m}", color="white", fontweight="bold", fontsize=9.5)
ax.set_aspect("equal")
ax.set_title("Orbifold Conformal Metric Density Around (2,3,7) Cone Points", fontweight="bold")
ax.set_xlabel("Re(z)"); ax.set_ylabel("Im(z)")
fig.colorbar(pcm, ax=ax, label="log(1 + Conformal Area Density)")
fig.tight_layout()
fig.savefig("docs/figures/orbifold_cone_conformal_metric.png", dpi=300)
plt.close(fig)
print("Orbifold figures generated successfully.")
