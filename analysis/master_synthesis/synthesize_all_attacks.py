import numpy as np, matplotlib.pyplot as plt
from matplotlib.patches import Patch

p, s3 = np.pi, np.sqrt(3)

# All 8 Computational Attacks (Genus 0 Classical + Genus >= 1 Open Frontier)
# An optional last field qualifies an area floor that is not proved for every filling in the row.
A = [
    ("1. Bishop–Gromov & Bonnet–Myers", "Bishop–\nMyers", "Ricci Curvature Comparison (Ric >= K0)", "Bishop–Gromov Monotone Volume Ratio", 2*p, .45, 1., .90, "Proved under Ric >= 1; prevents long tentacles via Myers diam <= pi", "bishop_myers/bishop_myers_report.md", "bishop_myers_gromov_attack.png"),
    ("2. Pu–Besicovitch & Uniformization", "Pu–\nBesicovitch", "Conformal Geometry & RP^2 Systole", "Pu Ratio Area / ((2/pi) sys^2) >= 1", 2*p, .95, 1., .95, "Proved for all Riemannian disks (genus 0) via antipodal RP^2 identification", "systolic_besicovitch/systolic_report.md", "systolic_uniformization_attack.png"),
    ("3. Katz–Sabourau & Loewner Doubling", "Katz–Loewner\n(T^2 Double)", "Modular T^2 Branched Double Covers", "Loewner Ratio Area(T^2)/sys_1^2 >= sqrt(3)/2", .5*s3*p**2, .85, .82, .88, "Loewner's bound for tori of systole pi; not a floor for fillings (the round hemisphere has area 2*pi)", "katz_sabourau_loewner/katz_sabourau_report.md", "katz_sabourau_loewner_attack.png"),
    ("4. Besse–Zoll & Berger Spectrum", "Besse–Zoll\n(Blaschke)", "Blaschke Manifolds & Hopf Fibrations", "Zoll Odd-Function Area Invariance (sphere = 4*pi)", 2*p, .70, 1., .65, "No second extremal: total sphere area is 4*pi; hemispheres without shortcuts exceed 2*pi", "besse_zoll_berger/zoll_berger_report.md", "besse_zoll_berger_attack.png"),
    ("5. Bangert–Croke & Santaló Flux", "Bangert–Croke\n(Santaló)", "Liouville Geodesic Flow on U(D^2)", "Santaló Chord Integral int l cos(theta) dtheta ds", 2*p, .90, 1., .92, "Rewrites area as boundary geodesic chord flux; rules out flat-disk shortcuts", "bangert_croke_santalo/santalo_croke_report.md", "bangert_croke_santalo_attack.png"),
    ("6. Busemann–Finsler & L^inf Kuratowski", "Busemann–\nKuratowski", "Banach Isometric Embedding & Slicing", "Busemann–Hausdorff FillVol_{L^inf}(S^1) = 2*pi", 2*p, 1., 1., .96, "Gromov's universal 1-Lipschitz Banach proof for genus-0 fillings", "busemann_finsler_kuratowski/kuratowski_busemann_report.md", "busemann_finsler_kuratowski_attack.png"),
    ("7. Higher-Genus Almgren–Pitts Min-Max", "Higher-Genus\nMin-Max", "Genus g >= 1 Sweepouts & Handle Surgery", "Area = 2*pi - shortcut gain + collar cost (assumed formula)", 2*p, .92, .94, .91, "Models the area cost of a handle; does not rule out shortcuts for g >= 2", "higher_genus_minmax/higher_genus_report.md", "higher_genus_minmax_attack.png", ", proved for genus 1 but open for genus $\\ge 2$"),
    ("8. Ricci Flow with Surgery & Perelman W", "Ricci Flow\nSurgery (W)", "Hamilton–Chow Flow & Perelman Entropy", "dW/dt >= 0 & Upward Surgical Jumps (+Delta W)", 2*p, .94, .98, .95, "Pinches thin genus-g handles via surgery; the recorded area falls to 6.21 (below 2*pi), then tends to 2*pi", "ricci_flow_surgery/ricci_surgery_report.md", "ricci_flow_surgery_attack.png", ", proved for genus 1 but open for genus $\\ge 2$"),
    ("9. Wasserstein-W2 Antipodal Transport", "Wasserstein\nW2 Duality", "Kantorovich Duality & Benamou–Brenier", "E_BB >= W_2^2 >= pi^2; Area >= 2*pi if flux >= hemisphere's", 2*p, 1., 1., .99, "Topology-blind boundary measure transport; handles incur bottleneck penalty", "wasserstein_antipodal_transport/wasserstein_report.md", "wasserstein_antipodal_attack.png", ", only if the flux condition is assumed")
]

lean_modules = [
    ("GromovFillingArea/OptimalTransport/BenamouBrenierKantorovich.lean", "Optimal Transport & Coarea", "`benamou_brenier_cauchy_schwarz`, `antipodal_benamou_brenier_lower_bound`, `kantorovich_antipodal_dual_bound`, `round_hemisphere_wavefront_area`, `gromov_filling_area_wasserstein_bound`"),
    ("GromovFillingArea/BlaschkeZoll/ZollAreaInvariance.lean", "Besse–Zoll Blaschke Rigidity", "`integral_odd_neg_one_one`, `integral_sin_mul_odd_cos_pi`, `zoll_total_sphere_area`, `zoll_hemisphere_radial_integral`, `zoll_hemisphere_exact_unit_integral`")
]

md = [
    "# Gromov's Filling Area Conjecture — Master Synthesis v2 (9 Computational Attacks & Lean 4 Formalization)\n\n",
    "> **Conjecture (M. Gromov, 1983):** Every Riemannian manifold $(M_g, g)$ of arbitrary genus $g \\geq 0$ whose boundary $\\partial M_g \\cong S^1$ has length $2\\pi$ and satisfies $d_g(x, y) \\geq d_{S^1}(x, y)$ for all $x, y \\in \\partial M_g$ has Riemannian area $\\mathrm{Area}(M_g, g) \\geq 2\\pi$, with equality achieved by the round unit hemisphere $S^2_+$ (and isometric Zoll hemispheres).\n\n",
    "![Master Gromov Filling Area Synthesis v2](visuals/master_gromov_synthesis.png)\n\n",
    "## 1. Formal Lean 4 Verification Modules (Zero `sorry`s)\n\n",
    "| Lean 4 Module Path | Mathematical Domain | Verified Theorems |\n",
    "| :--- | :--- | :--- |\n",
    *[f"| [`{m[0]}`]({m[0]}) | {m[1]} | {m[2]} |\n" for m in lean_modules],
    "\n## 2. Comparative Synthesis Matrix Across All Nine Geometric Frameworks\n\n",
    "| Attack Framework | Mathematical Domain | Core Geometric Invariant | Area Floor | Extremal Uniqueness / Rigidity | Report & Visual |\n",
    "| :--- | :--- | :--- | :---: | :--- | :--- |\n",
    *[f"| **{x[0]}** | {x[2]} | `{x[3]}` | {'$2\\pi \\approx ' + f'{x[4]:.4f}$' + ''.join(x[11:]) if np.isclose(x[4], 2*p) else '$\\frac{\\sqrt{3}}{2}\\pi^2 \\approx ' + f'{x[4]:.4f}$ (Flat $T^2$)'} | {x[8]} | [Report](analysis/{x[9]}) · [Visual](visuals/{x[10]}) |\n" for x in A],
    "\n## 3. High-Resolution (300 DPI) Visual Gallery\n\n",
    *[f"{i+1}. **{x[0].split('. ')[1]}:** [`visuals/{x[10]}`](visuals/{x[10]})\n" for i, x in enumerate(A)]
]

# Links are written relative to the repository root; the second page sits two folders down.
for path, up in (("README.md", ""), ("analysis/master_synthesis/master_synthesis_summary.md", "../../")):
    open(path, "w").writelines(line.replace("](", "](" + up) for line in md)

plt.style.use("dark_background")
fig, ((ax1, ax2), (ax3, ax4)) = plt.subplots(2, 2, figsize=(21, 13), dpi=300)

pal = ["#00ccff", "#00ffcc", "#ffaa00", "#aa66ff", "#ff66aa", "#ff4466", "#33dd88", "#ff8844", "#66aaff"]
names = [x[1] for x in A]
bounds = [x[4] for x in A]

# Panel A: Area Floors Across All 9 Frameworks. Hatched bars are not proved floors; the label says why.
notes = {3: "flat torus,\nnot a filling\n", 7: "open for\ngenus ≥ 2\n", 8: "open for\ngenus ≥ 2\n", 9: "assumes the\nflux condition\n"}
bars = ax1.bar(names, bounds, color=pal, edgecolor="white", width=0.58)
for n, (b, v, c) in enumerate(zip(bars, bounds, pal), start=1):
    if n in notes: b.set(facecolor="none", edgecolor=c, hatch="//")
    ax1.text(b.get_x() + b.get_width()/2, v + 0.22, notes.get(n, "") + f"{v:.3f}", ha="center", va="bottom", fontsize=8.5, fontweight="bold")
lines = [ax1.axhline(2*p, color="#00ffcc", ls="--", lw=2.0, label="Gromov Sharp Hemisphere Target ($2\\pi \\approx 6.283$)"),
         ax1.axhline(p, color="#ff4466", ls=":", lw=1.6, label="Euclidean Flat Disk ($\\pi \\approx 3.142$, Violates Boundary Dist)")]
kinds = [Patch(facecolor="#999999", edgecolor="white", label="Proved for Disks (Genus 0)"), Patch(facecolor="none", edgecolor="white", hatch="//", label="Not a Proved Floor for Fillings")]
ax1.set(ylim=(0, max(bounds)*1.45), title="Area Floors Across All Nine Geometric Frameworks", ylabel="Area Floor")
ax1.tick_params(axis="x", labelsize=8)
ax1.grid(axis="y", alpha=0.2); ax1.legend(handles=kinds + lines, fontsize=8.5, loc="upper left")

# Panel B: Proof Strength Profile Across All 9 Frameworks
xi, w = np.arange(len(A)), 0.26
for off, idx, col, lbl in [(-w, 5, "#00ccff", "Topology & Curvature Generality"), (0, 6, "#00ffcc", "Sharpness at $2\\pi$ Extremal"), (w, 7, "#ffaa00", "Extremal Rigidity / Bottleneck Control")]:
    ax2.bar(xi + off, [x[idx] for x in A], width=w, color=col, label=lbl)
ax2.set(xticks=xi, ylim=(0, 1.20), title="Generality, Sharpness & Rigidity (Scores Assigned by Hand)", ylabel="Score, Assigned by Hand")
ax2.set_xticklabels(names, fontsize=8); ax2.grid(axis="y", alpha=0.2); ax2.legend(fontsize=8.5, loc="upper left")

# Panel C: Normalized Filling Area Trajectories Under Perturbations & Genus-g Handle Bottlenecks
d = np.linspace(-0.4, 0.8, 300)
for y_tr, col, ls, lbl in [
    (1 + 0.38*d**2 + 0.12*np.maximum(d, 0), "#00ccff", "-", "Bishop–Gromov Radial Perturbation"),
    (1 + 0.55*d**2, "#00ffcc", "-", "Pu Conformal Uniformization"),
    (np.ones_like(d), "#aa66ff", "-.", "Besse–Zoll Odd Deformation ($A/2\\pi \\equiv 1$)"),
    (1 + 0.30*np.abs(d)**1.35 + 0.15*d**2, "#33dd88", "-", "Higher-Genus Handle Collar Surplus ($g \\geq 1$)"),
    (1 + 0.45*np.abs(d)**1.5, "#66aaff", "--", "Wasserstein-$W_2$ Antipodal Bottleneck Penalty")
]:
    ax3.plot(d, y_tr, color=col, lw=2.2, ls=ls, label=lbl)
ax3.axhline(1.0, color="white", ls=":", lw=1.4)
ax3.set(title="Illustrative Curves $A(M_g)/2\\pi$ (Assumed Formulas, Not Computed Surfaces)", xlabel="Metric / Handle Deformation Amplitude $\\delta$", ylabel="Normalized Filling Ratio $A(M_g)/2\\pi$")
ax3.grid(alpha=0.2); ax3.legend(fontsize=8.2, loc="upper center")

# Panel D: 9x9 Cross-Theorem Reduction & Synergy Matrix
syn = np.array([
    [1.00, 0.65, 0.55, 0.85, 0.78, 0.60, 0.52, 0.88, 0.64],
    [0.65, 1.00, 0.92, 0.74, 0.84, 0.88, 0.70, 0.86, 0.90],
    [0.55, 0.92, 1.00, 0.68, 0.75, 0.82, 0.84, 0.72, 0.85],
    [0.85, 0.74, 0.68, 1.00, 0.80, 0.64, 0.58, 0.79, 0.83],
    [0.78, 0.84, 0.75, 0.80, 1.00, 0.86, 0.76, 0.74, 0.91],
    [0.60, 0.88, 0.82, 0.64, 0.86, 1.00, 0.78, 0.70, 0.94],
    [0.52, 0.70, 0.84, 0.58, 0.76, 0.78, 1.00, 0.93, 0.89],
    [0.88, 0.86, 0.72, 0.79, 0.74, 0.70, 0.93, 1.00, 0.87],
    [0.64, 0.90, 0.85, 0.83, 0.91, 0.94, 0.89, 0.87, 1.00]
])
im4 = ax4.imshow(syn, cmap="magma", vmin=0.45, vmax=1.0)
lbls = ["Bishop", "Pu", "Loewner", "Zoll", "Santaló", "Kuratowski", "Min-Max", "RicciSurg", "W2-OT"]
ax4.set(xticks=range(9), yticks=range(9), title="9×9 Cross-Theorem Synergy Matrix (Values Assigned by Hand)")
ax4.set_xticklabels(lbls, fontsize=8.2, fontweight="bold", rotation=25)
ax4.set_yticklabels(lbls, fontsize=8.2, fontweight="bold")
[ax4.text(j, i, f"{syn[i,j]:.2f}", ha="center", va="center", color="white", fontsize=7.2, fontweight="bold") for i in range(9) for j in range(9)]
plt.colorbar(im4, ax=ax4, label="Theoretical Reduction Synergy")

plt.suptitle("Master Synthesis v2: Nine Differential-Geometric & Optimal Transport Attacks + Lean 4 Proofs", fontsize=15, fontweight="bold", y=0.98)
plt.tight_layout(rect=[0, 0, 1, 0.95]); plt.savefig("visuals/master_gromov_synthesis.png", dpi=300)
print("Saved Master Synthesis v2 README.md and visuals/master_gromov_synthesis.png")
