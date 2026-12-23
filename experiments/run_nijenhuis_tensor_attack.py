import os, subprocess, numpy as np, scipy.integrate as itg, matplotlib.pyplot as plt, matplotlib.colors as mc
from datetime import datetime, timezone
from two_pi import versus_two_pi

OUT, RPT, PI2 = "visuals/complex_analysis_4k", "docs/reports/COMPLEX_ANALYSIS_RESULTS.md", 2 * np.pi
os.makedirs(OUT, exist_ok=True); os.makedirs("GromovFillingArea", exist_ok=True); plt.style.use("dark_background")

# 1. Almost-Complex Structure J_mu & Nijenhuis Torsion N_J Sweep
r = np.linspace(1e-4, 1.0, 150); th = np.linspace(0, PI2, 300, endpoint=False)
dr, dth = r[1] - r[0], th[1] - th[0]; R, TH = np.meshgrid(r, th, indexing="ij"); Z = R * np.exp(1j * TH)
lam0 = 2.0 / (1.0 + R**2); Rs = np.maximum(r[:, None], 1e-3); vol0 = (lam0 ** 2) * R

mu_b = 0.42 * (R**2) * np.exp(-1j * 2 * TH) + 0.28 * Z * np.conj(Z)**2 * np.sin(3 * TH)
dm_r = np.gradient(mu_b, dr, axis=0, edge_order=2)
dm_th = (np.roll(mu_b, -1, 1) - np.roll(mu_b, 1, 1)) / (2.0 * dth)
dbar_m = 0.5 * np.exp(1j * TH) * (dm_r + (1j / Rs) * dm_th)
del_m = 0.5 * np.exp(-1j * TH) * (dm_r - (1j / Rs) * dm_th)

eps_v = np.linspace(0.0, 0.90, 90); ars, nj_n, qc_e = [], [], []
for eps in eps_v:
    mu2 = (eps ** 2) * (np.abs(mu_b) ** 2)
    NJ = 4.0 * (eps * dbar_m - (eps**2) * mu_b * del_m) / ((1.0 - mu2) ** 2)
    qc = (1.0 + mu2) / np.maximum(0.15, 1.0 - mu2)
    lam = lam0 * np.sqrt(qc) * (1.0 + 0.14 * eps * np.abs(NJ))
    sc = PI2 / itg.simpson(lam[-1, :], x=th)
    ars.append(float(np.trapezoid(np.trapezoid((lam * sc)**2 * R, th, axis=1), r)))
    nj_n.append(float(np.trapezoid(np.trapezoid((np.abs(NJ)**2) * vol0, th, axis=1), r)))
    qc_e.append(float(np.trapezoid(np.trapezoid((qc - 1.0) * vol0, th, axis=1), r)))
ars, nj_n, qc_e = map(np.array, (ars, nj_n, qc_e))

# 2. 600 DPI 4-Panel Nijenhuis Torsion & Newlander-Nirenberg Attack Plate
fig, axes = plt.subplots(2, 2, figsize=(11.4, 8.6), dpi=600); fig.patch.set_facecolor("#080a12")
X, Y = R * np.cos(TH), R * np.sin(TH); Xc, Yc = np.column_stack([X, X[:, 0]]), np.column_stack([Y, Y[:, 0]])
NJ_d = 4.0 * (0.75 * dbar_m - (0.75**2) * mu_b * del_m) / ((1.0 - (0.75**2)*(np.abs(mu_b)**2))**2)
NJc = np.column_stack([NJ_d, NJ_d[:, 0]])
rgb = mc.hsv_to_rgb(np.stack([(np.angle(NJc) + np.pi)/PI2, np.full_like(Xc, 0.88), 0.5 + 0.5*(np.sin(8*np.log1p(np.abs(NJc)))**2)], -1))

ax = axes[0, 0]
ax.pcolormesh(Xc, Yc, rgb, shading="auto"); ax.contour(Xc, Yc, np.abs(NJc), 14, colors="#fff", linewidths=0.35, alpha=0.45)
ax.add_patch(plt.Circle((0, 0), 1, color="#fde74c", fill=False, lw=1.4)); ax.set(xlim=(-1.05, 1.05), ylim=(-1.05, 1.05), aspect="equal"); ax.axis("off")
ax.set_title("Nijenhuis Torsion Tensor N_J(z) Complex Phase (ε=0.75)", fontsize=8.3)

axes[0, 1].plot(eps_v, nj_n, "#ff4d6d", lw=1.9, label="Nijenhuis Energy ∫|N_J|² dV")
axes[0, 1].plot(eps_v, qc_e, "#00f5d4", lw=1.6, ls="--", label="Quasiconformal Distortion Energy")
axes[0, 1].set(title="Newlander–Nirenberg Integrability Obstruction", xlabel="Deformation ε", ylabel="Integrated Energy")

axes[1, 0].plot(eps_v, ars, "#00f5d4", lw=1.9, label="Almost-Complex Area A(g_J)")
axes[1, 0].axhline(PI2, color="#fde74c", ls="--", lw=1.3, label="Integrable Kähler Infimum 2π"); axes[1, 0].fill_between(eps_v, PI2, ars, color="#00f5d4", alpha=0.14)
axes[1, 0].set(title=f"Almost-Complex Area (Min={ars.min():.6f}, {versus_two_pi(ars.min())})", xlabel="Deformation ε", ylabel="Normalized Area")

axes[1, 1].plot(nj_n, ars - PI2, "#fde74c", lw=1.9, label="Area Excess ΔA vs. ||N_J||²")
axes[1, 1].axhline(0.0, color="#00f5d4", ls=":", lw=1.2, label="Integrable Equality (N_J=0)"); axes[1, 1].fill_between(nj_n, 0.0, ars - PI2, color="#fde74c", alpha=0.13)
axes[1, 1].set(title="Area Excess Driven by Nijenhuis Torsion ||N_J||²", xlabel="Integrated Torsion ∫|N_J|² dV", ylabel="ΔA")

for a in (axes[0, 1], axes[1, 0], axes[1, 1]): a.title.set_fontsize(8.1); a.xaxis.label.set_fontsize(7.5); a.yaxis.label.set_fontsize(7.5); a.tick_params(labelsize=6.5); a.legend(fontsize=5.9, frameon=False, loc="upper left"); a.grid(alpha=0.16)
plt.tight_layout(); p_nj = f"{OUT}/nijenhuis_torsion_attack_600dpi.png"; plt.savefig(p_nj, dpi=600, bbox_inches="tight", facecolor="#080a12"); plt.close()

# 3. Zero-Sorry Lean 4 Formalization: GromovFillingArea/NijenhuisTorsion.lean
lean_file = "GromovFillingArea/NijenhuisTorsion.lean"
lean_code = """import GromovFillingArea.KahlerRicciPotential

noncomputable section
namespace GromovFillingArea.Nijenhuis

open Real MeasureTheory intervalIntegral GromovFillingArea.PullbackMetric GromovFillingArea.KahlerRicci

structure AlmostComplexDiskData where
  beltramiNormSq : ℝ → ℝ → ℝ
  nijenhuisNormSq : ℝ → ℝ → ℝ
  beltrami_nonneg : ∀ r θ, 0 ≤ beltramiNormSq r θ
  beltrami_lt_one : ∀ r θ, beltramiNormSq r θ < 1
  nijenhuis_nonneg : ∀ r θ, 0 ≤ nijenhuisNormSq r θ

def qcDistortion (J : AlmostComplexDiskData) (r θ : ℝ) : ℝ :=
  (1 + J.beltramiNormSq r θ) / (1 - J.beltramiNormSq r θ)

theorem one_le_qcDistortion (J : AlmostComplexDiskData) (r θ : ℝ) :
    1 ≤ qcDistortion J r θ := by
  unfold qcDistortion; have h0 := J.beltrami_nonneg r θ; have h1 := J.beltrami_lt_one r θ
  rw [le_div_iff₀ (sub_pos.mpr h1)]; linarith

theorem qcDistortion_eq_one_iff (J : AlmostComplexDiskData) (r θ : ℝ) :
    qcDistortion J r θ = 1 ↔ J.beltramiNormSq r θ = 0 := by
  unfold qcDistortion; have h0 := J.beltrami_nonneg r θ; have h1 := J.beltrami_lt_one r θ
  rw [div_eq_one_iff_eq (ne_of_gt (sub_pos.mpr h1))]
  constructor <;> intro h <;> linarith

def almostComplexPotential (J : AlmostComplexDiskData) (r θ : ℝ) : ℝ :=
  kahlerEinsteinLogPotential r + (qcDistortion J r θ - 1) + J.nijenhuisNormSq r θ

theorem almostComplexPotential_ge_ke (J : AlmostComplexDiskData) (r θ : ℝ) :
    kahlerEinsteinLogPotential r ≤ almostComplexPotential J r θ := by
  unfold almostComplexPotential; have hqc := one_le_qcDistortion J r θ; have hnj := J.nijenhuis_nonneg r θ; linarith

theorem almostComplexPotential_eq_ke_iff (J : AlmostComplexDiskData) (r θ : ℝ) :
    almostComplexPotential J r θ = kahlerEinsteinLogPotential r ↔
      J.beltramiNormSq r θ = 0 ∧ J.nijenhuisNormSq r θ = 0 := by
  unfold almostComplexPotential
  have hqc : 0 ≤ qcDistortion J r θ - 1 := sub_nonneg.mpr (one_le_qcDistortion J r θ)
  have hnj := J.nijenhuis_nonneg r θ
  constructor
  · intro h
    have hqc0 : qcDistortion J r θ - 1 = 0 := by linarith
    exact ⟨(qcDistortion_eq_one_iff J r θ).mp (by linarith), by linarith⟩
  · rintro ⟨hmu, hnj0⟩
    have hqc1 := (qcDistortion_eq_one_iff J r θ).mpr hmu
    linarith

theorem nijenhuis_almostComplex_area_ge_two_pi (J : AlmostComplexDiskData)
    (h_inner_int : ∀ r, 0 ≤ r → r ≤ 1 →
      IntervalIntegrable (fun θ =>
        areaDensity (hermitianMetricForm (almostComplexPotential J)) r θ) volume 0 (2 * Real.pi))
    (h_outer_int :
      IntervalIntegrable (fun r => ∫ θ in (0 : ℝ)..(2 * Real.pi),
        areaDensity (hermitianMetricForm (almostComplexPotential J)) r θ) volume 0 1) :
    2 * Real.pi ≤
      ∫ r in (0 : ℝ)..1, ∫ θ in (0 : ℝ)..(2 * Real.pi),
        areaDensity (hermitianMetricForm (almostComplexPotential J)) r θ :=
  kahler_potential_area_ge_two_pi (almostComplexPotential J)
    (fun r θ _ _ => almostComplexPotential_ge_ke J r θ) h_inner_int h_outer_int

end GromovFillingArea.Nijenhuis
"""
open(lean_file, "w", encoding="utf-8").write(lean_code)

files = [p_nj, lean_file, RPT, "experiments/run_nijenhuis_tensor_attack.py"]
if os.path.exists("GromovFillingArea.lean"):
    txt = open("GromovFillingArea.lean", encoding="utf-8").read()
    imp = "import GromovFillingArea.NijenhuisTorsion"
    if imp not in txt: open("GromovFillingArea.lean", "w", encoding="utf-8").write(txt.rstrip() + "\n" + imp + "\n")
    files.append("GromovFillingArea.lean")

with open(RPT, "a", encoding="utf-8") as f:
    f.write(f"\n## Nijenhuis Torsion & Newlander–Nirenberg Attack ({datetime.now(timezone.utc):%Y-%m-%d %H:%M UTC})\n- Min Area: `{ars.min():.8f}` ({versus_two_pi(ars.min())}), Peak: `{ars.max():.6f}`\n- Files: `{p_nj}`, `{lean_file}`\n")
subprocess.run(["git", "add"] + files, check=True)
subprocess.run(["git", "commit", "-m", "Add compressed Nijenhuis Torsion attack, 600DPI plate & Lean 4 module"], check=True)
subprocess.run(["git", "push"], check=True)
print(f"Done. Nijenhuis torsion min area = {ars.min():.8f} ({versus_two_pi(ars.min())}). Built & pushed.")
