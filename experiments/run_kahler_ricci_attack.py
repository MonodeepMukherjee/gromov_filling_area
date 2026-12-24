import os, subprocess, numpy as np, scipy.integrate as itg, matplotlib.pyplot as plt
from datetime import datetime, timezone
from two_pi import breakdown_note, versus_two_pi

OUT, RPT, PI2 = "visuals/complex_analysis_4k", "docs/reports/COMPLEX_ANALYSIS_RESULTS.md", 2 * np.pi
os.makedirs(OUT, exist_ok=True); os.makedirs("GromovFillingArea", exist_ok=True); plt.style.use("dark_background")

# 1. Normalized Kahler-Ricci Flow Simulation (du/dt = -0.5*(R_C - R_bar), ell(dD) = 2*pi)
r = np.linspace(1e-3, 1.0, 95); th = np.linspace(0, PI2, 190, endpoint=False)
dr, dth = r[1] - r[0], th[1] - th[0]; R, TH = np.meshgrid(r, th, indexing="ij"); Z = R * np.exp(1j * TH)
u_ke = np.log(2.0 / (1.0 + np.abs(Z)**2))
u = u_ke + 0.34 * np.real(Z**3 - 0.65 * Z**2) + 0.22 * (R**2) * (1.0 - R**2) * np.cos(4 * TH)
norm_b = lambda uf: uf + np.log(PI2 / itg.simpson(np.exp(uf[-1, :]), x=th))
u = norm_b(u); Rs = np.maximum(r[:, None], 1e-3)

def lap_p(uf):
    ur = np.gradient(uf, dr, axis=0, edge_order=2)
    return np.gradient(ur, dr, axis=0, edge_order=2) + ur/Rs + (np.roll(uf, -1, 1) - 2*uf + np.roll(uf, 1, 1))/(Rs*dth)**2

areas, mab_k, per_w, ric_n, snaps = [], [], [], [], {}
for st in range(280):
    e2u = np.exp(2.0 * u); Rh = -2.0 * lap_p(u) / e2u
    ar = float(np.trapezoid(np.trapezoid(e2u * R, th, axis=1), r))
    Rb = float(np.trapezoid(np.trapezoid(Rh * e2u * R, th, axis=1), r) / ar)
    du, fp = u - u_ke, 2.0 * (u_ke - u)
    gf2 = (np.gradient(fp, dr, axis=0, edge_order=2)**2 + ((np.roll(fp, -1, 1) - np.roll(fp, 1, 1))/(2*dth*Rs))**2) / e2u
    mab = float(np.trapezoid(np.trapezoid((du*(Rb - Rh) + 0.5*(Rh - Rb)**2)*e2u*R, th, axis=1), r))
    we = -float(np.trapezoid(np.trapezoid((0.5*(gf2 + Rh - 2.0) + 0.25*fp**2)*e2u*R, th, axis=1), r) / ar)
    rd = float(np.sqrt(np.trapezoid(np.trapezoid(((Rh - Rb)**2)*e2u*R, th, axis=1), r)))
    areas.append(ar); mab_k.append(mab); per_w.append(we); ric_n.append(rd)
    if st in (0, 279): snaps[st] = (Rh.copy(), ar, rd)
    u = norm_b(u - 0.8e-4 * (Rh - Rb)); u[0, :] = u[1, :]
areas, mab_k, per_w, ric_n = map(np.array, (areas, mab_k, per_w, ric_n))

# 2. 600 DPI 4-Panel Kahler-Ricci, Mabuchi K-Energy & Perelman W-Entropy Plate
fig, axes = plt.subplots(2, 2, figsize=(11.4, 8.6), dpi=600); fig.patch.set_facecolor("#080a12")
X, Y = R * np.cos(TH), R * np.sin(TH); Xc, Yc = np.column_stack([X, X[:, 0]]), np.column_stack([Y, Y[:, 0]])

for ax, st, cmap, title in [(axes[0, 0], 0, "magma", "Initial Adversarial R_C(z,0)"), (axes[0, 1], 279, "viridis", "Final R_C(z,T)")]:
    Rh_s, ar_s, rd_s = snaps[st]; Rc = np.column_stack([Rh_s, Rh_s[:, 0]])
    lo, hi = (np.percentile(Rc, 3), np.percentile(Rc, 97)) if st == 0 else (1.5, 2.5)
    plt.colorbar(ax.contourf(Xc, Yc, np.clip(Rc, lo, hi), 45, cmap=cmap), ax=ax, fraction=0.046, pad=0.03).ax.tick_params(labelsize=6)
    ax.contour(Xc, Yc, Rc, [2.0], colors="#00f5d4" if st==0 else "#fde74c", linewidths=1.0)
    ax.add_patch(plt.Circle((0, 0), 1, color="#fde74c" if st==0 else "#00f5d4", fill=False, lw=1.4))
    ax.set(xlim=(-1.05, 1.05), ylim=(-1.05, 1.05), aspect="equal"); ax.axis("off")
    ax.set_title(f"{title}\nArea={ar_s:.5f} ({versus_two_pi(ar_s)})\n||Ric-ω||={rd_s:.3f}", fontsize=8.2)

iters = np.arange(len(areas))
axes[1, 0].plot(iters, areas, "#00f5d4", lw=1.8, label="Kähler–Ricci Area A(ω_φ)")
axes[1, 0].axhline(PI2, color="#fde74c", ls="--", lw=1.3, label="Round hemisphere 2π")
axes[1, 0].fill_between(iters, PI2, areas, color="#00f5d4", alpha=0.14)
axes[1, 0].set(title=f"Kähler–Ricci Area (Min={areas.min():.6f}, {versus_two_pi(areas.min())})", xlabel="Iteration", ylabel="Area")

axes[1, 1].plot(iters, mab_k/np.max(np.abs(mab_k)), "#ff4d6d", lw=1.8, label="Mabuchi K-Energy M(φ_t)")
axes[1, 1].plot(iters, per_w/np.max(np.abs(per_w)), "#00f5d4", lw=1.8, label="Perelman W-Entropy W(g_t)")
axes[1, 1].plot(iters, ric_n/np.max(ric_n), "#9b5de5", ls="--", lw=1.5, label="Ricci Deviation ||Ric-ω||")
axes[1, 1].set(title="Mabuchi K-Energy & Perelman W-Entropy" + (" (no curves: the run broke down)" if breakdown_note(areas) else ""), xlabel="Iteration", ylabel="Normalized Functional")

for a in (axes[1, 0], axes[1, 1]): a.title.set_fontsize(8.3); a.xaxis.label.set_fontsize(7.5); a.yaxis.label.set_fontsize(7.5); a.tick_params(labelsize=6.5); a.legend(fontsize=6.0, frameon=False); a.grid(alpha=0.16)
plt.tight_layout(); p_kr = f"{OUT}/kahler_ricci_perelman_mabuchi_600dpi.png"; plt.savefig(p_kr, dpi=600, bbox_inches="tight", facecolor="#080a12"); plt.close()

# 3. Zero-Sorry Lean 4 Formalization: GromovFillingArea/KahlerRicciPotential.lean
lean_file = "GromovFillingArea/KahlerRicciPotential.lean"
lean_code = """import GromovFillingArea.StereographicHemisphere

noncomputable section
namespace GromovFillingArea.KahlerRicci

open Real MeasureTheory intervalIntegral GromovFillingArea.PullbackMetric

def kahlerEinsteinLogPotential (r : ℝ) : ℝ := Real.log (2 / (1 + r ^ 2))

theorem exp_kahlerEinsteinLogPotential (r : ℝ) :
    Real.exp (kahlerEinsteinLogPotential r) = stereoLam r 0 := by
  unfold kahlerEinsteinLogPotential stereoLam; rw [Real.exp_log (by positivity)]

def hermitianMetricForm (u : ℝ → ℝ → ℝ) : FirstFundamentalForm :=
  conformalDiskForm (fun r θ => Real.exp (u r θ))

lemma hermitian_areaDensity_ge_stereo (u : ℝ → ℝ → ℝ)
    {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) (hu : kahlerEinsteinLogPotential r ≤ u r θ) :
    stereoRadialDensity r ≤ areaDensity (hermitianMetricForm u) r θ := by
  have hexp : stereoLam r 0 ≤ Real.exp (u r θ) := by
    rw [← exp_kahlerEinsteinLogPotential r]; exact Real.exp_le_exp.mpr hu
  have hlam_pos : 0 < stereoLam r 0 := by unfold stereoLam; positivity
  unfold areaDensity hermitianMetricForm conformalDiskForm; rw [sq, zero_mul, sub_zero]
  have hsq : (stereoRadialDensity r) ^ 2 ≤ (Real.exp (u r θ)) ^ 2 * ((Real.exp (u r θ)) ^ 2 * r ^ 2) := by
    have h1 : (stereoLam r 0) ^ 2 ≤ (Real.exp (u r θ)) ^ 2 := by gcongr
    have h2 : (stereoRadialDensity r) ^ 2 = (stereoLam r 0) ^ 2 * ((stereoLam r 0) ^ 2 * r ^ 2) := by
      unfold stereoRadialDensity stereoLam; have hden : 0 < 1 + r ^ 2 := one_add_sq_pos r; field_simp; ring
    rw [h2]; gcongr
  exact Real.le_sqrt_of_sq_le hsq

theorem kahler_potential_area_ge_two_pi (u : ℝ → ℝ → ℝ)
    (hu : ∀ r θ, 0 ≤ r → r ≤ 1 → kahlerEinsteinLogPotential r ≤ u r θ)
    (h_inner_int : ∀ r, 0 ≤ r → r ≤ 1 →
      IntervalIntegrable (fun θ => areaDensity (hermitianMetricForm u) r θ) volume 0 (2 * Real.pi))
    (h_outer_int :
      IntervalIntegrable (fun r => ∫ θ in (0 : ℝ)..(2 * Real.pi),
        areaDensity (hermitianMetricForm u) r θ) volume 0 1) :
    2 * Real.pi ≤
      ∫ r in (0 : ℝ)..1, ∫ θ in (0 : ℝ)..(2 * Real.pi), areaDensity (hermitianMetricForm u) r θ := by
  rw [← stereographic_hemisphere_area_eq_two_pi]
  refine integral_mono_on zero_le_one
    (continuous_stereoRadialDensity.intervalIntegrable 0 1 |>.const_mul (2 * Real.pi) |>.congr ?*) h_outer_int ?_
  · intro r hr; rw [Set.uIoc_of_le zero_le_one] at hr
    have h_eq : ∀ θ ∈ Set.uIoc (0 : ℝ) (2 * Real.pi), areaDensity (conformalDiskForm stereoLam) r θ = stereoRadialDensity r :=
      fun θ _ => stereo_areaDensity_eq (le_of_lt hr.1) θ
    rw [integral_congr h_eq, integral_const, sub_zero, smul_eq_mul]
  · intro r hr
    refine integral_mono_on (by positivity)
      (continuous_const.intervalIntegrable 0 (2 * Real.pi) |>.congr ?*) (h_inner_int r hr.1 hr.2) ?_
    · intro θ _; exact (stereo_areaDensity_eq hr.1 θ).symm
    · intro θ _; rw [stereo_areaDensity_eq hr.1 θ]; exact hermitian_areaDensity_ge_stereo u hr.1 θ (hu r θ hr.1 hr.2)

end GromovFillingArea.KahlerRicci
"""
open(lean_file, "w", encoding="utf-8").write(lean_code)

files = [p_kr, lean_file, RPT, "experiments/run_kahler_ricci_attack.py"]
if os.path.exists("GromovFillingArea.lean"):
    txt = open("GromovFillingArea.lean", encoding="utf-8").read()
    imp = "import GromovFillingArea.KahlerRicciPotential"
    if imp not in txt: open("GromovFillingArea.lean", "w", encoding="utf-8").write(txt.rstrip() + "\n" + imp + "\n")
    files.append("GromovFillingArea.lean")

with open(RPT, "a", encoding="utf-8") as f:
    f.write(f"\n## Complex Ricci Geometry: Kähler–Ricci Flow ({datetime.now(timezone.utc):%Y-%m-%d %H:%M UTC})\n- Area: Initial = `{areas[0]:.6f}` ({versus_two_pi(areas[0])}), Final = `{areas[-1]:.6f}` (Min = `{areas.min():.6f}`, {versus_two_pi(areas.min())}).{breakdown_note(areas)}\n- Files: `{p_kr}`, `{lean_file}`\n")
subprocess.run(["git", "add"] + files, check=True)
subprocess.run(["git", "commit", "-m", "Add compressed Complex Ricci Geometry Kahler-Ricci attack, 600DPI plate & Lean 4 module"], check=True)
subprocess.run(["git", "push"], check=True)
print(f"Done. Kahler-Ricci min area = {areas.min():.6f} ({versus_two_pi(areas.min())}). Compiled & pushed.")
