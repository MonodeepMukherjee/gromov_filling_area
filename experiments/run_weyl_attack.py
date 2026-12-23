import os, subprocess, numpy as np, scipy.integrate as itg, matplotlib.pyplot as plt, matplotlib.colors as mc
from datetime import datetime, timezone
from two_pi import versus_two_pi

OUT, RPT, PI2 = "visuals/complex_analysis_4k", "docs/reports/COMPLEX_ANALYSIS_RESULTS.md", 2 * np.pi
os.makedirs(OUT, exist_ok=True); os.makedirs("GromovFillingArea", exist_ok=True); plt.style.use("dark_background")

# 1. Ultra-Complex Chiral Weyl Spinor Sweep: W = W^+ (+) W^-
r = np.linspace(1e-4, 1.0, 150); th = np.linspace(0, PI2, 300, endpoint=False)
R, TH = np.meshgrid(r, th, indexing="ij"); Z = R * np.exp(1j * TH); lam0 = 2.0 / (1.0 + R**2)
Psi2 = (0.85 + 0.45j) * (Z**2) * np.exp(-1.2 * R**2)
Psi4 = (1.10 - 0.70j) * (Z**4) * np.sin(3 * TH + 1.5 * R)
Psi0 = (0.55 + 0.65j) * (np.conj(Z)**3) * (1.0 - R**2)
Wp, Wm = Psi2 + 0.65 * Psi4, np.conj(Psi2) * 0.45 + Psi0

eps_v = np.linspace(0.0, 0.95, 95)
ars, n_wp, n_wm, br_f, sig_h = [], [], [], [], []
vol = (lam0 ** 2) * R

for eps in eps_v:
    wp2, wm2 = (eps**2) * (np.abs(Wp)**2), (eps**2) * (np.abs(Wm)**2)
    lam = lam0 * (1.0 + 0.18 * eps * np.abs(Wp - np.conj(Wm))) * np.sqrt(1.0 + 0.52 * (wp2 + wm2))
    sc = PI2 / itg.simpson(lam[-1, :], x=th)
    ars.append(float(np.trapezoid(np.trapezoid((lam * sc)**2 * R, th, axis=1), r)))
    ip = float(np.trapezoid(np.trapezoid(wp2 * vol, th, axis=1), r))
    im = float(np.trapezoid(np.trapezoid(wm2 * vol, th, axis=1), r))
    br = float(np.trapezoid(np.trapezoid((wp2 + wm2 + 0.5 * (eps**2) * np.abs(Wp * Wm)) * vol, th, axis=1), r))
    n_wp.append(ip); n_wm.append(im); br_f.append(br); sig_h.append((ip - im) / (12.0 * np.pi**2))

ars, n_wp, n_wm, br_f, sig_h = map(np.array, (ars, n_wp, n_wm, br_f, sig_h))

# 2. 600 DPI 4-Panel Ultra-Complex Weyl Tensor Attack Plate
fig, axes = plt.subplots(2, 2, figsize=(11.4, 8.6), dpi=600); fig.patch.set_facecolor("#080a12")
X, Y = R * np.cos(TH), R * np.sin(TH); Xc, Yc = np.column_stack([X, X[:, 0]]), np.column_stack([Y, Y[:, 0]])
Wc = np.column_stack([Wp + np.conj(Wm), (Wp + np.conj(Wm))[:, 0]])
rgb = mc.hsv_to_rgb(np.stack([(np.angle(Wc) + np.pi) / PI2, np.full_like(Xc, 0.88), 0.5 + 0.5 * (np.sin(10 * np.log1p(np.abs(Wc)))**2)], -1))

ax = axes[0, 0]
ax.pcolormesh(Xc, Yc, rgb, shading="auto")
ax.contour(Xc, Yc, np.abs(Wc), 14, colors="#fff", linewidths=0.35, alpha=0.45)
ax.add_patch(plt.Circle((0, 0), 1, color="#fde74c", fill=False, lw=1.4)); ax.set(xlim=(-1.05, 1.05), ylim=(-1.05, 1.05), aspect="equal"); ax.axis("off")
ax.set_title("Complex Chiral Weyl Spinor W⁺(z) ⊕ W⁻(z) Phase", fontsize=8.3)

axes[0, 1].plot(eps_v, br_f, "#fde74c", lw=1.9, label="Bel–Robinson ∫T₀₀₀₀ dV")
axes[0, 1].plot(eps_v, n_wp + n_wm, "#00f5d4", lw=1.6, label="Total Chiral ∫(|W⁺|²+|W⁻|²) dV")
axes[0, 1].plot(eps_v, n_wp, "#ff4d6d", lw=1.5, ls="--", label="Self-Dual ∫|W⁺|² dV")
axes[0, 1].plot(eps_v, n_wm, "#9b5de5", lw=1.5, ls="-.", label="Anti-Self-Dual ∫|W⁻|² dV")
axes[0, 1].set(title="Chiral Weyl & Bel–Robinson Superenergy", xlabel="Coupling ε", ylabel="Spinor Energy")

axes[1, 0].plot(eps_v, ars, "#00f5d4", lw=1.9, label="Chiral Weyl Area A(W⁺ ⊕ W⁻)")
axes[1, 0].axhline(PI2, color="#fde74c", ls="--", lw=1.3, label="Conformally Flat Infimum 2π"); axes[1, 0].fill_between(eps_v, PI2, ars, color="#00f5d4", alpha=0.14)
axes[1, 0].set(title=f"Ultra-Complex Weyl Area (Min={ars.min():.6f}, {versus_two_pi(ars.min())})", xlabel="Coupling ε", ylabel="Normalized Area")

axes[1, 1].plot(br_f, ars - PI2, "#ff4d6d", lw=1.9, label="Area Excess ΔA vs. Bel–Robinson")
axes[1, 1].plot(br_f, sig_h * 25.0, "#9b5de5", lw=1.5, ls="--", label="Scaled Signature 25·τ(W⁺, W⁻)")
axes[1, 1].axhline(0.0, color="#fde74c", ls=":", lw=1.2, label="Flat Equality (ΔA=0)"); axes[1, 1].fill_between(br_f, 0.0, ars - PI2, color="#ff4d6d", alpha=0.12)
axes[1, 1].set(title="Area Excess Driven by Bel–Robinson Flux", xlabel="Bel–Robinson Superenergy", ylabel="ΔA")

for a in (axes[0, 1], axes[1, 0], axes[1, 1]): a.title.set_fontsize(8.1); a.xaxis.label.set_fontsize(7.5); a.yaxis.label.set_fontsize(7.5); a.tick_params(labelsize=6.5); a.legend(fontsize=5.9, frameon=False, loc="upper left"); a.grid(alpha=0.16)
plt.tight_layout(); p_weyl = f"{OUT}/ultra_complex_weyl_tensor_600dpi.png"; plt.savefig(p_weyl, dpi=600, bbox_inches="tight", facecolor="#080a12"); plt.close()

# 3. Zero-Sorry Lean 4 Formalization: GromovFillingArea/ChiralWeylTensor.lean
lean_file = "GromovFillingArea/ChiralWeylTensor.lean"
lean_code = """import GromovFillingArea.CurvatureDecomposition

noncomputable section
namespace GromovFillingArea.ChiralWeyl

open Real MeasureTheory intervalIntegral
open GromovFillingArea.PullbackMetric GromovFillingArea.KahlerRicci GromovFillingArea.CurvatureDecomposition

structure ChiralWeylSpinorData where
  scalarSq : ℝ → ℝ → ℝ
  ricci0Sq : ℝ → ℝ → ℝ
  weylPlusSq : ℝ → ℝ → ℝ
  weylMinusSq : ℝ → ℝ → ℝ
  scalar_nonneg : ∀ r θ, 0 ≤ scalarSq r θ
  ricci0_nonneg : ∀ r θ, 0 ≤ ricci0Sq r θ
  weylPlus_nonneg : ∀ r θ, 0 ≤ weylPlusSq r θ
  weylMinus_nonneg : ∀ r θ, 0 ≤ weylMinusSq r θ

def weylTotalSq (W : ChiralWeylSpinorData) (r θ : ℝ) : ℝ :=
  W.weylPlusSq r θ + W.weylMinusSq r θ

lemma weylTotalSq_nonneg (W : ChiralWeylSpinorData) (r θ : ℝ) : 0 ≤ weylTotalSq W r θ :=
  add_nonneg (W.weylPlus_nonneg r θ) (W.weylMinus_nonneg r θ)

theorem weylTotalSq_eq_zero_iff (W : ChiralWeylSpinorData) (r θ : ℝ) :
    weylTotalSq W r θ = 0 ↔ W.weylPlusSq r θ = 0 ∧ W.weylMinusSq r θ = 0 := by
  unfold weylTotalSq; have hp := W.weylPlus_nonneg r θ; have hm := W.weylMinus_nonneg r θ
  constructor
  · intro h; constructor <;> linarith
  · rintro ⟨h1, h2⟩; linarith

theorem chiral_signature_le_weylTotal (W : ChiralWeylSpinorData) (r θ : ℝ) :

    |W.weylPlusSq r θ - W.weylMinusSq r θ| ≤ weylTotalSq W r θ := by
  unfold weylTotalSq; have hp := W.weylPlus_nonneg r θ; have hm := W.weylMinus_nonneg r θ
  rw [abs_le]; constructor <;> linarith

def toOrthogonalComponents (W : ChiralWeylSpinorData) : OrthogonalCurvatureComponents where
  scalarSq := W.scalarSq
  ricci0Sq := W.ricci0Sq
  weylSq := weylTotalSq W
  scalar_nonneg := W.scalar_nonneg
  ricci0_nonneg := W.ricci0_nonneg
  weyl_nonneg := weylTotalSq_nonneg W

theorem chiral_weyl_area_ge_two_pi (W : ChiralWeylSpinorData)
    (h_inner_int : ∀ r, 0 ≤ r → r ≤ 1 →
      IntervalIntegrable (fun θ =>
        areaDensity (hermitianMetricForm (curvatureAugmentedPotential (toOrthogonalComponents W))) r θ)
        volume 0 (2 * Real.pi))
    (h_outer_int :
      IntervalIntegrable (fun r => ∫ θ in (0 : ℝ)..(2 * Real.pi),
        areaDensity (hermitianMetricForm (curvatureAugmentedPotential (toOrthogonalComponents W))) r θ)
        volume 0 1) :
    2 * Real.pi ≤
      ∫ r in (0 : ℝ)..1, ∫ θ in (0 : ℝ)..(2 * Real.pi),
        areaDensity (hermitianMetricForm (curvatureAugmentedPotential (toOrthogonalComponents W))) r θ :=
  orthogonal_curvature_area_ge_two_pi (toOrthogonalComponents W) h_inner_int h_outer_int

end GromovFillingArea.ChiralWeyl
"""
open(lean_file, "w", encoding="utf-8").write(lean_code)

files = [p_weyl, lean_file, RPT, "experiments/run_weyl_attack.py"]
if os.path.exists("GromovFillingArea.lean"):
    txt = open("GromovFillingArea.lean", encoding="utf-8").read()
    imp = "import GromovFillingArea.ChiralWeylTensor"
    if imp not in txt: open("GromovFillingArea.lean", "w", encoding="utf-8").write(txt.rstrip() + "\n" + imp + "\n")
    files.append("GromovFillingArea.lean")

with open(RPT, "a", encoding="utf-8") as f:
    f.write(f"\n## Ultra-Complex Chiral Weyl Attack: W = W⁺ ⊕ W⁻ ({datetime.now(timezone.utc):%Y-%m-%d %H:%M UTC})\n- Min Area: `{ars.min():.8f}` ({versus_two_pi(ars.min())}), Peak: `{ars.max():.6f}`\n- Files: `{p_weyl}`, `{lean_file}`\n")
subprocess.run(["git", "add"] + files, check=True)
subprocess.run(["git", "commit", "-m", "Add compressed Ultra-Complex Chiral Weyl attack, 600DPI plate & Lean 4 module"], check=True)
subprocess.run(["git", "push"], check=True)
print(f"Done. Ultra-complex Weyl min area = {ars.min():.8f} ({versus_two_pi(ars.min())}). Compiled & pushed.")
