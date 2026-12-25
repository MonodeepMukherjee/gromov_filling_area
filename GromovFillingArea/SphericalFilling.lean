/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.ConformalAreaFormula
public import GromovFillingArea.DiskCovering
public import GromovFillingArea.HemisphereWitness
public import GromovFillingArea.TopologicalSurfaceFilling
public import Mathlib.MeasureTheory.Constructions.HaarToSphere

/-!
# Fillings inside a round hypersphere satisfy Gromov's conjecture

Let `E` be a real inner product space of any dimension, finite or not, and let `e₁, e₂` be
orthonormal. Suppose `F : IsometricFilling M` has a map `f : M → E` which is `1`-Lipschitz, has
values in the unit sphere and sends the boundary to the great circle
`θ ↦ cos θ • e₁ + sin θ • e₂`. Then `8 ≤ μH[2] (univ : Set M)`, which is Gromov's sharp bound
`Area(M) ≥ 2π` in Mathlib's normalization (`eight_le_muH_of_sphere_map`).

The proof needs no integral geometry:

1. **Folding.** `fold v = (⟪e₁, v⟫, ⟪e₂, v⟫, ‖rest of v‖)` is `1`-Lipschitz from `E` to `ℝ³`. It
   maps the unit sphere to the closed upper hemisphere and fixes the great circle.
2. **Covering.** The first two coordinates of `fold ∘ f` map `M` to the unit disk and the boundary
   homeomorphically to the unit circle. Since the boundary is not a retract of `M`, they cover the
   disk (`disk_covered_of_no_retraction`). So `fold ∘ f` covers the hemisphere.
3. **Area of the hemisphere.** Inverse stereographic projection `stereo` has the conformal factor
   `2 / (1 + ‖w‖²)`, so `area_lower_bound` gives `μH[2] ≥ (4 / π) · 2π = 8` for its image.

`ofSphereMap` shows that surfaces in a sphere spanning a great circle are fillings: the boundary
has no shortcut because distances in `M` are at least the angles in the sphere.
-/

open MeasureTheory Metric Set Real InnerProductGeometry
open scoped ENNReal

@[expose] public section

noncomputable section

namespace SphericalFilling

open Hemisphere (E3 norm_sq_E3)

/-! ### Folding the sphere onto the upper hemisphere -/

section Fold

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The component of `v` orthogonal to `e₁` and `e₂` (when these are orthonormal). -/
def rest (e₁ e₂ v : E) : E := v - (inner ℝ e₁ v • e₁ + inner ℝ e₂ v • e₂)

/-- `v ↦ (⟪e₁, v⟫, ⟪e₂, v⟫, ‖rest v‖)`. -/
def fold (e₁ e₂ v : E) : E3 := !₂[inner ℝ e₁ v, inner ℝ e₂ v, ‖rest e₁ e₂ v‖]

theorem rest_sub (e₁ e₂ v w : E) : rest e₁ e₂ v - rest e₁ e₂ w = rest e₁ e₂ (v - w) := by
  simp only [rest, inner_sub_right, sub_smul]
  abel

/-- Pythagoras for the splitting `E = span {e₁, e₂} ⊕ rest`. -/
theorem norm_sq_split {e₁ e₂ : E} (h₁ : ‖e₁‖ = 1) (h₂ : ‖e₂‖ = 1) (h : inner ℝ e₁ e₂ = 0)
    (v : E) : ‖v‖ ^ 2 = inner ℝ e₁ v ^ 2 + inner ℝ e₂ v ^ 2 + ‖rest e₁ e₂ v‖ ^ 2 := by
  have h11 : inner ℝ e₁ e₁ = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, h₁, one_pow]
  have h22 : inner ℝ e₂ e₂ = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, h₂, one_pow]
  have h21 : inner ℝ e₂ e₁ = (0 : ℝ) := by rw [real_inner_comm, h]
  rw [rest, ← real_inner_self_eq_norm_sq (v - _), ← real_inner_self_eq_norm_sq v]
  simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, h11, h22, h21, h,
    real_inner_comm e₁ v, real_inner_comm e₂ v]
  ring

/-- Folding does not increase distances, because `|‖a‖ - ‖b‖| ≤ ‖a - b‖`. -/
theorem lipschitzWith_fold {e₁ e₂ : E} (h₁ : ‖e₁‖ = 1) (h₂ : ‖e₂‖ = 1)
    (h : inner ℝ e₁ e₂ = 0) : LipschitzWith 1 (fold e₁ e₂) := by
  refine LipschitzWith.of_dist_le_mul fun v w => ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  have h3 : (‖rest e₁ e₂ v‖ - ‖rest e₁ e₂ w‖) ^ 2 ≤ ‖rest e₁ e₂ (v - w)‖ ^ 2 := by
    rw [← rest_sub, ← sq_abs (‖rest e₁ e₂ v‖ - _)]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_norm_sub_norm_le _ _) 2
  rw [norm_sq_E3, norm_sq_split h₁ h₂ h (v - w), inner_sub_right, inner_sub_right]
  simpa [fold] using h3

end Fold

/-! ### Inverse stereographic projection and the area of the hemisphere -/

/-- Inverse stereographic projection. It maps the open unit disk to the open upper hemisphere. -/
def stereo (w : ℂ) : E3 :=
  !₂[2 * w.re / (1 + ‖w‖ ^ 2), 2 * w.im / (1 + ‖w‖ ^ 2), (1 - ‖w‖ ^ 2) / (1 + ‖w‖ ^ 2)]

theorem norm_sq_re_im (w : ℂ) : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring

/-- The chord formula `‖stereo w - stereo z‖² = 4 ‖w - z‖² / ((1 + ‖w‖²) (1 + ‖z‖²))`. -/
theorem norm_sq_stereo_sub (w z : ℂ) :
    ‖stereo w - stereo z‖ ^ 2 = 4 * ‖w - z‖ ^ 2 / ((1 + ‖w‖ ^ 2) * (1 + ‖z‖ ^ 2)) := by
  have hw : 1 + ‖w‖ ^ 2 ≠ 0 := by positivity
  have hz : 1 + ‖z‖ ^ 2 ≠ 0 := by positivity
  rw [norm_sq_E3]
  simp only [stereo, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  rw [norm_sq_re_im w] at hw ⊢
  rw [norm_sq_re_im z] at hz ⊢
  rw [norm_sq_re_im (w - z), Complex.sub_re, Complex.sub_im]
  field_simp
  ring

/-- The conformal factor of `stereo`. -/
def factor (w : ℂ) : ℝ := 2 / (1 + ‖w‖ ^ 2)

theorem factor_pos (w : ℂ) : 0 < factor w := by
  unfold factor
  positivity

theorem continuous_factor : Continuous factor := by
  unfold factor
  exact continuous_const.div (by fun_prop) fun w => by positivity

theorem dist_stereo_sq (w z : ℂ) :
    dist (stereo w) (stereo z) ^ 2 = factor w * factor z * ‖w - z‖ ^ 2 := by
  rw [dist_eq_norm, norm_sq_stereo_sub, factor, factor]
  field_simp
  ring

theorem continuous_stereo : Continuous stereo := by
  have h : ∀ w : ℂ, 1 + ‖w‖ ^ 2 ≠ 0 := fun w => by positivity
  unfold stereo
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact (by fun_prop : Continuous fun w : ℂ => 2 * w.re).div (by fun_prop) h
  · exact (by fun_prop : Continuous fun w : ℂ => 2 * w.im).div (by fun_prop) h
  · exact (by fun_prop : Continuous fun w : ℂ => 1 - ‖w‖ ^ 2).div (by fun_prop) h

theorem injective_stereo : Function.Injective stereo := by
  intro w z h
  have h1 := dist_stereo_sq w z
  rw [h, dist_self] at h1
  have h2 := mul_pos (factor_pos w) (factor_pos z)
  have h3 : ‖w - z‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖w - z‖]
  exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h3))

/-- `stereo` expands distances near `z` at least by `(1 - ε) factor z`. -/
theorem stereo_expands (z : ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ w₁ ∈ ball z δ, ∀ w₂ ∈ ball z δ,
      (1 - ε) * factor z * ‖w₁ - w₂‖ ≤ dist (stereo w₁) (stereo w₂) := by
  have hz := factor_pos z
  have hev := continuous_factor.continuousAt.eventually
    (lt_mem_nhds (show (1 - ε) * factor z < factor z by nlinarith))
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff_ball.1 hev
  refine ⟨δ, hδ, fun w₁ h₁ w₂ h₂ => ?_⟩
  rcases le_or_gt (1 - ε) 0 with h0 | h0
  · refine le_trans ?_ dist_nonneg
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg h0 hz.le) (norm_nonneg _)
  · refine le_of_sq_le_sq ?_ dist_nonneg
    have hc : 0 < (1 - ε) * factor z := mul_pos h0 hz
    rw [dist_stereo_sq, mul_pow]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [sq]
    exact mul_le_mul (hb w₁ h₁).le (hb w₂ h₂).le hc.le (factor_pos _).le

theorem hasDerivAt_antideriv (r : ℝ) :
    HasDerivAt (fun x : ℝ => -2 / (1 + x ^ 2)) (r * (2 / (1 + r ^ 2)) ^ 2) r := by
  have h1 : HasDerivAt (fun x : ℝ => 1 + x ^ 2) (2 * r) r := by
    simpa using (hasDerivAt_pow 2 r).const_add (1 : ℝ)
  have hne : 1 + r ^ 2 ≠ 0 := by positivity
  convert (hasDerivAt_const r (-2 : ℝ)).div h1 hne using 1
  field_simp
  ring

/-- `∫₀¹ r (2 / (1 + r²))² dr = 1`. -/
theorem integral_radial : ∫ r in (0 : ℝ)..1, r * (2 / (1 + r ^ 2)) ^ 2 = 1 := by
  have hc : Continuous fun r : ℝ => r * (2 / (1 + r ^ 2)) ^ 2 :=
    continuous_id.mul ((continuous_const.div (by fun_prop) fun r => by positivity).pow 2)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hasDerivAt_antideriv r)
    (hc.intervalIntegrable 0 1)]
  norm_num

/-- The hemisphere has Riemannian area `2π`. -/
theorem integral_factor_sq : ∫ w in ball (0 : ℂ) 1, factor w ^ 2 = 2 * π := by
  have h := integral_fun_norm_addHaar (volume : Measure ℂ)
    (fun r : ℝ => (Iio (1 : ℝ)).indicator (fun r => (2 / (1 + r ^ 2)) ^ 2) r)
  have hl : ∫ w in ball (0 : ℂ) 1, factor w ^ 2 =
      ∫ w : ℂ, (Iio (1 : ℝ)).indicator (fun r => (2 / (1 + r ^ 2)) ^ 2) ‖w‖ := by
    rw [← integral_indicator measurableSet_ball]
    refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
    simp [indicator, factor]
  have hr : ∫ y in Ioi (0 : ℝ), y ^ (Module.finrank ℝ ℂ - 1) •
      (Iio (1 : ℝ)).indicator (fun r => (2 / (1 + r ^ 2)) ^ 2) y = 1 := by
    have h1 : ∀ y : ℝ, y ^ (Module.finrank ℝ ℂ - 1) •
        (Iio (1 : ℝ)).indicator (fun r => (2 / (1 + r ^ 2)) ^ 2) y =
        (Iio (1 : ℝ)).indicator (fun r => r * (2 / (1 + r ^ 2)) ^ 2) y := by
      intro y
      by_cases hy : y < 1 <;> simp [indicator, Complex.finrank_real_complex, hy]
    simp_rw [h1]
    rw [setIntegral_indicator measurableSet_Iio, Ioi_inter_Iio, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one, integral_radial]
  rw [hl, h, hr, Complex.finrank_real_complex]
  simp [Measure.real, Complex.volume_ball]

theorem lintegral_factor_sq :
    ∫⁻ w in ball (0 : ℂ) 1, ENNReal.ofReal (factor w ^ 2) = ENNReal.ofReal (2 * π) := by
  have hint : IntegrableOn (fun w => factor w ^ 2) (ball (0 : ℂ) 1) :=
    ((continuous_factor.pow 2).continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : ℂ) 1)).mono_set ball_subset_closedBall
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall fun w => sq_nonneg _), integral_factor_sq]

/-- **The open upper hemisphere of `S² ⊆ ℝ³` has `μH[2] ≥ 8`** for the chordal distance. -/
theorem eight_le_muH_stereo : (8 : ℝ≥0∞) ≤ μH[2] (stereo '' ball 0 1) := by
  have h := ConformalAreaFormula.area_lower_bound isOpen_ball continuous_stereo.continuousOn
    injective_stereo.injOn continuous_factor.continuousOn (fun z _ => factor_pos z)
    (U := ball (0 : ℂ) 1) (fun z _ ε hε => stereo_expands z hε)
  rw [lintegral_factor_sq, ← ENNReal.ofReal_mul (by positivity)] at h
  have h8 : 4 / π * (2 * π) = 8 := by
    field_simp
    norm_num
  rw [h8] at h
  simpa using h

/-! ### Covering the hemisphere -/

variable {M : Type*} [MetricSpace M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The map `θ ↦ e^{iθ}` to the unit circle of `ℂ`. -/
def circleMap (θ : Circle2Pi) : sphere (0 : ℂ) 1 :=
  ⟨AddCircle.toCircle θ, by simp⟩

theorem continuous_circleMap : Continuous circleMap :=
  (continuous_subtype_val.comp AddCircle.continuous_toCircle).subtype_mk _

theorem bijective_circleMap : Function.Bijective circleMap := by
  refine ⟨fun a b h => AddCircle.injective_toCircle Real.two_pi_pos.ne'
    (Circle.ext (congrArg Subtype.val h)), fun z => ?_⟩
  obtain ⟨θ, hθ⟩ := Hemisphere.projHomeo_ι_onto z z.2
  rw [Hemisphere.projHomeo_ι] at hθ
  exact ⟨θ, Subtype.ext hθ⟩

/-- `Circle2Pi` is homeomorphic to the unit circle of `ℂ`, by `θ ↦ e^{iθ}`. -/
def circleHomeo : Circle2Pi ≃ₜ sphere (0 : ℂ) 1 :=
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ bijective_circleMap)
    continuous_circleMap

theorem circleHomeo_coe (t : ℝ) :
    (circleHomeo (t : Circle2Pi) : ℂ) = Complex.exp (t * Complex.I) :=
  Hemisphere.toCircle_coe t

/-- The projection of a sphere-valued map to the plane of `e₁, e₂` covers the unit disk. -/
theorem disk_covered (F : IsometricFilling M) {e₁ e₂ : E} (h₁ : ‖e₁‖ = 1) (h₂ : ‖e₂‖ = 1)
    (h : inner ℝ e₁ e₂ = 0) {f : M → E} (hf : Continuous f)
    (hbd : ∀ t : ℝ, f (F.ι (t : Circle2Pi)) = cos t • e₁ + sin t • e₂) :
    closedBall (0 : ℂ) 1 ⊆ range fun x => (⟨inner ℝ e₁ (f x), inner ℝ e₂ (f x)⟩ : ℂ) := by
  have hc : Continuous fun x => (⟨inner ℝ e₁ (f x), inner ℝ e₂ (f x)⟩ : ℂ) :=
    Complex.equivRealProdCLM.symm.continuous.comp
      ((continuous_const.inner hf).prodMk (continuous_const.inner hf))
  refine disk_covered_of_no_retraction F one_pos _ hc circleHomeo (fun θ => ?_)
    F.no_boundary_retraction
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective θ
  have h11 : inner ℝ e₁ e₁ = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, h₁, one_pow]
  have h22 : inner ℝ e₂ e₂ = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, h₂, one_pow]
  have h21 : inner ℝ e₂ e₁ = (0 : ℝ) := by rw [real_inner_comm, h]
  refine (circleHomeo_coe t).trans ?_
  have hb := hbd t
  apply Complex.ext
  · rw [Complex.exp_ofReal_mul_I_re]
    change _ = inner ℝ e₁ (f (F.ι (t : Circle2Pi)))
    rw [hb, inner_add_right, real_inner_smul_right, real_inner_smul_right, h11, h]
    ring
  · rw [Complex.exp_ofReal_mul_I_im]
    change _ = inner ℝ e₂ (f (F.ι (t : Circle2Pi)))
    rw [hb, inner_add_right, real_inner_smul_right, real_inner_smul_right, h22, h21]
    ring

/-- A unit vector over the point `2w / (1 + ‖w‖²)` of the disk folds to `stereo w`. -/
theorem fold_eq_stereo {e₁ e₂ v : E} (h₁ : ‖e₁‖ = 1) (h₂ : ‖e₂‖ = 1) (h : inner ℝ e₁ e₂ = 0)
    (hv : ‖v‖ = 1) {w : ℂ} (hw : ‖w‖ < 1) (ha : inner ℝ e₁ v = 2 * w.re / (1 + ‖w‖ ^ 2))
    (hb : inner ℝ e₂ v = 2 * w.im / (1 + ‖w‖ ^ 2)) : fold e₁ e₂ v = stereo w := by
  have hs := norm_sq_split h₁ h₂ h v
  have hD : 0 < 1 + ‖w‖ ^ 2 := by positivity
  have hc : ‖rest e₁ e₂ v‖ = (1 - ‖w‖ ^ 2) / (1 + ‖w‖ ^ 2) := by
    have h0 : 0 ≤ (1 - ‖w‖ ^ 2) / (1 + ‖w‖ ^ 2) :=
      div_nonneg (by nlinarith [norm_nonneg w]) hD.le
    refine (sq_eq_sq₀ (norm_nonneg _) h0).1 ?_
    have hs' : ‖rest e₁ e₂ v‖ ^ 2 =
        1 - (2 * w.re / (1 + ‖w‖ ^ 2)) ^ 2 - (2 * w.im / (1 + ‖w‖ ^ 2)) ^ 2 := by
      rw [hv, ha, hb] at hs
      linarith
    rw [hs']
    rw [norm_sq_re_im w] at hD ⊢
    field_simp
    ring
  rw [fold, stereo, ha, hb, hc]

theorem norm_double_le (w : ℂ) :
    (⟨2 * w.re / (1 + ‖w‖ ^ 2), 2 * w.im / (1 + ‖w‖ ^ 2)⟩ : ℂ) ∈ closedBall (0 : ℂ) 1 := by
  have hD : 0 < 1 + ‖w‖ ^ 2 := by positivity
  rw [mem_closedBall, dist_zero_right]
  refine le_of_sq_le_sq ?_ zero_le_one
  rw [norm_sq_re_im]
  change (2 * w.re / (1 + ‖w‖ ^ 2)) ^ 2 + (2 * w.im / (1 + ‖w‖ ^ 2)) ^ 2 ≤ 1 ^ 2
  rw [div_pow, div_pow, ← add_div, div_le_iff₀ (by positivity)]
  have hn := norm_sq_re_im w
  nlinarith [sq_nonneg (1 - ‖w‖ ^ 2)]

/-- `fold ∘ f` covers the open upper hemisphere. -/
theorem hemisphere_covered (F : IsometricFilling M) {e₁ e₂ : E} (h₁ : ‖e₁‖ = 1)
    (h₂ : ‖e₂‖ = 1) (h : inner ℝ e₁ e₂ = 0) {f : M → E} (hf : Continuous f)
    (hS : ∀ x, ‖f x‖ = 1)
    (hbd : ∀ t : ℝ, f (F.ι (t : Circle2Pi)) = cos t • e₁ + sin t • e₂) :
    stereo '' ball 0 1 ⊆ (fun x => fold e₁ e₂ (f x)) '' univ := by
  rintro _ ⟨w, hw, rfl⟩
  rw [mem_ball, dist_zero_right] at hw
  obtain ⟨x, hx⟩ := disk_covered F h₁ h₂ h hf hbd (norm_double_le w)
  exact ⟨x, mem_univ x, fold_eq_stereo h₁ h₂ h (hS x) hw (congrArg Complex.re hx)
    (congrArg Complex.im hx)⟩

/-! ### Main results -/

/-- **Fillings in a round hypersphere satisfy Gromov's conjecture.** If a filling `M` of the circle
of length `2π` has a `1`-Lipschitz map to the unit sphere of a real inner product space (of any
dimension) that sends the boundary to a great circle, then `8 ≤ μH[2] M`, i.e. `Area(M) ≥ 2π`.

`1`-Lipschitz refers to the chord `‖f x - f y‖`, which is weaker than asking it for the angle. -/
theorem eight_le_muH_of_sphere_map (F : IsometricFilling M) {e₁ e₂ : E} (h₁ : ‖e₁‖ = 1)
    (h₂ : ‖e₂‖ = 1) (h : inner ℝ e₁ e₂ = 0) {f : M → E} (hf : LipschitzWith 1 f)
    (hS : ∀ x, ‖f x‖ = 1)
    (hbd : ∀ t : ℝ, f (F.ι (t : Circle2Pi)) = cos t • e₁ + sin t • e₂) :
    (8 : ℝ≥0∞) ≤ μH[2] (univ : Set M) := by
  have hL : LipschitzWith 1 fun x => fold e₁ e₂ (f x) := by
    have h' := (lipschitzWith_fold h₁ h₂ h).comp hf
    rwa [one_mul] at h'
  calc (8 : ℝ≥0∞) ≤ μH[2] (stereo '' ball 0 1) := eight_le_muH_stereo
    _ ≤ μH[2] ((fun x => fold e₁ e₂ (f x)) '' univ) :=
        measure_mono (hemisphere_covered F h₁ h₂ h hf.continuous hS hbd)
    _ ≤ μH[2] (univ : Set M) := by
        simpa using hL.hausdorffMeasure_image_le (d := 2) (by norm_num) univ

/-- On the unit sphere the chord is at most the arc. -/
theorem norm_sub_le_angle {x y : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) : ‖x - y‖ ≤ angle x y := by
  have h := norm_sub_sq_real x y
  have hc : inner ℝ x y = cos (angle x y) := by rw [cos_angle, hx, hy, mul_one, div_one]
  rw [hx, hy, hc] at h
  refine le_of_sq_le_sq ?_ (angle_nonneg x y)
  linarith [one_sub_sq_div_two_le_cos (x := angle x y)]

/-- The angle between two points of a great circle is their distance in `Circle2Pi`. -/
theorem angle_great_circle {e₁ e₂ : E} (h₁ : ‖e₁‖ = 1) (h₂ : ‖e₂‖ = 1)
    (h : inner ℝ e₁ e₂ = 0) {c : Circle2Pi → E}
    (hc : ∀ t : ℝ, c (t : Circle2Pi) = cos t • e₁ + sin t • e₂) (θ φ : Circle2Pi) :
    angle (c θ) (c φ) = dist θ φ := by
  obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective θ
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective φ
  have h11 : inner ℝ e₁ e₁ = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, h₁, one_pow]
  have h22 : inner ℝ e₂ e₂ = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, h₂, one_pow]
  have h21 : inner ℝ e₂ e₁ = (0 : ℝ) := by rw [real_inner_comm, h]
  have hin : ∀ s t : ℝ, inner ℝ (cos s • e₁ + sin s • e₂) (cos t • e₁ + sin t • e₂) =
      cos s * cos t + sin s * sin t := by
    intro s t
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      h11, h22, h21, h]
    ring
  have hn : ∀ s : ℝ, ‖cos s • e₁ + sin s • e₂‖ = 1 := by
    intro s
    refine Hemisphere.eq_one_of_sq (norm_nonneg _) ?_
    rw [← real_inner_self_eq_norm_sq, hin]
    nlinarith [sin_sq_add_cos_sq s]
  have key := Hemisphere.dist_ι (s : Circle2Pi) (t : Circle2Pi)
  change angle (c (s : Circle2Pi)) (c (t : Circle2Pi)) = dist (s : Circle2Pi) (t : Circle2Pi)
  rw [← key, Hemisphere.Hemi.dist_def, angle, angle, (Hemisphere.ι _).2.1, (Hemisphere.ι _).2.1,
    hc, hc, hn, hn, hin, Hemisphere.inner_ι, ← AddCircle.coe_sub, Hemisphere.toCircle_coe,
    Complex.exp_ofReal_mul_I_re, cos_sub]

/-- **Surfaces in a sphere spanning a great circle are isometric fillings.** Let `f : M → E` map
into the unit sphere and not increase distances, with the angle as distance on the sphere. Let
`ι` be a closed curve in `M` with `dist (ι θ) (ι φ) ≤ dist θ φ`, mapped by `f` to a great circle.
Then `ι` has no shortcut in `M`. -/
def ofSphereMap {e₁ e₂ : E} (h₁ : ‖e₁‖ = 1) (h₂ : ‖e₂‖ = 1) (h : inner ℝ e₁ e₂ = 0)
    {f : M → E} (hf : ∀ x y, angle (f x) (f y) ≤ dist x y) (ι : Circle2Pi → M)
    (hι : LipschitzWith 1 ι)
    (hbd : ∀ t : ℝ, f (ι (t : Circle2Pi)) = cos t • e₁ + sin t • e₂)
    (hr : ¬ ∃ r : M → Circle2Pi, Continuous r ∧ ∀ θ, r (ι θ) = θ) : IsometricFilling M where
  ι := ι
  isometry_ι := Isometry.of_dist_eq fun θ φ => le_antisymm (by simpa using hι.dist_le_mul θ φ)
    ((angle_great_circle h₁ h₂ h (c := fun θ => f (ι θ)) hbd θ φ).symm.trans_le (hf _ _))
  is_orientable_surface := True
  valid_topology := trivial
  no_boundary_retraction := hr

/-- **The sharp bound for surfaces in a sphere**, without assuming that `M` is a filling: `f` does
not increase distances (angles on the sphere), the boundary curve `ι` is `1`-Lipschitz and goes to
a great circle, and it is not a retract of `M`. -/
theorem eight_le_muH_of_angle_le {e₁ e₂ : E} (h₁ : ‖e₁‖ = 1) (h₂ : ‖e₂‖ = 1)
    (h : inner ℝ e₁ e₂ = 0) {f : M → E} (hS : ∀ x, ‖f x‖ = 1)
    (hf : ∀ x y, angle (f x) (f y) ≤ dist x y) (ι : Circle2Pi → M) (hι : LipschitzWith 1 ι)
    (hbd : ∀ t : ℝ, f (ι (t : Circle2Pi)) = cos t • e₁ + sin t • e₂)
    (hr : ¬ ∃ r : M → Circle2Pi, Continuous r ∧ ∀ θ, r (ι θ) = θ) :
    (8 : ℝ≥0∞) ≤ μH[2] (univ : Set M) := by
  have hL : LipschitzWith 1 f := LipschitzWith.of_dist_le_mul fun x y => by
    rw [NNReal.coe_one, one_mul, dist_eq_norm]
    exact (norm_sub_le_angle (hS x) (hS y)).trans (hf x y)
  obtain ⟨F, hF⟩ : ∃ F : IsometricFilling M, F.ι = ι :=
    ⟨ofSphereMap (f := f) h₁ h₂ h hf ι hι hbd hr, rfl⟩
  exact eight_le_muH_of_sphere_map F h₁ h₂ h hL hS fun t => by rw [hF]; exact hbd t

/-- **Every genus.** The bound when the boundary class is a product of squares in `π₁(M)`. By
`TopologicalSurfaceFilling.commutator_le_closure_squares` this covers products of commutators, the
relation satisfied by the boundary of a compact orientable surface of any genus. -/
theorem eight_le_muH_of_mem_squares {e₁ e₂ : E} (h₁ : ‖e₁‖ = 1) (h₂ : ‖e₂‖ = 1)
    (h : inner ℝ e₁ e₂ = 0) {f : M → E} (hS : ∀ x, ‖f x‖ = 1)
    (hf : ∀ x y, angle (f x) (f y) ≤ dist x y) (ι : Circle2Pi → M) (hι : LipschitzWith 1 ι)
    (hbd : ∀ t : ℝ, f (ι (t : Circle2Pi)) = cos t • e₁ + sin t • e₂)
    (hrel : TopologicalSurfaceFilling.boundaryClass ι hι.continuous ∈
      TopologicalSurfaceFilling.squares (FundamentalGroup M (ι 0))) :
    (8 : ℝ≥0∞) ≤ μH[2] (univ : Set M) :=
  eight_le_muH_of_angle_le (f := f) h₁ h₂ h hS hf ι hι hbd
    (TopologicalSurfaceFilling.no_retraction_of_mem_squares ι hι.continuous hrel)

/-- The hypotheses are satisfiable and the bound applies to the round hemisphere itself. -/
theorem eight_le_muH_hemi : (8 : ℝ≥0∞) ≤ μH[2] (univ : Set Hemisphere.Hemi) := by
  refine eight_le_muH_of_angle_le (e₁ := (!₂[1, 0, 0] : E3)) (e₂ := !₂[0, 1, 0]) ?_ ?_ ?_
    (f := fun p => p.1) (fun p => p.2.1) (fun p q => le_rfl) Hemisphere.ι
    Hemisphere.isometry_ι.lipschitzWith (fun t => ?_)
    Hemisphere.hemiIsometricFilling.no_boundary_retraction
  · exact Hemisphere.eq_one_of_sq (norm_nonneg _) (by rw [norm_sq_E3]; simp)
  · exact Hemisphere.eq_one_of_sq (norm_nonneg _) (by rw [norm_sq_E3]; simp)
  · rw [Hemisphere.inner_E3]
    simp
  · ext i
    fin_cases i <;> simp [Hemisphere.ι, Hemisphere.lift, Hemisphere.toCircle_coe,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, -Complex.ofReal_cos]

end SphericalFilling

end

end
