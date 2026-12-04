/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.LipschitzSixteenPiSq
public import GromovFillingArea.BrouwerDiskFilling
public import GromovFillingArea.BoundaryProfile
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality
public import Mathlib.Geometry.Euclidean.Triangle
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# The round hemisphere is a `LipschitzParamFilling`

This module shows that `gromov_lipschitz_sixteen_pi_sq_div_27` is not vacuous. The witness
is the closed upper unit hemisphere `Hemi ⊂ ℝ³` with its great-circle (angle) metric.

* The metric is `InnerProductGeometry.angle`. Its triangle inequality is Mathlib's
  `angle_le_angle_add_angle`. Chord and arc are comparable,
  `‖x - y‖ ≤ ∠(x, y) ≤ (π/2) ‖x - y‖`, so `Hemi` is compact.
* The boundary `ι θ = (cos θ, sin θ, 0)` is an isometry from `Circle2Pi`.
* Vertical projection is a homeomorphism `Hemi ≃ₜ closedBall (0 : ℂ) 1` carrying `ι` onto the
  unit circle. So `IsometricFilling.ofDiskHomeomorph` discharges `no_boundary_retraction` from
  the Brouwer no-retraction theorem.
* Spherical coordinates `(a, b) ↦ (cos a cos b, sin a cos b, |sin b|)` on `[-π, π]²` give a
  Lipschitz surjection.

Results: `hemisphereFilling : LipschitzParamFilling Hemi` and
`hemisphere_sixteen_pi_sq_div_27`. The true value is `μH[2](Hemi) = 8`.
-/

open InnerProductGeometry Set Metric MeasureTheory
open scoped NNReal

@[expose] public section

noncomputable section

namespace Hemisphere

/-- Euclidean `ℝ³`. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

theorem norm_sq_E3 (x : E3) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]

theorem inner_E3 (x y : E3) : inner ℝ x y = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three]
  ring

theorem eq_one_of_sq {a : ℝ} (ha : 0 ≤ a) (h : a ^ 2 = 1) : a = 1 := by
  nlinarith [sq_nonneg (a - 1)]

/-! ### Chord versus arc on the unit sphere -/

section Chord

variable {x y : E3}

theorem norm_sub_eq_two_mul_sin (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ‖x - y‖ = 2 * Real.sin (angle x y / 2) := by
  have h := norm_sub_sq_eq_norm_sq_add_norm_sq_sub_two_mul_norm_mul_norm_mul_cos_angle x y
  rw [hx, hy] at h
  set θ := angle x y
  have hc : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
    have h2 := Real.cos_sq (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at h2
    have h3 := Real.sin_sq_add_cos_sq (θ / 2)
    linarith
  have hs : 0 ≤ Real.sin (θ / 2) := Real.sin_nonneg_of_nonneg_of_le_pi
    (by linarith [angle_nonneg x y]) (by linarith [angle_le_pi x y, Real.pi_pos])
  have hsq : ‖x - y‖ ^ 2 = (2 * Real.sin (θ / 2)) ^ 2 := by
    rw [sq, h, hc]
    ring
  nlinarith [norm_nonneg (x - y)]

theorem norm_sub_le_angle (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) : ‖x - y‖ ≤ angle x y := by
  rw [norm_sub_eq_two_mul_sin hx hy]
  have := Real.sin_le (by linarith [angle_nonneg x y] : 0 ≤ angle x y / 2)
  linarith

theorem angle_le_mul_norm_sub (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    angle x y ≤ Real.pi / 2 * ‖x - y‖ := by
  rw [norm_sub_eq_two_mul_sin hx hy]
  have hπ := Real.pi_pos
  have h := Real.mul_le_sin (by linarith [angle_nonneg x y] : 0 ≤ angle x y / 2)
    (by linarith [angle_le_pi x y])
  rw [div_mul_eq_mul_div, div_le_iff₀ hπ] at h
  nlinarith

end Chord

/-! ### The hemisphere with the angle metric -/

/-- The closed upper unit hemisphere. -/
def Hemi : Type := {x : E3 // ‖x‖ = 1 ∧ 0 ≤ x 2}

namespace Hemi

theorem val_ne_zero (p : Hemi) : p.1 ≠ 0 := by
  intro h
  have := p.2.1
  rw [h, norm_zero] at this
  exact zero_ne_one this

instance : MetricSpace Hemi where
  dist p q := angle p.1 q.1
  dist_self p := angle_self p.val_ne_zero
  dist_comm p q := angle_comm _ _
  dist_triangle p q r := angle_le_angle_add_angle _ _ _
  eq_of_dist_eq_zero {p q} h := by
    obtain ⟨-, r, hr, hq⟩ := angle_eq_zero_iff.1 h
    have hn := congrArg norm hq
    rw [norm_smul, p.2.1, q.2.1, Real.norm_eq_abs, abs_of_pos hr, mul_one] at hn
    apply Subtype.ext
    rw [hq, ← hn, one_smul]

theorem dist_def (p q : Hemi) : dist p q = angle p.1 q.1 := rfl

theorem dist_val_le (p q : Hemi) : dist p.1 q.1 ≤ dist p q := by
  rw [dist_eq_norm]
  exact norm_sub_le_angle p.2.1 q.2.1

theorem continuous_val : Continuous fun p : Hemi => p.1 :=
  (LipschitzWith.of_dist_le_mul fun p q => by
    rw [NNReal.coe_one, one_mul]
    exact dist_val_le p q).continuous

/-- The hemisphere as a subset of `ℝ³`. -/
def carrier : Set E3 := {x | ‖x‖ = 1 ∧ 0 ≤ x 2}

theorem isCompact_carrier : IsCompact carrier := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · exact (isClosed_eq continuous_norm continuous_const).inter
      (isClosed_le continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous)
  · exact isBounded_closedBall.subset fun x hx => by
      rw [mem_closedBall, dist_zero_right, hx.1]

instance : CompactSpace Hemi := by
  have : CompactSpace carrier := isCompact_iff_compactSpace.1 isCompact_carrier
  let f : carrier → Hemi := fun x => ⟨x.1, x.2⟩
  have hf : Continuous f := by
    refine (LipschitzWith.of_dist_le_mul (K := (Real.pi / 2).toNNReal) fun a b => ?_).continuous
    change angle a.1 b.1 ≤ _ * dist a.1 b.1
    rw [Real.coe_toNNReal _ (by positivity), dist_eq_norm]
    exact angle_le_mul_norm_sub a.2.1 b.2.1
  have hsurj : Function.Surjective f := fun p => ⟨⟨p.1, p.2⟩, rfl⟩
  exact ⟨by rw [← hsurj.range_eq]; exact isCompact_range hf⟩

instance : MeasurableSpace Hemi := borel Hemi

instance : BorelSpace Hemi := ⟨rfl⟩

end Hemi

/-! ### The boundary circle -/

/-- `z ↦ (re z, im z, 0)`. -/
def lift (z : ℂ) : E3 := !₂[z.re, z.im, 0]

theorem norm_lift_circle (z : Circle) : ‖lift z‖ = 1 := by
  refine eq_one_of_sq (norm_nonneg _) ?_
  rw [norm_sq_E3]
  have h := Complex.sq_norm (z : ℂ)
  rw [Circle.norm_coe, Complex.normSq_apply] at h
  simp only [lift]
  simp
  nlinarith

/-- The boundary map `θ ↦ (cos θ, sin θ, 0)`. -/
def ι (θ : Circle2Pi) : Hemi :=
  ⟨lift (AddCircle.toCircle θ), norm_lift_circle _, by simp [lift]⟩

theorem toCircle_coe (t : ℝ) :
    (AddCircle.toCircle (t : Circle2Pi) : ℂ) = Complex.exp (t * Complex.I) := by
  rw [AddCircle.toCircle_apply_mk, div_self Real.two_pi_pos.ne', one_mul, Circle.coe_exp]

theorem inner_ι (θ φ : Circle2Pi) :
    inner ℝ (ι θ).1 (ι φ).1 = (AddCircle.toCircle (θ - φ) : ℂ).re := by
  rw [sub_eq_add_neg, AddCircle.toCircle_add, AddCircle.toCircle_neg, Circle.coe_mul,
    Circle.coe_inv_eq_conj, Complex.mul_re, Complex.conj_re, Complex.conj_im, inner_E3]
  simp [ι, lift]

theorem arccos_cos_eq_abs {u : ℝ} (h : |u| ≤ Real.pi) : Real.arccos (Real.cos u) = |u| := by
  rcases le_total 0 u with hu | hu
  · rw [abs_of_nonneg hu] at h ⊢
    exact Real.arccos_cos hu h
  · rw [abs_of_nonpos hu] at h ⊢
    rw [← Real.cos_neg]
    exact Real.arccos_cos (by linarith) h

theorem dist_ι (θ φ : Circle2Pi) : dist (ι θ) (ι φ) = dist θ φ := by
  obtain ⟨u, ⟨hu1, hu2⟩, hu⟩ := circle2Pi_exists_rep_Ioc (θ - φ)
  have habs : |u| ≤ Real.pi := abs_le.2 ⟨hu1.le, hu2⟩
  rw [dist_eq_norm θ φ, ← hu, circle2Pi_norm_coe_of_abs_le u habs, Hemi.dist_def, angle,
    inner_ι, ← hu, toCircle_coe, Complex.exp_ofReal_mul_I_re, (ι θ).2.1, (ι φ).2.1, mul_one,
    div_one, arccos_cos_eq_abs habs]

theorem isometry_ι : Isometry ι := Isometry.of_dist_eq dist_ι

/-! ### Vertical projection onto the disk -/

/-- `x ↦ x₀ + i x₁`. -/
def projC (p : Hemi) : ℂ := (p.1 0 : ℂ) + (p.1 1 : ℂ) * Complex.I

theorem normSq_projC (p : Hemi) : Complex.normSq (projC p) = 1 - p.1 2 ^ 2 := by
  have h := norm_sq_E3 p.1
  rw [p.2.1] at h
  rw [projC, Complex.normSq_add_mul_I]
  linarith

theorem norm_projC_le (p : Hemi) : ‖projC p‖ ≤ 1 := by
  have h := normSq_projC p
  rw [← Complex.sq_norm] at h
  nlinarith [norm_nonneg (projC p), sq_nonneg (p.1 2)]

/-- Vertical projection `Hemi → closedBall 0 1`. -/
def proj (p : Hemi) : closedBall (0 : ℂ) 1 :=
  ⟨projC p, by rw [mem_closedBall, dist_zero_right]; exact norm_projC_le p⟩

theorem one_sub_sq_nonneg (z : closedBall (0 : ℂ) 1) : 0 ≤ 1 - ‖(z : ℂ)‖ ^ 2 := by
  have h := z.2
  rw [mem_closedBall, dist_zero_right] at h
  nlinarith [norm_nonneg (z : ℂ)]

/-- The inverse of `proj`: `z ↦ (re z, im z, √(1 - |z|²))`. -/
def unproj (z : closedBall (0 : ℂ) 1) : Hemi :=
  ⟨!₂[(z : ℂ).re, (z : ℂ).im, √(1 - ‖(z : ℂ)‖ ^ 2)], by
    refine eq_one_of_sq (norm_nonneg _) ?_
    rw [norm_sq_E3]
    have h := Complex.sq_norm (z : ℂ)
    rw [Complex.normSq_apply] at h
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    rw [Real.sq_sqrt (one_sub_sq_nonneg z)]
    nlinarith, by simp [Real.sqrt_nonneg]⟩

/-- `proj` as an equivalence. -/
def projEquiv : Hemi ≃ closedBall (0 : ℂ) 1 where
  toFun := proj
  invFun := unproj
  left_inv p := by
    have h3 : √(1 - ‖projC p‖ ^ 2) = p.1 2 := by
      rw [Complex.sq_norm, normSq_projC, sub_sub_cancel, Real.sqrt_sq p.2.2]
    apply Subtype.ext
    ext i
    fin_cases i
    · simp [unproj, proj, projC]
    · simp [unproj, proj, projC]
    · simpa [unproj, proj] using h3
  right_inv z := by
    apply Subtype.ext
    apply Complex.ext <;> simp [unproj, proj, projC]

theorem continuous_proj : Continuous proj := by
  refine Continuous.subtype_mk ?_ _
  have h := Hemi.continuous_val
  have h0 : Continuous fun p : Hemi => p.1 0 := (EuclideanSpace.proj (0 : Fin 3)).continuous.comp h
  have h1 : Continuous fun p : Hemi => p.1 1 := (EuclideanSpace.proj (1 : Fin 3)).continuous.comp h
  unfold projC
  fun_prop

/-- `Hemi ≃ₜ closedBall (0 : ℂ) 1`. -/
def projHomeo : Hemi ≃ₜ closedBall (0 : ℂ) 1 :=
  continuous_proj.homeoOfEquivCompactToT2 (f := projEquiv)

theorem projHomeo_ι (θ : Circle2Pi) :
    (projHomeo (ι θ) : ℂ) = AddCircle.toCircle θ := by
  change projC (ι θ) = _
  apply Complex.ext <;> simp [projC, ι, lift]

theorem projHomeo_ι_mem (θ : Circle2Pi) : (projHomeo (ι θ) : ℂ) ∈ sphere (0 : ℂ) 1 := by
  rw [projHomeo_ι, mem_sphere_zero_iff_norm, Circle.norm_coe]

theorem projHomeo_ι_onto (z : ℂ) (hz : z ∈ sphere (0 : ℂ) 1) :
    ∃ θ : Circle2Pi, (projHomeo (ι θ) : ℂ) = z := by
  rw [mem_sphere_zero_iff_norm] at hz
  refine ⟨(Complex.arg z : Circle2Pi), ?_⟩
  rw [projHomeo_ι, toCircle_coe]
  have h := Complex.norm_mul_exp_arg_mul_I z
  rw [hz, Complex.ofReal_one, one_mul] at h
  exact h

/-- The hemisphere is an isometric filling of `Circle2Pi`. -/
def hemiIsometricFilling : IsometricFilling Hemi :=
  IsometricFilling.ofDiskHomeomorph ι isometry_ι projHomeo projHomeo_ι_mem projHomeo_ι_onto

/-! ### Spherical coordinates -/

/-- `(a, b) ↦ (cos a cos b, sin a cos b, |sin b|)`. -/
def sph (u : Fin 2 → ℝ) : E3 :=
  !₂[Real.cos (u 0) * Real.cos (u 1), Real.sin (u 0) * Real.cos (u 1), |Real.sin (u 1)|]

theorem norm_sph (u : Fin 2 → ℝ) : ‖sph u‖ = 1 := by
  refine eq_one_of_sq (norm_nonneg _) ?_
  rw [norm_sq_E3]
  simp only [sph, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  rw [sq_abs]
  have h0 := Real.sin_sq_add_cos_sq (u 0)
  have h1 := Real.sin_sq_add_cos_sq (u 1)
  have e : (Real.cos (u 0) * Real.cos (u 1)) ^ 2 + (Real.sin (u 0) * Real.cos (u 1)) ^ 2 +
      Real.sin (u 1) ^ 2 =
      Real.cos (u 1) ^ 2 * (Real.sin (u 0) ^ 2 + Real.cos (u 0) ^ 2) + Real.sin (u 1) ^ 2 := by
    ring
  rw [e, h0, mul_one, add_comm, h1]

/-- The spherical-coordinate parametrization. -/
def param (u : Fin 2 → ℝ) : Hemi :=
  ⟨sph u, norm_sph u, by simp [sph]⟩

theorem norm_le_sum_abs (w : E3) : ‖w‖ ≤ |w 0| + |w 1| + |w 2| := by
  have h := norm_sq_E3 w
  have hb : 0 ≤ |w 0| + |w 1| + |w 2| := by positivity
  have h2 : ‖w‖ ^ 2 ≤ (|w 0| + |w 1| + |w 2|) ^ 2 := by
    rw [h]
    nlinarith [sq_abs (w 0), sq_abs (w 1), sq_abs (w 2),
      mul_nonneg (abs_nonneg (w 0)) (abs_nonneg (w 1)),
      mul_nonneg (abs_nonneg (w 0)) (abs_nonneg (w 2)),
      mul_nonneg (abs_nonneg (w 1)) (abs_nonneg (w 2))]
  nlinarith [norm_nonneg w]

theorem abs_mul_sub_mul_le {f₁ f₂ g₁ g₂ α β : ℝ} (h₁ : |f₁ - f₂| ≤ α) (h₂ : |g₁ - g₂| ≤ β)
    (hf : |f₂| ≤ 1) (hg : |g₁| ≤ 1) : |f₁ * g₁ - f₂ * g₂| ≤ α + β := by
  have e : f₁ * g₁ - f₂ * g₂ = (f₁ - f₂) * g₁ + f₂ * (g₁ - g₂) := by ring
  rw [e]
  calc |(f₁ - f₂) * g₁ + f₂ * (g₁ - g₂)|
      ≤ |(f₁ - f₂) * g₁| + |f₂ * (g₁ - g₂)| := abs_add_le _ _
    _ = |f₁ - f₂| * |g₁| + |f₂| * |g₁ - g₂| := by rw [abs_mul, abs_mul]
    _ ≤ α * 1 + 1 * β := by
        gcongr
        · exact (abs_nonneg _).trans h₁
    _ = α + β := by ring

theorem abs_coord_sub_le (u v : Fin 2 → ℝ) (i : Fin 2) : |u i - v i| ≤ dist u v := by
  rw [dist_eq_norm]
  have h := norm_le_pi_norm (u - v) i
  rwa [Pi.sub_apply, Real.norm_eq_abs] at h

theorem norm_sph_sub_le (u v : Fin 2 → ℝ) : ‖sph u - sph v‖ ≤ 5 * dist u v := by
  have ha := abs_coord_sub_le u v 0
  have hb := abs_coord_sub_le u v 1
  have h0 : |Real.cos (u 0) * Real.cos (u 1) - Real.cos (v 0) * Real.cos (v 1)| ≤
      dist u v + dist u v :=
    abs_mul_sub_mul_le ((Real.abs_cos_sub_cos_le _ _).trans ha)
      ((Real.abs_cos_sub_cos_le _ _).trans hb) (Real.abs_cos_le_one _) (Real.abs_cos_le_one _)
  have h1 : |Real.sin (u 0) * Real.cos (u 1) - Real.sin (v 0) * Real.cos (v 1)| ≤
      dist u v + dist u v :=
    abs_mul_sub_mul_le ((Real.abs_sin_sub_sin_le _ _).trans ha)
      ((Real.abs_cos_sub_cos_le _ _).trans hb) (Real.abs_sin_le_one _) (Real.abs_cos_le_one _)
  have h2 : |(|Real.sin (u 1)| - |Real.sin (v 1)|)| ≤ dist u v :=
    (abs_abs_sub_abs_le_abs_sub _ _).trans ((Real.abs_sin_sub_sin_le _ _).trans hb)
  refine (norm_le_sum_abs _).trans ?_
  simp only [sph, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  linarith

theorem lipschitzWith_param : LipschitzWith (5 * Real.pi / 2).toNNReal param := by
  refine LipschitzWith.of_dist_le_mul fun u v => ?_
  rw [Real.coe_toNNReal _ (by positivity), Hemi.dist_def]
  have h := angle_le_mul_norm_sub (norm_sph u) (norm_sph v)
  have h' := norm_sph_sub_le u v
  have hπ := Real.pi_pos
  change angle (sph u) (sph v) ≤ _
  nlinarith

/-- The parameter domain `[-π, π]²`. -/
def dom : Set (Fin 2 → ℝ) := Set.pi univ fun _ => Icc (-Real.pi) Real.pi

theorem isCompact_dom : IsCompact dom := isCompact_univ_pi fun _ => isCompact_Icc

theorem param_surj : param '' dom = univ := by
  refine eq_univ_of_forall fun p => ?_
  have hn := norm_sq_E3 p.1
  rw [p.2.1] at hn
  have hz2 := p.2.2
  set z : ℂ := (p.1 0 : ℂ) + (p.1 1 : ℂ) * Complex.I with hz
  have hzn : ‖z‖ ^ 2 = 1 - p.1 2 ^ 2 := by
    rw [Complex.sq_norm, hz, Complex.normSq_add_mul_I]
    linarith
  have hx2 : p.1 2 ≤ 1 := by nlinarith [sq_nonneg (p.1 0), sq_nonneg (p.1 1)]
  have hcos : Real.cos (Real.arcsin (p.1 2)) = ‖z‖ := by
    rw [Real.cos_arcsin, ← hzn, Real.sqrt_sq (norm_nonneg _)]
  have hsin : Real.sin (Real.arcsin (p.1 2)) = p.1 2 :=
    Real.sin_arcsin (by linarith) hx2
  refine ⟨![Complex.arg z, Real.arcsin (p.1 2)], ?_, ?_⟩
  · intro i _
    have hπ := Real.pi_pos
    fin_cases i
    · exact ⟨(Complex.neg_pi_lt_arg z).le, Complex.arg_le_pi z⟩
    · change Real.arcsin (p.1 2) ∈ Icc (-Real.pi) Real.pi
      exact ⟨by linarith [Real.neg_pi_div_two_le_arcsin (p.1 2)],
        by linarith [Real.arcsin_le_pi_div_two (p.1 2)]⟩
  · apply Subtype.ext
    have hre := Complex.norm_mul_cos_arg z
    have him := Complex.norm_mul_sin_arg z
    rw [hz] at hre him
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.ofReal_im, Complex.I_im, Complex.add_im, Complex.mul_im] at hre him
    ext i
    fin_cases i
    · simp only [param, sph]
      simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Fin.zero_eta]
      rw [hcos]
      linarith
    · simp only [param, sph]
      simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Fin.mk_one]
      rw [hcos]
      linarith
    · simp only [param, sph]
      simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Fin.reduceFinMk, Matrix.cons_val]
      rw [hsin, abs_of_nonneg hz2]

/-- **The round hemisphere is a Lipschitz-parametrized isometric filling.** -/
def hemisphereFilling : LipschitzParamFilling Hemi where
  toIsometricFilling := hemiIsometricFilling
  param_dom := dom
  isCompact_param_dom := isCompact_dom
  param := param
  lipschitz_param := ⟨_, lipschitzWith_param.lipschitzOnWith⟩
  param_surj := param_surj

theorem nonempty_lipschitzParamFilling : Nonempty (LipschitzParamFilling Hemi) :=
  ⟨hemisphereFilling⟩

/-- The `16π²/27` bound applied to the hemisphere (whose true value is `μH[2] = 8`). -/
theorem hemisphere_sixteen_pi_sq_div_27 :
    ENNReal.ofReal (16 * Real.pi ^ 2 / 27) ≤
      Measure.hausdorffMeasure 2 (univ : Set Hemi) :=
  gromov_lipschitz_sixteen_pi_sq_div_27 hemisphereFilling

end Hemisphere
