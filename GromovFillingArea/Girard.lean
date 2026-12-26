/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.CatOneFilling
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.MeasureTheory.Measure.Hausdorff

/-!
# Girard's theorem: the area of a spherical triangle is its angle excess

`sph` is two-dimensional Hausdorff measure `μH[2]` on the unit sphere of `ℝ³`. No integral is
computed. The measure is invariant under isometries, so the measure of a lune is additive in its
angle, hence proportional to it (`sph_lune`). A triangle is an intersection of three hemispheres;
counting lunes gives (`girard`)

  sph(triangle) = sph(sphere) / (4 π) * (sum of the angles - π).

With Mathlib's normalization the sphere has measure at least `16` (`sixteen_le_sph`), which stands
for area `4 π`.
-/

@[expose] public section

open Real Set MeasureTheory InnerProductGeometry
open scoped ENNReal NNReal

namespace GromovFillingArea.Girard

open CatOneFilling
open Hemisphere (E3 norm_sq_E3)

/-- Hausdorff measure on the unit sphere. -/
noncomputable def sph : Measure E3 := (μH[2] : Measure E3).restrict (Metric.sphere 0 1)

/-! ### The measure is finite, and great circles are null sets -/

theorem dist_polar_le_add (a b θ φ : ℝ) :
    dist (polar a θ) (polar b φ) ≤ |a - b| + |θ - φ| := by
  refine (dist_triangle _ (polar b θ) _).trans (add_le_add ?_ ?_)
  · refine dist_polar_le (abs_nonneg _) ?_
    rw [cos_abs, sub_self, cos_zero, cos_sub]; linarith
  · refine dist_polar_le (abs_nonneg _) ?_
    rw [cos_abs]
    nlinarith [sin_sq_add_cos_sq b, cos_le_one (θ - φ), sq_nonneg (cos b)]

theorem lipschitz_polar : LipschitzWith 2 fun q : ℝ × ℝ => polar q.1 q.2 := by
  refine LipschitzWith.of_dist_le_mul fun q q' => ?_
  have h1 := dist_polar_le_add q.1 q'.1 q.2 q'.2
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  have h2 := le_max_left |q.1 - q'.1| |q.2 - q'.2|
  have h3 := le_max_right |q.1 - q'.1| |q.2 - q'.2|
  push_cast
  linarith

theorem exists_polar {p : E3} (hp : ‖p‖ = 1) :
    ∃ θ ∈ Icc (-π) π, p = polar (arccos (p 0)) θ := by
  have h := norm_sq_E3 p
  rw [hp] at h
  set z : ℂ := ⟨p 1, p 2⟩ with hz
  have h0 : |p 0| ≤ 1 := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg (p 1), sq_nonneg (p 2)]
  have hn : ‖z‖ = sin (arccos (p 0)) := by
    rw [sin_arccos, Complex.norm_def, Complex.normSq_mk]; congr 1; linarith
  refine ⟨z.arg, ⟨(Complex.neg_pi_lt_arg z).le, Complex.arg_le_pi z⟩, ?_⟩
  have h1 := Complex.norm_mul_cos_arg z
  have h2 := Complex.norm_mul_sin_arg z
  ext i
  fin_cases i
  · simp [polar, cos_arccos (abs_le.1 h0).1 (abs_le.1 h0).2]
  · change p 1 = sin (arccos (p 0)) * cos z.arg
    rw [← hn, h1]
  · change p 2 = sin (arccos (p 0)) * sin z.arg
    rw [← hn, h2]

instance : IsFiniteMeasure sph := by
  refine ⟨?_⟩
  rw [sph, Measure.restrict_apply_univ]
  have hsub : Metric.sphere (0 : E3) 1 ⊆
      (fun q : ℝ × ℝ => polar q.1 q.2) '' (Icc 0 π ×ˢ Icc (-π) π) := by
    intro p hp
    obtain ⟨θ, hθ, h⟩ := exists_polar (mem_sphere_zero_iff_norm.1 hp)
    exact ⟨(arccos (p 0), θ), ⟨⟨arccos_nonneg _, arccos_le_pi _⟩, hθ⟩, h.symm⟩
  refine (measure_mono hsub).trans_lt
    ((lipschitz_polar.hausdorffMeasure_image_le (by norm_num) _).trans_lt ?_)
  rw [hausdorffMeasure_prod_real]
  exact ENNReal.mul_lt_top (by simp) (isCompact_Icc.prod isCompact_Icc).measure_lt_top

/-- An orthonormal pair can be moved to the first two coordinate vectors. -/
theorem exists_isometry {a b : E3} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : inner ℝ a b = 0) :
    ∃ R : E3 ≃ₗᵢ[ℝ] E3, ∀ p, (R p) 0 = inner ℝ a p ∧ (R p) 1 = inner ℝ b p := by
  have hv : Orthonormal ℝ (({0, 1} : Set (Fin 3)).domRestrict ![a, b, 0]) := by
    constructor
    · rintro ⟨i, rfl | rfl⟩
      · exact ha
      · exact hb
    · rintro ⟨i, rfl | rfl⟩ ⟨j, rfl | rfl⟩ hij
      · exact absurd rfl hij
      · exact hab
      · exact (real_inner_comm _ _).trans hab
      · exact absurd rfl hij
  obtain ⟨B, hB⟩ := hv.exists_orthonormalBasis_extension_of_card_eq (by simp)
  refine ⟨B.repr, fun p => ⟨?_, ?_⟩⟩
  · rw [B.repr_apply_apply, hB 0 (by simp)]; rfl
  · rw [B.repr_apply_apply, hB 1 (by simp)]; rfl

theorem sph_preimage (R : E3 ≃ₗᵢ[ℝ] E3) (s : Set E3) : sph (R ⁻¹' s) = sph s := by
  have hS : MeasurableSet (Metric.sphere (0 : E3) 1) := Metric.isClosed_sphere.measurableSet
  rw [sph, Measure.restrict_apply' hS, Measure.restrict_apply' hS,
    ← R.toIsometryEquiv.hausdorffMeasure_preimage 2 (s ∩ Metric.sphere 0 1)]
  congr 1
  ext p
  simp

/-- Every unit vector has a unit vector orthogonal to it. -/
theorem exists_unit_orthogonal {a : E3} (ha : ‖a‖ = 1) : ∃ b : E3, ‖b‖ = 1 ∧ inner ℝ a b = 0 := by
  have hv : Orthonormal ℝ (({0} : Set (Fin 3)).domRestrict ![a, 0, 0]) := by
    constructor
    · rintro ⟨i, rfl⟩; exact ha
    · rintro ⟨i, rfl⟩ ⟨j, rfl⟩ hij; exact absurd rfl hij
  obtain ⟨B, hB⟩ := hv.exists_orthonormalBasis_extension_of_card_eq (by simp)
  refine ⟨B 1, B.norm_eq_one 1, ?_⟩
  have h0 : B 0 = a := hB 0 rfl
  rw [← h0]; exact B.inner_eq_zero (by decide)

/-- Great circles are null sets. -/
theorem sph_circle {u : E3} (hu : u ≠ 0) : sph {p | inner ℝ u p = 0} = 0 := by
  set a := ‖u‖⁻¹ • u with ha
  have hn : ‖u‖ ≠ 0 := norm_ne_zero_iff.2 hu
  have ha1 : ‖a‖ = 1 := by rw [ha, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
  obtain ⟨b, hb, hab⟩ := exists_unit_orthogonal ha1
  obtain ⟨R, hR⟩ := exists_isometry ha1 hb hab
  have hset : {p | inner ℝ u p = 0} = R ⁻¹' {p : E3 | p 0 = 0} := by
    ext p
    simp only [mem_ofPred_eq, mem_preimage, (hR p).1, ha, inner_smul_left]
    simp [hn]
  rw [hset, sph_preimage, sph, Measure.restrict_apply' Metric.isClosed_sphere.measurableSet]
  have hsub : {p : E3 | p 0 = 0} ∩ Metric.sphere 0 1 ⊆
      (fun θ => polar (π / 2) θ) '' Icc (-π) π := by
    rintro p ⟨h0, hp⟩
    obtain ⟨θ, hθ, h⟩ := exists_polar (mem_sphere_zero_iff_norm.1 hp)
    rw [show p 0 = 0 from h0, arccos_zero] at h
    exact ⟨θ, hθ, h.symm⟩
  have hL : LipschitzWith 1 fun θ => polar (π / 2) θ :=
    LipschitzWith.of_dist_le_mul fun θ φ => by
      have := dist_polar_le_add (π / 2) (π / 2) θ φ
      rw [Real.dist_eq]; simpa using this
  have h0 : μH[2] (Icc (-π) π) = 0 := by
    refine (Measure.hausdorffMeasure_zero_or_top (one_lt_two : (1 : ℝ) < 2) _).resolve_right ?_
    rw [hausdorffMeasure_real]; exact isCompact_Icc.measure_lt_top.ne
  refine measure_mono_null hsub (nonpos_iff_eq_zero.1 ?_)
  refine (hL.hausdorffMeasure_image_le (by norm_num) _).trans ?_
  rw [h0, mul_zero]

/-! ### Lunes -/

/-- The points `p` with `⟨a, p⟩ > 0` and `⟨cos β a + sin β b, p⟩ < 0` for the first two coordinate
vectors `a, b`: a lune of angle `β`. -/
def lune (β : ℝ) : Set E3 := {p | 0 < p 0 ∧ cos β * p 0 + sin β * p 1 < 0}

theorem measurableSet_pos (u : E3) : MeasurableSet {p : E3 | 0 < inner ℝ u p} :=
  (isOpen_lt continuous_const (by fun_prop)).measurableSet

theorem measurableSet_neg (u : E3) : MeasurableSet {p : E3 | inner ℝ u p < 0} :=
  (isOpen_lt (by fun_prop) continuous_const).measurableSet

/-- Removing a great circle: the measure of a set splits along it. -/
theorem split {u : E3} (hu : u ≠ 0) (s : Set E3) :
    sph.real s = sph.real (s ∩ {p | 0 < inner ℝ u p}) + sph.real (s ∩ {p | inner ℝ u p < 0}) := by
  rw [← measureReal_inter_add_sdiff (s := s) (measurableSet_pos u)]
  congr 1
  refine measureReal_congr ?_
  have h0 : ∀ᵐ p ∂sph, inner ℝ u p ≠ 0 := by
    rw [ae_iff]; simpa using sph_circle hu
  filter_upwards [h0] with p hp
  refine ⟨fun h => ⟨h.1, lt_of_le_of_ne (not_lt.1 h.2) hp⟩,
    fun h => ⟨h.1, fun h' => by
      have h1 : 0 < inner ℝ u p := h'
      have h2 : inner ℝ u p < 0 := h.2
      linarith⟩⟩

theorem sph_real_pair {a b : E3} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : inner ℝ a b = 0) (β : ℝ) :
    sph.real {p | 0 < inner ℝ a p ∧ inner ℝ (cos β • a + sin β • b) p < 0} =
      sph.real (lune β) := by
  obtain ⟨R, hR⟩ := exists_isometry ha hb hab
  rw [Measure.real, Measure.real, ← sph_preimage R (lune β)]
  congr 2
  ext p
  simp only [lune, mem_ofPred_eq, mem_preimage, (hR p).1, (hR p).2, inner_add_left,
    inner_smul_left, conj_trivial]

/-- The coordinate vectors. -/
noncomputable def e₀ : E3 := EuclideanSpace.single 0 1

/-- The second coordinate vector. -/
noncomputable def e₁ : E3 := EuclideanSpace.single 1 1

theorem inner_e₀ (p : E3) : inner ℝ e₀ p = p 0 := by simp [e₀, EuclideanSpace.inner_single_left]

theorem inner_e₁ (p : E3) : inner ℝ e₁ p = p 1 := by simp [e₁, EuclideanSpace.inner_single_left]

theorem lune_add {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (h : α + β ≤ π) :
    sph.real (lune (α + β)) = sph.real (lune α) + sph.real (lune β) := by
  have n0 : ‖e₀‖ = 1 := by simp [e₀]
  have n1 : ‖e₁‖ = 1 := by simp [e₁]
  have o01 : inner ℝ e₀ e₁ = 0 := by rw [inner_e₀]; simp [e₁]
  have o10 : inner ℝ e₁ e₀ = 0 := by rw [inner_e₁]; simp [e₀]
  have s00 : inner ℝ e₀ e₀ = 1 := by rw [real_inner_self_eq_norm_sq, n0]; norm_num
  have s11 : inner ℝ e₁ e₁ = 1 := by rw [real_inner_self_eq_norm_sq, n1]; norm_num
  set a := cos α • e₀ + sin α • e₁ with ha
  set b := (-sin α) • e₀ + cos α • e₁ with hb
  have naa : inner ℝ a a = 1 := by
    simp only [ha, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, s00, s11,
      o01, o10, conj_trivial]
    linear_combination sin_sq_add_cos_sq α
  have nbb : inner ℝ b b = 1 := by
    simp only [hb, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, s00, s11,
      o01, o10, conj_trivial]
    linear_combination sin_sq_add_cos_sq α
  have nab : inner ℝ a b = 0 := by
    simp only [ha, hb, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, s00,
      s11, o01, o10, conj_trivial]
    ring
  have na : ‖a‖ = 1 := by
    rw [real_inner_self_eq_norm_sq] at naa
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 (by rw [naa]; norm_num)
  have nb : ‖b‖ = 1 := by
    rw [real_inner_self_eq_norm_sq] at nbb
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 (by rw [nbb]; norm_num)
  have ha0 : a ≠ 0 := fun h0 => by rw [h0, norm_zero] at na; exact zero_ne_one na
  have ia : ∀ p : E3, inner ℝ a p = cos α * p 0 + sin α * p 1 := fun p => by
    simp only [ha, inner_add_left, inner_smul_left, inner_e₀, inner_e₁, conj_trivial]
  have ib : ∀ p : E3, inner ℝ b p = -sin α * p 0 + cos α * p 1 := fun p => by
    simp only [hb, inner_add_left, inner_smul_left, inner_e₀, inner_e₁, conj_trivial]
  have sα := sin_pos_of_pos_of_lt_pi hα (by linarith)
  have sβ := sin_pos_of_pos_of_lt_pi hβ (by linarith)
  have sαβ := sin_nonneg_of_nonneg_of_le_pi (by linarith : 0 ≤ α + β) h
  -- the middle half plane separates the two outer ones
  have rel : ∀ p : E3, sin (α + β) * (cos α * p 0 + sin α * p 1) =
      sin β * p 0 + sin α * (cos (α + β) * p 0 + sin (α + β) * p 1) := fun p => by
    rw [sin_add, cos_add]
    linear_combination (sin β * p 0) * sin_sq_add_cos_sq α
  rw [split ha0 (lune (α + β)), add_comm, ← sph_real_pair na nb nab β]
  congr 2
  · ext p
    simp only [lune, mem_inter_iff, mem_ofPred_eq, ia]
    refine ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, ?_⟩, h.2⟩⟩
    have k1 := mul_pos sβ h.1
    have k2 := mul_nonneg sαβ (neg_nonneg.2 h.2.le)
    exact neg_of_mul_neg_right (by linarith [rel p] :
      sin α * (cos (α + β) * p 0 + sin (α + β) * p 1) < 0) sα.le
  · ext p
    have e : inner ℝ (cos β • a + sin β • b) p = cos (α + β) * p 0 + sin (α + β) * p 1 := by
      rw [inner_add_left, inner_smul_left, inner_smul_left, ia, ib, cos_add, sin_add]
      simp only [conj_trivial]; ring
    simp only [lune, mem_inter_iff, mem_ofPred_eq, e]
    rw [ia]
    refine ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨?_, h.2⟩, h.1⟩⟩
    have k1 := mul_nonneg sαβ h.1.le
    have k2 := mul_pos sα (neg_pos.2 h.2)
    exact pos_of_mul_pos_right (by linarith [rel p] : 0 < sin β * p 0) sβ.le

/-- A nonnegative additive function on `[0, L]` is linear. -/
theorem linear_of_additive {f : ℝ → ℝ} {L : ℝ} (hL : 0 < L) (h0 : f 0 = 0) (hf : ∀ x, 0 ≤ f x)
    (hadd : ∀ x y, 0 < x → 0 < y → x + y ≤ L → f (x + y) = f x + f y) {x : ℝ}
    (hx : x ∈ Icc 0 L) : f x = x / L * f L := by
  have hmono : ∀ x y, 0 ≤ x → x ≤ y → y ≤ L → f x ≤ f y := by
    intro x y hx hxy hy
    rcases hx.eq_or_lt with rfl | hx
    · rw [h0]; exact hf y
    rcases hxy.eq_or_lt with rfl | hxy
    · exact le_rfl
    have := hadd x (y - x) hx (by linarith) (by linarith)
    rw [add_sub_cancel] at this
    linarith [hf (y - x)]
  have hmul : ∀ (d : ℝ), 0 < d → ∀ k : ℕ, k * d ≤ L → f (k * d) = k * f d := by
    intro d hd k
    induction k with
    | zero => intro _; simp [h0]
    | succ k ih =>
      intro hk
      push_cast at hk ⊢
      rcases Nat.eq_zero_or_pos k with rfl | hk0
      · simp
      have hkd : 0 < (k : ℝ) * d := mul_pos (by exact_mod_cast hk0) hd
      rw [add_mul, one_mul, hadd _ _ hkd hd (by linarith), ih (by linarith)]
      ring
  have hbound : ∀ n : ℕ, 0 < n → |f x - x / L * f L| ≤ f L / n := by
    intro n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    set d := L / n with hd
    have hd0 : 0 < d := div_pos hL hn'
    have hnd : n * d = L := by rw [hd]; field_simp
    have hfd : f d = f L / n := by
      have := hmul d hd0 n hnd.le
      rw [hnd] at this; rw [this]; field_simp
    set k := ⌊x / d⌋₊ with hk
    have hxd : 0 ≤ x / d := div_nonneg hx.1 hd0.le
    have k1 : k * d ≤ x := (le_div_iff₀ hd0).1 (Nat.floor_le hxd)
    have k2 : x < (k + 1) * d := (div_lt_iff₀ hd0).1 (Nat.lt_floor_add_one _)
    have l1 : k * f d ≤ f x := by
      rw [← hmul d hd0 k (k1.trans hx.2)]; exact hmono _ _ (by positivity) k1 hx.2
    have l2 : f x ≤ (k + 1) * f d := by
      rcases le_or_gt ((k + 1) * d) L with h | h
      · have := hmul d hd0 (k + 1) (by push_cast; exact h)
        push_cast at this
        rw [← this]; exact hmono _ _ hx.1 k2.le h
      · have h3 : (n : ℝ) < k + 1 := by
          rw [← hnd] at h; exact lt_of_mul_lt_mul_right h hd0.le
        have h4 := hmono x L hx.1 hx.2 le_rfl
        have h5 := hf d
        have : f L = n * f d := by rw [hfd]; field_simp
        nlinarith
    have e : x / L * f L = x / d * f d := by rw [hfd, hd]; field_simp
    have m1 : (k : ℝ) ≤ x / d := Nat.floor_le hxd
    have m2 : x / d < k + 1 := Nat.lt_floor_add_one _
    have h5 := hf d
    rw [← hfd, e, abs_le]
    constructor <;> nlinarith
  by_contra hne
  have hpos : 0 < |f x - x / L * f L| := abs_pos.2 (sub_ne_zero.2 hne)
  obtain ⟨n, hn⟩ := exists_nat_gt (f L / |f x - x / L * f L|)
  have hn0 : (0 : ℝ) < n := (div_nonneg (hf L) hpos.le).trans_lt hn
  have h1 := hbound n (by exact_mod_cast hn0)
  rw [div_lt_iff₀ hpos] at hn
  rw [le_div_iff₀ hn0] at h1
  linarith

theorem sph_neg (s : Set E3) : sph.real {p | -p ∈ s} = sph.real s := by
  rw [Measure.real, Measure.real, ← sph_preimage (LinearIsometryEquiv.neg ℝ) s]
  rfl

theorem lune_pi : sph.real (lune π) = sph.real univ / 2 := by
  have h0 : e₀ ≠ 0 := by simp [e₀]
  have h1 := split h0 univ
  simp only [univ_inter, inner_e₀] at h1
  have h2 := sph_neg {p : E3 | 0 < p 0}
  have h3 : {p : E3 | -p ∈ {p : E3 | 0 < p 0}} = {p : E3 | p 0 < 0} := by ext p; simp
  have h4 : lune π = {p : E3 | 0 < p 0} := by ext p; simp [lune]
  rw [h3] at h2
  rw [h4, h1, h2]; ring

/-- The measure of a lune is proportional to its angle. -/
theorem sph_lune {β : ℝ} (hβ : β ∈ Icc 0 π) :
    sph.real (lune β) = β * (sph.real univ / (2 * π)) := by
  have h0 : lune 0 = ∅ := by
    ext p; simp only [lune, cos_zero, sin_zero, mem_ofPred_eq, mem_empty_iff_false, iff_false]
    rintro ⟨h1, h2⟩; linarith
  rw [linear_of_additive (f := fun β => sph.real (lune β)) pi_pos (by simp [h0])
    (fun _ => measureReal_nonneg) (fun x y hx hy h => lune_add hx hy h) hβ, lune_pi]
  have := pi_pos.ne'
  field_simp

/-- Two half spaces with normals at angle `α`. -/
theorem sph_pos_neg {u v : E3} (hu : u ≠ 0) (hv : v ≠ 0) :
    sph.real {p | 0 < inner ℝ u p ∧ inner ℝ v p < 0} =
      angle u v * (sph.real univ / (2 * π)) := by
  have nu : 0 < ‖u‖ := norm_pos_iff.2 hu
  have nv : 0 < ‖v‖ := norm_pos_iff.2 hv
  set a := ‖u‖⁻¹ • u with ha
  have ha1 : ‖a‖ = 1 := by rw [ha, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ nu.ne']
  have hua : u = ‖u‖ • a := by rw [ha, smul_smul, mul_inv_cancel₀ nu.ne', one_smul]
  clear_value a
  set α := angle u v with hα
  have haa : inner ℝ a a = 1 := by rw [real_inner_self_eq_norm_sq, ha1]; norm_num
  have hav : inner ℝ a v = ‖v‖ * cos α := by
    rw [ha, inner_smul_left, conj_trivial, ← cos_angle_mul_norm_mul_norm u v, hα]
    field_simp
  -- a unit vector `b` orthogonal to `a` in the plane of `u` and `v`
  obtain ⟨b, hb, hab, hvb⟩ : ∃ b : E3, ‖b‖ = 1 ∧ inner ℝ a b = 0 ∧
      v = ‖v‖ • (cos α • a + sin α • b) := by
    set w := v - (‖v‖ * cos α) • a with hw
    have haw : inner ℝ a w = 0 := by
      rw [hw, inner_sub_right, inner_smul_right, haa, hav]; ring
    have hnw : ‖w‖ = ‖v‖ * sin α := by
      have h1 : ‖w‖ ^ 2 = (‖v‖ * sin α) ^ 2 := by
        rw [hw, norm_sub_sq_real, inner_smul_right, real_inner_comm, hav, norm_smul, ha1,
          Real.norm_eq_abs, mul_one, sq_abs]
        linear_combination (-‖v‖ ^ 2) * sin_sq_add_cos_sq α
      exact (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg nv.le (sin_angle_nonneg u v))).1 h1
    rcases eq_or_ne w 0 with h0 | h0
    · obtain ⟨b, hb, hab⟩ := exists_unit_orthogonal ha1
      refine ⟨b, hb, hab, ?_⟩
      rw [h0, norm_zero] at hnw
      have hs : sin α = 0 := (mul_eq_zero.1 hnw.symm).resolve_left nv.ne'
      rw [hs, zero_smul, add_zero, smul_smul]
      exact sub_eq_zero.1 h0
    · have nw : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 h0
      refine ⟨‖w‖⁻¹ • w, by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ nw],
        by rw [inner_smul_right, haw, mul_zero], ?_⟩
      rw [smul_add, smul_smul, smul_smul, ← hnw, smul_inv_smul₀ nw, hw]
      abel
  have hset : {p | 0 < inner ℝ u p ∧ inner ℝ v p < 0} =
      {p | 0 < inner ℝ a p ∧ inner ℝ (cos α • a + sin α • b) p < 0} := by
    ext p
    have h1 : inner ℝ u p = ‖u‖ * inner ℝ a p := by
      conv_lhs => rw [hua]
      rw [inner_smul_left, conj_trivial]
    have h2 : inner ℝ v p = ‖v‖ * inner ℝ (cos α • a + sin α • b) p := by
      conv_lhs => rw [hvb]
      rw [inner_smul_left, conj_trivial]
    have h3 : ∀ t : ℝ, ‖v‖ * t < 0 ↔ t < 0 := fun t =>
      ⟨fun h => lt_of_not_ge fun hc => absurd h (not_lt.2 (mul_nonneg nv.le hc)),
        fun h => mul_neg_of_pos_of_neg nv h⟩
    simp only [mem_ofPred_eq, h1, h2, mul_pos_iff_of_pos_left nu, h3]
  rw [hset, sph_real_pair ha1 hb hab, sph_lune ⟨angle_nonneg _ _, angle_le_pi _ _⟩]

/-- **Girard's theorem** for the intersection of three hemispheres with inner normals `u, v, w`.
Its angles are `π - ∠(u, v)`, and so on. -/
theorem girard_normals {u v w : E3} (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0) :
    sph.real {p | 0 < inner ℝ u p ∧ 0 < inner ℝ v p ∧ 0 < inner ℝ w p} =
      sph.real univ / (4 * π) *
        ((π - angle u v) + (π - angle v w) + (π - angle u w) - π) := by
  have h1 := split hw {p | 0 < inner ℝ u p ∧ 0 < inner ℝ v p}
  have h2 := split hv {p | 0 < inner ℝ u p ∧ inner ℝ w p < 0}
  have h3 := split hu {p | inner ℝ v p < 0 ∧ inner ℝ w p < 0}
  have m1 := sph_pos_neg hu (neg_ne_zero.2 hv)
  have m2 := sph_pos_neg hu hw
  have m3 := sph_pos_neg (neg_ne_zero.2 hv) hw
  simp only [angle_neg_right, angle_neg_left, inner_neg_left, neg_lt_zero, neg_pos] at m1 m2 m3
  have a1 := sph_neg {p | 0 < inner ℝ u p ∧ 0 < inner ℝ v p ∧ 0 < inner ℝ w p}
  simp only [mem_ofPred_eq, inner_neg_right, neg_pos] at a1
  have s1 : {p | 0 < inner ℝ u p ∧ 0 < inner ℝ v p} ∩ {p | 0 < inner ℝ w p} =
      {p | 0 < inner ℝ u p ∧ 0 < inner ℝ v p ∧ 0 < inner ℝ w p} := by ext p; simp [and_assoc]
  have s2 : {p | 0 < inner ℝ u p ∧ 0 < inner ℝ v p} ∩ {p | inner ℝ w p < 0} =
      {p | 0 < inner ℝ u p ∧ inner ℝ w p < 0} ∩ {p | 0 < inner ℝ v p} := by
    ext p; simp only [mem_inter_iff, mem_ofPred_eq]; tauto
  have s3 : {p | 0 < inner ℝ u p ∧ inner ℝ w p < 0} ∩ {p | inner ℝ v p < 0} =
      {p | inner ℝ v p < 0 ∧ inner ℝ w p < 0} ∩ {p | 0 < inner ℝ u p} := by
    ext p; simp only [mem_inter_iff, mem_ofPred_eq]; tauto
  have s4 : {p | inner ℝ v p < 0 ∧ inner ℝ w p < 0} ∩ {p | inner ℝ u p < 0} =
      {p | inner ℝ u p < 0 ∧ inner ℝ v p < 0 ∧ inner ℝ w p < 0} := by
    ext p; simp only [mem_inter_iff, mem_ofPred_eq]; tauto
  rw [s1, s2] at h1
  rw [s3] at h2
  rw [s4] at h3
  have key : 2 * sph.real {p | 0 < inner ℝ u p ∧ 0 < inner ℝ v p ∧ 0 < inner ℝ w p} =
      ((π - angle u v) - angle u w + (π - angle v w)) * (sph.real univ / (2 * π)) := by
    linear_combination -h1 + h2 - h3 + m1 - m2 + m3 - a1
  have := pi_pos.ne'
  field_simp at key ⊢
  linarith

end GromovFillingArea.Girard
