/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.GreenLipschitz
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# The degree of a map from a box to a square is an integer

Let `(f, g)` be a Lipschitz map from a box to the plane that sends the boundary of the box to
the boundary of the square `[-1, 1]²`. Then `∫∫ det D(f, g)` is `4 n` for an integer `n`
(`exists_int_integral_jac`).

By Green's theorem the integral is the boundary integral of `f dg`. The function
`E = - sin (π g / 2) + i f cos (π g / 2)` maps the boundary of the square to the unit circle, and
along any Lipschitz curve in that boundary `E' = i (π / 2) f g' E` almost everywhere
(`square_edge`). Going once around the box, `exp (i (π / 2) ∮ f dg) = 1`.
-/

@[expose] public section

namespace SquareDegree

open MeasureTheory Filter Topology Set GreenLipschitz GreenBox

open scoped NNReal

/-- The map from the boundary of the square `[-1, 1]²` to the unit circle. -/
noncomputable def sq (x y : ℝ) : ℂ :=
  -(Real.sin (Real.pi / 2 * y) : ℂ) + Complex.I * (x * Real.cos (Real.pi / 2 * y) : ℝ)

theorem sq_ne_zero {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) (h : |x| = 1 ∨ |y| = 1) :
    sq x y ≠ 0 := by
  intro h0
  have hre := congrArg Complex.re h0
  have him := congrArg Complex.im h0
  simp only [sq, Complex.add_re, Complex.neg_re, Complex.ofReal_re, Complex.mul_re,
    Complex.I_re, Complex.I_im, Complex.ofReal_im, Complex.zero_re, Complex.add_im,
    Complex.neg_im, Complex.mul_im, Complex.zero_im] at hre him
  have h1 := Real.sin_sq_add_cos_sq (Real.pi / 2 * y)
  have hs : Real.sin (Real.pi / 2 * y) = 0 := by linarith
  have hc : x * Real.cos (Real.pi / 2 * y) = 0 := by linarith
  rcases h with h | h
  · have : x ≠ 0 := by rintro rfl; simp at h
    have := (mul_eq_zero.1 hc).resolve_left this
    rw [hs, this] at h1
    norm_num at h1
  · rcases (abs_eq zero_le_one).1 h with rfl | rfl
    · simp at hs
    · rw [mul_neg, mul_one, Real.sin_neg, Real.sin_pi_div_two] at hs
      norm_num at hs

/-- The function that is constant along Lipschitz curves in the boundary of the square. -/
noncomputable def gauge (p : ℝ × ℝ × ℝ) : ℂ :=
  sq p.1 p.2.1 * Complex.exp (-(Complex.I * (Real.pi / 2 * p.2.2 : ℝ)))

theorem contDiff_gauge : ContDiff ℝ 1 gauge := by
  have h : ContDiff ℝ 1 (fun x : ℝ => (x : ℂ)) := Complex.ofRealCLM.contDiff
  have a1 : ContDiff ℝ 1 fun p : ℝ × ℝ × ℝ => Real.sin (Real.pi / 2 * p.2.1) := by fun_prop
  have a2 : ContDiff ℝ 1 fun p : ℝ × ℝ × ℝ => p.1 * Real.cos (Real.pi / 2 * p.2.1) := by
    fun_prop
  have a3 : ContDiff ℝ 1 fun p : ℝ × ℝ × ℝ => Real.pi / 2 * p.2.2 := by fun_prop
  exact ((h.comp a1).neg.add (contDiff_const.mul (h.comp a2))).mul
    (contDiff_const.mul (h.comp a3)).neg.cexp

theorem hasDerivAt_gauge {f g I : ℝ → ℝ} {f' g' I' t : ℝ} (hf : HasDerivAt f f' t)
    (hg : HasDerivAt g g' t) (hI : HasDerivAt I I' t) :
    HasDerivAt (fun t => gauge (f t, g t, I t))
      ((-((Real.cos (Real.pi / 2 * g t) * (Real.pi / 2 * g') : ℝ) : ℂ) +
          Complex.I * ((f' * Real.cos (Real.pi / 2 * g t) +
            f t * (-Real.sin (Real.pi / 2 * g t) * (Real.pi / 2 * g')) : ℝ) : ℂ)) *
          Complex.exp (-(Complex.I * (Real.pi / 2 * I t : ℝ))) +
        sq (f t) (g t) * (Complex.exp (-(Complex.I * (Real.pi / 2 * I t : ℝ))) *
          (-(Complex.I * ((Real.pi / 2 * I' : ℝ) : ℂ))))) t := by
  have hg2 := hg.const_mul (Real.pi / 2)
  have h1 := (hg2.sin.ofReal_comp).neg
  have h2 := ((hf.mul hg2.cos).ofReal_comp).const_mul Complex.I
  have h3 := (((hI.const_mul (Real.pi / 2)).ofReal_comp).const_mul Complex.I).neg.cexp
  exact (h1.add h2).mul h3

/-- **Curves in the boundary of the square.** Along a Lipschitz curve `(f, g)` in the boundary of
`[-1, 1]²` the point `sq (f, g)` of the circle turns by the angle `(π / 2) ∫ f g'`. -/
theorem square_edge {f g : ℝ → ℝ} {K : ℝ≥0} (hf : LipschitzWith K f) (hg : LipschitzWith K g)
    {a b : ℝ} (hab : a ≤ b) (h1 : ∀ t ∈ Icc a b, |f t| ≤ 1)
    (h : ∀ t ∈ Icc a b, |f t| = 1 ∨ |g t| = 1) :
    sq (f b) (g b) = sq (f a) (g a) *
      Complex.exp (Complex.I * (Real.pi / 2 * ∫ t in a..b, f t * deriv g t : ℝ)) := by
  set I : ℝ → ℝ := fun t => ∫ s in a..t, f s * deriv g s with hI
  have hint : IntervalIntegrable (fun s => f s * deriv g s) volume a b :=
    EdgeLimit.intervalIntegrable_mul_deriv hab hg hf.continuous.continuousOn
  have hIL : LipschitzOnWith K I (Icc a b) := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    have hs : ∀ z ∈ Icc a b, IntervalIntegrable (fun s => f s * deriv g s) volume a z :=
      fun z hz => EdgeLimit.intervalIntegrable_mul_deriv hz.1 hg hf.continuous.continuousOn
    rw [Real.dist_eq, hI, intervalIntegral.integral_interval_sub_left (hs x hx) (hs y hy),
      Real.dist_eq]
    rw [← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs => ?_
    have hsm : s ∈ Icc a b := by
      rcases uIoc_subset_uIcc hs with ⟨h3, h4⟩
      exact ⟨(le_inf hy.1 hx.1).trans h3, h4.trans (sup_le hy.2 hx.2)⟩
    rw [Real.norm_eq_abs, abs_mul]
    calc |f s| * |deriv g s| ≤ 1 * K :=
          mul_le_mul (h1 s hsm) (EdgeLimit.abs_deriv_le hg s) (abs_nonneg _) zero_le_one
      _ = K := one_mul _
  have hcurve : LipschitzOnWith (max K (max K K)) (fun t => (f t, g t, I t)) (Icc a b) :=
    (hf.lipschitzOnWith).prodMk (hg.lipschitzOnWith.prodMk hIL)
  have hWL : AbsolutelyContinuousOnInterval (fun t => gauge (f t, g t, I t)) a b := by
    have hloc : LocallyLipschitzOn (Icc a b) (fun t => gauge (f t, g t, I t)) := by
      intro x hx
      obtain ⟨C, t, ht, hC⟩ := (contDiff_gauge.locallyLipschitz (𝕂 := ℝ)) (f x, g x, I x)
      have hc : ContinuousWithinAt (fun t => (f t, g t, I t)) (Icc a b) x :=
        hcurve.continuousOn x hx
      refine ⟨C * max K (max K K), (fun t => (f t, g t, I t)) ⁻¹' t ∩ Icc a b,
        inter_mem (hc ht) self_mem_nhdsWithin, ?_⟩
      exact hC.comp (hcurve.mono inter_subset_right) fun y hy => hy.1
    obtain ⟨C, hC⟩ := hloc.exists_lipschitzOnWith_of_compact isCompact_Icc
    rw [← uIcc_of_le hab] at hC
    exact hC.absolutelyContinuousOnInterval
  have hend : ∀ᵐ t : ℝ, t ≠ a ∧ t ≠ b := by
    have h3 : ∀ c : ℝ, ∀ᵐ t : ℝ, t ≠ c := fun c => by simp [ae_iff, measure_singleton]
    exact (h3 a).and (h3 b)
  obtain ⟨C, hC⟩ := hWL.const_of_ae_hasDerivAt_zero (by
    filter_upwards [hint.ae_hasDerivAt_integral, hf.ae_differentiableAt_real,
      hg.ae_differentiableAt_real, hend] with t hIt hft hgt hne htm
    have htI : t ∈ Icc a b := by rwa [uIcc_of_le hab] at htm
    have hnhds : Icc a b ∈ 𝓝 t :=
      Icc_mem_nhds (lt_of_le_of_ne htI.1 hne.1.symm) (lt_of_le_of_ne htI.2 hne.2)
    have hI' := hIt htm a left_mem_uIcc
    refine (hasDerivAt_gauge hft.hasDerivAt hgt.hasDerivAt hI').congr_deriv ?_
    have key : Real.cos (Real.pi / 2 * g t) = 0 ∨ (deriv f t = 0 ∧ f t * f t = 1) := by
      by_cases hgt1 : |g t| = 1
      · left
        rcases (abs_eq zero_le_one).1 hgt1 with h3 | h3 <;> rw [h3] <;> simp
      · right
        have hf1 := (h t htI).resolve_right hgt1
        refine ⟨?_, by rw [← abs_mul_abs_self, hf1, one_mul]⟩
        rcases (abs_eq zero_le_one).1 hf1 with h3 | h3
        · refine IsLocalMax.deriv_eq_zero ?_
          filter_upwards [hnhds] with s hs
          rw [h3]
          exact (abs_le.1 (h1 s hs)).2
        · refine IsLocalMin.deriv_eq_zero ?_
          filter_upwards [hnhds] with s hs
          rw [h3]
          exact (abs_le.1 (h1 s hs)).1
    have hII : Complex.I * Complex.I = -1 := Complex.I_mul_I
    rcases key with hc | ⟨h3, h4⟩
    · simp only [sq, hc]
      push_cast
      ring
    · have h4' : (f t : ℂ) * f t = 1 := by exact_mod_cast h4
      simp only [sq, h3]
      push_cast
      linear_combination (-(Complex.cos (Real.pi / 2 * g t)) * (Real.pi / 2 * (deriv g t : ℝ)) *
        Complex.exp (-(Complex.I * (Real.pi / 2 * I t))) * ((f t : ℂ) * f t)) * hII +
        (Complex.cos (Real.pi / 2 * g t)) * (Real.pi / 2 * (deriv g t : ℝ)) *
        Complex.exp (-(Complex.I * (Real.pi / 2 * I t))) * h4')
  have hWa := hC a left_mem_uIcc
  have hWb := hC b right_mem_uIcc
  simp only [gauge] at hWa hWb
  have hIa : I a = 0 := intervalIntegral.integral_same
  rw [hIa] at hWa
  simp only [mul_zero, Complex.ofReal_zero, neg_zero, Complex.exp_zero, mul_one] at hWa
  rw [hWa, ← hWb, mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]

/-- **The degree is an integer.** If a Lipschitz map sends the boundary of a box to the boundary
of the square `[-1, 1]²`, then the integral of its Jacobian over the box is a multiple of `4`. -/
theorem exists_int_integral_jac {f g : ℝ × ℝ → ℝ} {K : ℝ≥0} (hf : LipschitzWith K f)
    (hg : LipschitzWith K g) {a₁ a₂ b₁ b₂ : ℝ} (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂)
    (hb1 : ∀ x ∈ Icc a₁ b₁ ×ˢ Icc a₂ b₂, |f x| ≤ 1) (hb2 : ∀ x ∈ Icc a₁ b₁ ×ˢ Icc a₂ b₂, |g x| ≤ 1)
    (hh : ∀ x ∈ Icc a₁ b₁, ∀ y ∈ ({a₂, b₂} : Set ℝ), |f (x, y)| = 1 ∨ |g (x, y)| = 1)
    (hv : ∀ y ∈ Icc a₂ b₂, ∀ x ∈ ({a₁, b₁} : Set ℝ), |f (x, y)| = 1 ∨ |g (x, y)| = 1) :
    ∃ n : ℤ, (∫ x in a₁..b₁, ∫ y in a₂..b₂, jac f g (x, y)) = 4 * n := by
  rw [integral_jac_eq_bdryLip hf hg h₁ h₂]
  have ea₁ : a₁ ∈ Icc a₁ b₁ := ⟨le_rfl, h₁⟩
  have eb₁ : b₁ ∈ Icc a₁ b₁ := ⟨h₁, le_rfl⟩
  have ea₂ : a₂ ∈ Icc a₂ b₂ := ⟨le_rfl, h₂⟩
  have eb₂ : b₂ ∈ Icc a₂ b₂ := ⟨h₂, le_rfl⟩
  have hbot := square_edge (lipschitz_horiz hf a₂) (lipschitz_horiz hg a₂) h₁
    (fun t ht => hb1 _ ⟨ht, ea₂⟩) (fun t ht => hh t ht _ (by simp))
  have htop := square_edge (lipschitz_horiz hf b₂) (lipschitz_horiz hg b₂) h₁
    (fun t ht => hb1 _ ⟨ht, eb₂⟩) (fun t ht => hh t ht _ (by simp))
  have hleft := square_edge (lipschitz_vert hf a₁) (lipschitz_vert hg a₁) h₂
    (fun t ht => hb1 _ ⟨ea₁, ht⟩) (fun t ht => hv t ht _ (by simp))
  have hright := square_edge (lipschitz_vert hf b₁) (lipschitz_vert hg b₁) h₂
    (fun t ht => hb1 _ ⟨eb₁, ht⟩) (fun t ht => hv t ht _ (by simp))
  have hne : sq (f (a₁, a₂)) (g (a₁, a₂)) ≠ 0 :=
    sq_ne_zero (hb1 _ ⟨ea₁, ea₂⟩) (hb2 _ ⟨ea₁, ea₂⟩) (hh _ ea₁ _ (by simp))
  simp only [bdryLip]
  set B := ∫ x in a₁..b₁, f (x, a₂) * deriv (fun s => g (s, a₂)) x
  set T := ∫ x in a₁..b₁, f (x, b₂) * deriv (fun s => g (s, b₂)) x
  set L := ∫ y in a₂..b₂, f (a₁, y) * deriv (fun s => g (a₁, s)) y
  set R := ∫ y in a₂..b₂, f (b₁, y) * deriv (fun s => g (b₁, s)) y
  have hkey : Complex.exp (Complex.I * (Real.pi / 2 * B : ℝ)) *
      Complex.exp (Complex.I * (Real.pi / 2 * R : ℝ)) =
      Complex.exp (Complex.I * (Real.pi / 2 * L : ℝ)) *
        Complex.exp (Complex.I * (Real.pi / 2 * T : ℝ)) := by
    refine mul_left_cancel₀ hne ?_
    rw [← mul_assoc, ← mul_assoc, ← hbot, ← hleft, ← hright, ← htop]
  rw [← Complex.exp_add, ← Complex.exp_add, Complex.exp_eq_exp_iff_exists_int] at hkey
  obtain ⟨n, hn⟩ := hkey
  refine ⟨n, ?_⟩
  have h3 : ((Real.pi / 2 * B + Real.pi / 2 * R : ℝ) : ℂ) =
      ((Real.pi / 2 * L + Real.pi / 2 * T + n * (2 * Real.pi) : ℝ) : ℂ) := by
    refine mul_left_cancel₀ Complex.I_ne_zero ?_
    push_cast at hn ⊢
    linear_combination hn
  have h4 := Complex.ofReal_injective h3
  have hπ := Real.pi_pos
  have h5 : Real.pi / 2 * (B + R - L - T - 4 * n) = 0 := by linear_combination h4
  have h6 := (mul_eq_zero.1 h5).resolve_left (by positivity)
  linarith

end SquareDegree

end
