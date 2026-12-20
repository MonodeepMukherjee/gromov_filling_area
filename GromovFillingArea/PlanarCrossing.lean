/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.BrouwerDiskFilling
public import Mathlib.Topology.TietzeExtension
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Crossing lemma in the square (Jordan-free planar topology, Ivanov route M4b)

* `exists_zero_of_slit`: a continuous `f : ℂ → ℂ` whose boundary values satisfy
  `f z · z ∈ slitPlane` on the unit circle has a zero in the closed unit disk. If not,
  `z ↦ conj (f z / ‖f z‖ · exp (-i U z))`, with `U` a Tietze extension of
  `arg (f z · z)`, retracts the disk onto its boundary circle.
* `crossing`: in the square `[-1,1]²`, a path from the left side to the right side meets a
  path from the bottom side to the top side.

This is the planar input for the cyclic-order lemma of Ivanov's Lemma 2.3, used in place of
the Jordan curve theorem.
-/

open Metric Set Complex

@[expose] public section

noncomputable section

namespace PlanarCrossing

/-- A nonzero `Φ` with `Φ · z = -c`, `c ≥ 0`, `‖z‖ = 1`, is `-c · conj z`. -/
theorem eq_neg_conj_of_mul {Φ z : ℂ} (hz : ‖z‖ = 1) (h : Φ * z ∉ slitPlane) :
    ∃ c : ℝ, 0 ≤ c ∧ Φ = -(c : ℂ) * (starRingEnd ℂ) z := by
  rw [mem_slitPlane_iff, not_or, not_lt, not_not] at h
  refine ⟨-(Φ * z).re, by linarith [h.1], ?_⟩
  have hw : Φ * z = (((Φ * z).re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [h.2])
  have hzz : z * (starRingEnd ℂ) z = 1 := by
    rw [mul_conj, normSq_eq_norm_sq, hz]; simp
  calc Φ = Φ * z * (starRingEnd ℂ) z := by rw [mul_assoc, hzz, mul_one]
    _ = (((Φ * z).re : ℝ) : ℂ) * (starRingEnd ℂ) z := by rw [← hw]
    _ = _ := by push_cast; ring

/-- **Zero from a slit boundary condition.** -/
theorem exists_zero_of_slit (f : ℂ → ℂ) (hf : Continuous f)
    (hslit : ∀ z : ℂ, ‖z‖ = 1 → f z * z ∈ slitPlane) :
    ∃ z ∈ closedBall (0 : ℂ) 1, f z = 0 := by
  by_contra hno
  push Not at hno
  have hz : ∀ x : closedBall (0 : ℂ) 1, f x ≠ 0 := fun x => hno x x.2
  let S := sphere (0 : ℂ) 1
  have hS : ∀ z : S, ‖(z : ℂ)‖ = 1 := fun z => by simp
  set u : S → ℝ := fun z => arg (f z * z)
  have hu : Continuous u := by
    have hc : Continuous fun z : S => f z * z :=
      (hf.comp continuous_subtype_val).mul continuous_subtype_val
    exact continuous_iff_continuousAt.2 fun z =>
      (continuousAt_arg (hslit z (hS z))).comp (f := fun z : S => f z * z) hc.continuousAt
  let ι : S → closedBall (0 : ℂ) 1 := fun z => ⟨z, sphere_subset_closedBall z.2⟩
  have hι : Topology.IsClosedEmbedding ι := by
    refine Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap
      (continuous_subtype_val.subtype_mk _) (fun a b h => Subtype.ext
        (by simpa [ι] using congrArg Subtype.val h)) ?_
    have : CompactSpace S := isCompact_iff_compactSpace.1 (isCompact_sphere 0 1)
    exact (continuous_subtype_val.subtype_mk _).isClosedMap
  obtain ⟨U, hU⟩ := ContinuousMap.exists_extension hι ⟨u, hu⟩
  have hUb : ∀ z : S, U (ι z) = u z := fun z => congrArg (fun g : C(S, ℝ) => g z) hU
  let v : closedBall (0 : ℂ) 1 → ℂ := fun x =>
    (starRingEnd ℂ) (f x / (‖f x‖ : ℂ) * exp (((-U x : ℝ) : ℂ) * I))
  have hv1 : ∀ x, v x ∈ S := by
    intro x
    rw [mem_sphere_zero_iff_norm]
    simp [v, hz x, Complex.norm_exp]
  have hvc : Continuous v := by
    have h1 : Continuous fun x : closedBall (0 : ℂ) 1 => f x := hf.comp continuous_subtype_val
    refine continuous_conj.comp ((h1.div (continuous_ofReal.comp (continuous_norm.comp h1))
      fun x => ?_).mul ?_)
    · simpa using hz x
    · exact continuous_exp.comp ((continuous_ofReal.comp U.continuous.neg).mul
        continuous_const)
  refine no_retraction_closedBall_to_sphere
    ⟨fun x => ⟨v x, hv1 x⟩, hvc.subtype_mk _, fun x hx => ?_⟩
  set z : S := ⟨x, hx⟩
  change v (ι z) = x
  have hzn : ‖x‖ = 1 := by simpa using hx
  set a := f x * x with ha
  have ha0 : a ≠ 0 := fun h => zero_notMem_slitPlane (h ▸ hslit x hzn)
  have hzz : x * (starRingEnd ℂ) x = 1 := by
    rw [mul_conj, normSq_eq_norm_sq, hzn]; simp
  have hfa : f x = a * (starRingEnd ℂ) x := by
    rw [ha, mul_assoc, hzz, mul_one]
  have hna : ‖f x‖ = ‖a‖ := by
    rw [hfa, norm_mul, norm_conj, hzn, mul_one]
  have harg := norm_mul_exp_arg_mul_I a
  have hexp : exp (((-arg a : ℝ) : ℂ) * I) * exp (arg a * I) = 1 := by
    rw [← exp_add]; push_cast; ring_nf; exact exp_zero
  have hna0 : (‖a‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 ha0
  have hU' : U (ι z) = arg a := hUb z
  simp only [v]
  change (starRingEnd ℂ) (f x / (‖f x‖ : ℂ) * exp (((-U (ι z) : ℝ) : ℂ) * I)) = x
  rw [hU', hna, hfa]
  have : a * (starRingEnd ℂ) x / (‖a‖ : ℂ) * exp (((-arg a : ℝ) : ℂ) * I) =
      (starRingEnd ℂ) x := by
    calc a * (starRingEnd ℂ) x / (‖a‖ : ℂ) * exp (((-arg a : ℝ) : ℂ) * I)
        = (‖a‖ * exp (arg a * I)) * (starRingEnd ℂ) x / (‖a‖ : ℂ) *
            exp (((-arg a : ℝ) : ℂ) * I) := by rw [harg]
      _ = (starRingEnd ℂ) x * (exp (((-arg a : ℝ) : ℂ) * I) * exp (arg a * I)) := by
          field_simp
      _ = _ := by rw [hexp, mul_one]
  rw [this, conj_conj]

/-- Clamp to `[-1, 1]`. -/
def clamp (x : ℝ) : ℝ := max (-1) (min 1 x)

theorem continuous_clamp : Continuous clamp := by unfold clamp; fun_prop

theorem clamp_mem (x : ℝ) : clamp x ∈ Icc (-1 : ℝ) 1 := by
  unfold clamp; constructor <;> simp [max_le_iff]

theorem clamp_of_le {x : ℝ} (h : x ≤ -1) : clamp x = -1 := by
  unfold clamp; rw [min_eq_right (by linarith), max_eq_left h]

theorem clamp_of_ge {x : ℝ} (h : 1 ≤ x) : clamp x = 1 := by
  unfold clamp; rw [min_eq_left h, max_eq_right (by norm_num)]

/-- On the unit circle one coordinate has absolute value at least `1/√2`. -/
theorem circle_side {z : ℂ} (hz : ‖z‖ = 1) :
    √2 * z.re ≤ -1 ∨ 1 ≤ √2 * z.re ∨ √2 * z.im ≤ -1 ∨ 1 ≤ √2 * z.im := by
  have h1 : z.re ^ 2 + z.im ^ 2 = 1 := by
    have := Complex.sq_norm z
    rw [hz, normSq_apply] at this; nlinarith
  have hs : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 < √2 := by positivity
  by_contra h
  push Not at h
  obtain ⟨a, b, c, d⟩ := h
  have : (√2 * z.re) ^ 2 < 1 := by nlinarith
  have : (√2 * z.im) ^ 2 < 1 := by nlinarith
  nlinarith

/-- **Crossing lemma.** In `[-1,1]²`, a path from the left side to the right side meets a
path from the bottom side to the top side. -/
theorem crossing (A B : ℝ → ℂ) (hA : Continuous A) (hB : Continuous B)
    (hAs : ∀ s ∈ Icc (-1 : ℝ) 1, |(A s).re| ≤ 1 ∧ |(A s).im| ≤ 1)
    (hBs : ∀ t ∈ Icc (-1 : ℝ) 1, |(B t).re| ≤ 1 ∧ |(B t).im| ≤ 1)
    (hAl : (A (-1)).re = -1) (hAr : (A 1).re = 1)
    (hBb : (B (-1)).im = -1) (hBt : (B 1).im = 1) :
    ∃ s ∈ Icc (-1 : ℝ) 1, ∃ t ∈ Icc (-1 : ℝ) 1, A s = B t := by
  by_contra hno
  push Not at hno
  let σ : ℂ → ℝ := fun z => clamp (√2 * z.re)
  let τ : ℂ → ℝ := fun z => clamp (√2 * z.im)
  let f : ℂ → ℂ := fun z => A (σ z) - B (τ z)
  have hf : Continuous f := by
    refine (hA.comp ?_).sub (hB.comp ?_) <;>
      exact continuous_clamp.comp (continuous_const.mul (by fun_prop))
  have hf0 : ∀ z, f z ≠ 0 := fun z h =>
    hno _ (clamp_mem _) _ (clamp_mem _) (sub_eq_zero.1 h)
  obtain ⟨z, -, hz⟩ := exists_zero_of_slit f hf (fun z hz => by
    by_contra hns
    obtain ⟨c, hc, hΦ⟩ := eq_neg_conj_of_mul hz hns
    have hre : (f z).re = -c * z.re := by rw [hΦ]; simp
    have him : (f z).im = c * z.im := by rw [hΦ]; simp
    have hs0 : 0 < √2 := by positivity
    have hA' := hAs _ (clamp_mem (√2 * z.re))
    have hB' := hBs _ (clamp_mem (√2 * z.im))
    have hfre : (f z).re = (A (σ z)).re - (B (τ z)).re := by simp [f]
    have hfim : (f z).im = (A (σ z)).im - (B (τ z)).im := by simp [f]
    -- in each case `f z = 0`
    apply hf0 z
    rcases circle_side hz with h | h | h | h
    · have hσ : σ z = -1 := clamp_of_le h
      have hr : z.re < 0 := by nlinarith
      rw [hσ] at hfre
      have := abs_le.1 hB'.1
      have hc0 : c = 0 := by nlinarith
      rw [hΦ, hc0]; simp
    · have hσ : σ z = 1 := clamp_of_ge h
      have hr : 0 < z.re := by nlinarith
      rw [hσ] at hfre
      have := abs_le.1 hB'.1
      have hc0 : c = 0 := by nlinarith
      rw [hΦ, hc0]; simp
    · have hτ : τ z = -1 := clamp_of_le h
      have hr : z.im < 0 := by nlinarith
      rw [hτ] at hfim
      have := abs_le.1 hA'.2
      have hc0 : c = 0 := by nlinarith
      rw [hΦ, hc0]; simp
    · have hτ : τ z = 1 := clamp_of_ge h
      have hr : 0 < z.im := by nlinarith
      rw [hτ] at hfim
      have := abs_le.1 hA'.2
      have hc0 : c = 0 := by nlinarith
      rw [hΦ, hc0]; simp)
  exact hf0 z hz

/-- Left edge, then `A`, then right edge: a path from the bottom side to the top side. -/
def climb (A : ℝ → ℂ) (t : ℝ) : ℂ :=
  A (clamp (2 * t)) + (((A (-1)).im + 1) * min 0 (2 * t + 1) +
    (1 - (A 1).im) * max 0 (2 * t - 1) : ℝ) * I

theorem continuous_climb {A : ℝ → ℂ} (hA : Continuous A) : Continuous (climb A) := by
  unfold climb
  exact (hA.comp (continuous_clamp.comp (by fun_prop))).add (by fun_prop)

/-- **Order swap forces a meeting.** Two paths from the left side to the right side of
`[-1,1]²`, `B` touching the vertical sides only at its ends, with `A` below `B` on the left
and above `B` on the right, meet. -/
theorem meet_of_swap (A B : ℝ → ℂ) (hA : Continuous A) (hB : Continuous B)
    (hAs : ∀ s ∈ Icc (-1 : ℝ) 1, |(A s).re| ≤ 1 ∧ |(A s).im| ≤ 1)
    (hBs : ∀ t ∈ Icc (-1 : ℝ) 1, |(B t).re| ≤ 1 ∧ |(B t).im| ≤ 1)
    (hAl : (A (-1)).re = -1) (hAr : (A 1).re = 1)
    (hBl : (B (-1)).re = -1) (hBr : (B 1).re = 1)
    (hBin : ∀ t ∈ Ioo (-1 : ℝ) 1, |(B t).re| < 1)
    (hlo : (A (-1)).im < (B (-1)).im) (hhi : (B 1).im < (A 1).im) :
    ∃ s ∈ Icc (-1 : ℝ) 1, ∃ t ∈ Icc (-1 : ℝ) 1, B s = A t := by
  have hA1 := hAs 1 (by norm_num)
  have hA0 := hAs (-1) (by norm_num)
  have hy0 := abs_le.1 hA0.2
  have hy1 := abs_le.1 hA1.2
  obtain ⟨s, hs, t, ht, hst⟩ := crossing B (climb A) hB (continuous_climb hA) hBs
    (fun t ht => by
      have hc := hAs _ (clamp_mem (2 * t))
      have h1 := abs_le.1 hc.1
      have h2 := abs_le.1 hc.2
      rcases le_or_gt (2 * t) (-1) with hl | hl
      · have hcl := clamp_of_le hl
        simp only [climb, hcl, add_re, add_im, ofReal_re, ofReal_im, mul_re, mul_im, I_re,
          I_im]
        rw [max_eq_left (by linarith), hAl]
        constructor
        · simp
        · rw [min_eq_right (by linarith)]; rw [abs_le]; constructor <;> nlinarith [ht.1]
      rcases le_or_gt 1 (2 * t) with hr | hr
      · have hcl := clamp_of_ge hr
        simp only [climb, hcl, add_re, add_im, ofReal_re, ofReal_im, mul_re, mul_im, I_re,
          I_im]
        rw [min_eq_left (by linarith), hAr]
        constructor
        · simp
        · rw [max_eq_right (by linarith)]; rw [abs_le]; constructor <;> nlinarith [ht.2]
      · simp only [climb, add_re, add_im, ofReal_re, ofReal_im, mul_re, mul_im, I_re, I_im]
        rw [min_eq_left (by linarith), max_eq_left (by linarith)]
        simpa using hc)
    hBl hBr
    (by
      simp only [climb, add_im, ofReal_im, mul_im, ofReal_re, I_re, I_im]
      rw [clamp_of_le (by norm_num), min_eq_right (by norm_num), max_eq_left (by norm_num)]
      ring)
    (by
      simp only [climb, add_im, ofReal_im, mul_im, ofReal_re, I_re, I_im]
      rw [clamp_of_ge (by norm_num), min_eq_left (by norm_num), max_eq_right (by norm_num)]
      ring)
  have hre := congrArg Complex.re hst
  have him := congrArg Complex.im hst
  simp only [climb, add_re, add_im, ofReal_re, ofReal_im, mul_re, mul_im, I_re, I_im]
    at hre him
  rcases lt_or_ge (2 * t) (-1) with hl | hl
  · rw [clamp_of_le hl.le, hAl, max_eq_left (by linarith)] at hre
    simp only [mul_zero, sub_zero, zero_mul, add_zero] at hre
    have hs1 : s = -1 := by
      by_contra hne
      have := hBin s ⟨lt_of_le_of_ne hs.1 (Ne.symm hne), lt_of_le_of_ne hs.2 (by
        intro h; rw [h, hBr] at hre; norm_num at hre)⟩
      rw [hre] at this; norm_num at this
    rw [hs1, clamp_of_le hl.le, min_eq_right (by linarith), max_eq_left (by linarith)] at him
    nlinarith
  rcases lt_or_ge 1 (2 * t) with hr | hr
  · rw [clamp_of_ge hr.le, hAr, min_eq_left (by linarith)] at hre
    simp only [mul_zero, sub_zero, zero_mul, add_zero] at hre
    have hs1 : s = 1 := by
      by_contra hne
      have := hBin s ⟨lt_of_le_of_ne hs.1 (by
        intro h; rw [← h, hBl] at hre; norm_num at hre), lt_of_le_of_ne hs.2 hne⟩
      rw [hre] at this; norm_num at this
    rw [hs1, clamp_of_ge hr.le, min_eq_left (by linarith), max_eq_right (by linarith)] at him
    nlinarith
  · refine ⟨s, hs, clamp (2 * t), clamp_mem _, ?_⟩
    apply Complex.ext
    · rw [hre]; simp
    · rw [him, min_eq_left (by linarith), max_eq_left (by linarith)]; simp

end PlanarCrossing
