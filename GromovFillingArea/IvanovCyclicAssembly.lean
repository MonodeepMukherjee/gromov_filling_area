/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.IvanovPolarChart
public import GromovFillingArea.IvanovFrameOrder

/-!
# Assembling the `cyclic` field of `CyclicFamily`: pointwise pullback through the chart

At a box point `x = (θ, r)` with `0 < r < 1` and `z = chart x`:

* `chart_hasDeriv_θ`, `chart_hasDeriv_r`, `fderiv_chart_*`: the chart's partial derivatives
  are `(1 - r) i e^{iθ}` and `-e^{iθ}`; the chart's Jacobian determinant is `1 - r`.
* `frame_pullback`: if `d_z f u = -⟪e^{iφ}, A u⟫` (the output of
  `IvanovFrameGradient.fderiv_eq_frame` with `A v = e^{iφ}`), then `f ∘ chart` has the frame
  covector `polar 1 (φ + π)` for the matrix of `A ∘ D chart`.
* `det_comp`, `det_pos_of_isPositive`: that matrix has determinant `det A · (1 - r) ≥ 0`.
-/

open Set Filter Topology Complex Real IvanovPolarDisk IvanovPolarChart IvanovFrameOrder

@[expose] public section

noncomputable section

namespace IvanovCyclicAssembly

/-- The smooth polar map agreeing with `chart` on `0 ≤ r ≤ 1`. -/
def gchart (x : ℝ × ℝ) : ℂ := ((1 - x.2 : ℝ) : ℂ) * exp (x.1 * I)

theorem chart_eventuallyEq {x : ℝ × ℝ} (hr : x.2 ∈ Ioo (0 : ℝ) 1) : chart =ᶠ[𝓝 x] gchart := by
  have : ∀ᶠ y in 𝓝 x, y.2 ∈ Ioo (0 : ℝ) 1 :=
    (continuous_snd.tendsto x).eventually (isOpen_Ioo.mem_nhds hr)
  filter_upwards [this] with y hy
  simp [chart, gchart, clamp01_of_mem ⟨hy.1.le, hy.2.le⟩]

theorem differentiable_gchart : Differentiable ℝ gchart := by
  unfold gchart; fun_prop

theorem differentiableAt_chart {x : ℝ × ℝ} (hr : x.2 ∈ Ioo (0 : ℝ) 1) :
    DifferentiableAt ℝ chart x :=
  (differentiable_gchart x).congr_of_eventuallyEq (chart_eventuallyEq hr)

theorem fderiv_chart_eq {x : ℝ × ℝ} (hr : x.2 ∈ Ioo (0 : ℝ) 1) :
    fderiv ℝ chart x = fderiv ℝ gchart x :=
  (chart_eventuallyEq hr).fderiv_eq

/-- Value of a derivative along a line. -/
theorem fderiv_apply_of_line {g : ℝ × ℝ → ℂ} {x e : ℝ × ℝ} {c : ℂ}
    (hg : DifferentiableAt ℝ g x) (h : HasDerivAt (fun t : ℝ => g (x + t • e)) c 0) :
    fderiv ℝ g x e = c := by
  have hl : HasDerivAt (fun t : ℝ => x + t • e) e 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add x
  have hg' : HasFDerivAt g (fderiv ℝ g x) (x + (0 : ℝ) • e) := by
    simpa using hg.hasFDerivAt
  exact (hg'.comp_hasDerivAt (0 : ℝ) hl).unique h

theorem fderiv_chart_θ {x : ℝ × ℝ} (hr : x.2 ∈ Ioo (0 : ℝ) 1) :
    fderiv ℝ chart x (1, 0) = ((1 - x.2 : ℝ) : ℂ) * (I * exp (x.1 * I)) := by
  rw [fderiv_chart_eq hr]
  refine fderiv_apply_of_line (differentiable_gchart x) ?_
  have h1 : HasDerivAt (fun t : ℝ => ((x.1 + t : ℝ) : ℂ) * I) I 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).const_add x.1).ofReal_comp.mul_const I
    simpa using this
  have h2 := h1.cexp
  have h3 := h2.const_mul ((1 - x.2 : ℝ) : ℂ)
  convert h3 using 1
  · funext t; simp [gchart]
  · simp [mul_comm]

theorem fderiv_chart_r {x : ℝ × ℝ} (hr : x.2 ∈ Ioo (0 : ℝ) 1) :
    fderiv ℝ chart x (0, 1) = -exp (x.1 * I) := by
  rw [fderiv_chart_eq hr]
  refine fderiv_apply_of_line (differentiable_gchart x) ?_
  have h1 : HasDerivAt (fun t : ℝ => ((1 - (x.2 + t) : ℝ) : ℂ)) (-1) 0 := by
    have := (((hasDerivAt_id (0 : ℝ)).const_add x.2).const_sub 1).ofReal_comp
    simpa using this
  have h3 := h1.mul_const (exp (x.1 * I))
  convert h3 using 1
  · funext t; simp [gchart]
  · ring

/-- Determinant of a real-linear map of `ℂ`, in the basis `1, i`. -/
def detC (A : ℂ →L[ℝ] ℂ) : ℝ := (A 1).re * (A I).im - (A I).re * (A 1).im

/-- Matrix entries of `A ∘ D chart`. -/
theorem map_eq (A : ℂ →L[ℝ] ℂ) (u : ℂ) : A u = u.re • A 1 + u.im • A I := by
  conv_lhs => rw [← re_add_im u]
  rw [show (u.re : ℂ) + u.im * I = u.re • (1 : ℂ) + u.im • I by
    rw [real_smul, real_smul, mul_one]]
  rw [map_add, A.map_smul, A.map_smul]

theorem det_comp (A : ℂ →L[ℝ] ℂ) (p q : ℂ) :
    (A p).re * (A q).im - (A q).re * (A p).im = detC A * (p.re * q.im - q.re * p.im) := by
  rw [map_eq A p, map_eq A q]
  simp only [add_re, add_im, smul_re, smul_im, smul_eq_mul, detC]
  ring

theorem det_pos_of_isPositive {A : ℂ →L[ℝ] ℂ} (hA : IsPositive A) : 0 < detC A := by
  have quad : ∀ s t : ℝ, (s, t) ≠ (0, 0) →
      0 < s ^ 2 * (A 1).re + s * t * ((A I).re + (A 1).im) + t ^ 2 * (A I).im := by
    intro s t hst
    have hu : ((s : ℂ) + t * I) ≠ 0 := by
      intro h; apply hst
      have h1 := congrArg Complex.re h; have h2 := congrArg Complex.im h
      simp at h1 h2; simp [h1, h2]
    have := hA _ hu
    rw [map_eq A] at this
    simp only [add_re, add_im, ofReal_re, ofReal_im, mul_re, mul_im, I_re, I_im, smul_re,
      smul_im, smul_eq_mul, conj_re, conj_im] at this
    nlinarith
  have hp : 0 < (A 1).re := by simpa using quad 1 0 (by simp)
  have hq : 0 < (A I).im := by simpa using quad 0 1 (by simp)
  have hd := quad (-((A I).re + (A 1).im)) (2 * (A 1).re) (by
    intro h; simp only [Prod.mk.injEq] at h; linarith [h.2])
  unfold detC
  nlinarith [sq_nonneg ((A I).re - (A 1).im)]

/-- **Pullback of a frame covector through the chart.** -/
theorem frame_pullback (A : ℂ →L[ℝ] ℂ) {f : ℂ → ℝ} {x : ℝ × ℝ} {φ : ℝ}
    (hr : x.2 ∈ Ioo (0 : ℝ) 1) (hf : DifferentiableAt ℝ f (chart x))
    (hfd : ∀ u, fderiv ℝ f (chart x) u =
      -((exp (φ * I)).re * (A u).re + (exp (φ * I)).im * (A u).im)) :
    IsFrameCovector (fderiv ℝ (f ∘ chart) x) (IvanovPolygon.polar 1 (φ + π))
      (A (fderiv ℝ chart x (1, 0))).re (A (fderiv ℝ chart x (0, 1))).re
      (A (fderiv ℝ chart x (1, 0))).im (A (fderiv ℝ chart x (0, 1))).im := by
  have hc : fderiv ℝ (f ∘ chart) x = (fderiv ℝ f (chart x)).comp (fderiv ℝ chart x) :=
    fderiv_comp x hf (differentiableAt_chart hr)
  simp only [IsFrameCovector, hc, ContinuousLinearMap.comp_apply, hfd, IvanovPolygon.polar,
    one_mul, Real.cos_add_pi, Real.sin_add_pi, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im]
  constructor <;> ring

/-- The determinant of `A ∘ D chart` is `det A · (1 - r)`. -/
theorem det_frame_chart (A : ℂ →L[ℝ] ℂ) {x : ℝ × ℝ} (hr : x.2 ∈ Ioo (0 : ℝ) 1) :
    (A (fderiv ℝ chart x (1, 0))).re * (A (fderiv ℝ chart x (0, 1))).im -
      (A (fderiv ℝ chart x (0, 1))).re * (A (fderiv ℝ chart x (1, 0))).im =
      detC A * (1 - x.2) := by
  rw [det_comp, fderiv_chart_θ hr, fderiv_chart_r hr]
  congr 1
  simp only [mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im, neg_re, neg_im,
    exp_ofReal_mul_I_re, exp_ofReal_mul_I_im]
  have := Real.sin_sq_add_cos_sq x.1
  linear_combination (1 - x.2) * this

/-- A `g`-unit vector in direction `ψ` is sent by a positive frame to `e^{iΦ(ψ)}`. -/
theorem frame_unit {A : ℂ →L[ℝ] ℂ} {v : ℂ} {s ψ : ℝ} (hs : 0 < s)
    (hv : v = (s : ℂ) * exp (ψ * I)) (hAv : ‖A v‖ = 1) :
    A v = exp (frameAngle A ψ * I) := by
  have he := frame_exp (A := A) ψ
  have hAv' : A v = ((s * ‖A (exp (ψ * I))‖ : ℝ) : ℂ) * exp (frameAngle A ψ * I) := by
    rw [hv, ← real_smul, A.map_smul, real_smul]; nth_rewrite 1 [he]; push_cast; ring
  have h1 : s * ‖A (exp (ψ * I))‖ = 1 := by
    have := congrArg norm hAv'
    rw [hAv, norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_eq_abs] at this
    rw [abs_of_nonneg (by positivity)] at this
    exact this.symm
  rw [hAv', h1]; simp

/-- **The `cyclic` data at one box point.** Gradients `d fᵢ = -⟪e^{iΦ(ψᵢ)}, A ·⟫` with
`ψ₀ ≤ ⋯ ≤ ψₙ₋₁ ≤ ψ₀ + 2π` and `fₙ = f₀` give the existential of `CyclicFamily.cyclic` at `x`,
with density `ρ x = det A · (1 - r)`. -/
theorem cyclic_at {A : ℂ →L[ℝ] ℂ} (hA : IsPositive A) {n : ℕ} (hn : 1 ≤ n)
    (f : ℕ → ℂ → ℝ) (hfn : f n = f 0) (ψ : ℕ → ℝ)
    (hψ : ∀ i j, i < j → j < n → ψ i ≤ ψ j) (hw : ∀ i < n, ψ i ≤ ψ 0 + 2 * π)
    {x : ℝ × ℝ} (hr : x.2 ∈ Ioo (0 : ℝ) 1)
    (hf : ∀ i < n, DifferentiableAt ℝ (f i) (chart x))
    (hfd : ∀ i < n, ∀ u, fderiv ℝ (f i) (chart x) u =
      -((exp (frameAngle A (ψ i) * I)).re * (A u).re +
        (exp (frameAngle A (ψ i) * I)).im * (A u).im)) :
    ∃ a b c d θ₀ : ℝ, ∃ α : ℕ → ℝ,
      detC A * (1 - x.2) = a * d - b * c ∧ 0 ≤ a * d - b * c ∧ (∀ i, 0 ≤ α i) ∧
      (∀ i, α i ≤ 2 * π) ∧ α 0 = 0 ∧ α n = 0 ∧
      (∀ j k, j < k → k < n → α j ≠ 0 → α k ≠ 0 → α j ≤ α k) ∧
      ∀ i ≤ n, IsFrameCovector (fderiv ℝ (f i ∘ chart) x)
        (IvanovPolygon.polar 1 (θ₀ + α i)) a b c d := by
  obtain ⟨hmono, hwrap⟩ := frame_order hA ψ hψ hw
  set Φ := fun i => frameAngle A (ψ i)
  have h0n : 0 < n := hn
  refine ⟨(A (fderiv ℝ chart x (1, 0))).re, (A (fderiv ℝ chart x (0, 1))).re,
    (A (fderiv ℝ chart x (1, 0))).im, (A (fderiv ℝ chart x (0, 1))).im, Φ 0 + π,
    fun i => if i < n then Φ i - Φ 0 else 0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← det_frame_chart A hr]
  · have := det_frame_chart A hr
    have h1 : 0 < 1 - x.2 := by linarith [hr.2]
    nlinarith [det_pos_of_isPositive hA]
  · intro i; by_cases hi : i < n
    · simp only [hi, ite_true]
      rcases Nat.eq_zero_or_pos i with rfl | hi0
      · simp
      · linarith [hmono 0 i hi0 hi]
    · simp [hi]
  · intro i; by_cases hi : i < n
    · simp only [hi, ite_true]; linarith [hwrap i hi]
    · simp only [hi, ite_false]; positivity
  · simp [h0n]
  · simp
  · intro j k hjk hk _ _
    simp only [hk, hjk.trans hk, ite_true]
    linarith [hmono j k hjk hk]
  · intro i hi
    rcases lt_or_eq_of_le hi with hi | rfl
    · have := frame_pullback A hr (hf i hi) (hfd i hi)
      simp only [hi, ite_true]
      convert this using 2; ring
    · have := frame_pullback A hr (hf 0 h0n) (hfd 0 h0n)
      simp only [lt_irrefl, ite_false, add_zero, hfn]
      convert this using 2

end IvanovCyclicAssembly
