/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.RotationalDiskFilling
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Topology.Order.MonotoneContinuity

/-!
# The isothermal radius of a rotationally symmetric metric

For a profile `f` of the metric `dr² + f(r)² dφ²` on the unit disk (`RotationalProfile f`:
`f` continuous and positive on `(0, 1]`, `f(r)/r → 1` at `0`, and `1/f − 1/t` integrable on
`[0, 1]`), set

  `φ r = ∫_r^1 (1/f t − 1/t) dt`,   `ρ r = r · exp (−φ r)`   (so `ρ' = ρ / f`).

`ρ` is a strictly increasing continuous bijection of `[0, 1]`, and its inverse `isoRadius f`
solves `R' (s) = f (R s) / s`, with `R (s)/s = exp (φ (R s)) → c = exp (φ 0)` and
`s (R/s)' = (R s / s) (f (R s)/R s − 1) → 0`.

`RotationalDiskData.ofProfile` therefore needs only the chart `Ψ` and the profile `f`, and
`eight_le_of_rotationalProfile` is Gromov's bound for such fillings.
-/

open Metric Filter Topology Set MeasureTheory intervalIntegral
open MetricChainRule RadialIsothermal

@[expose] public section

noncomputable section

/-- Hypotheses on the profile `f` of `dr² + f(r)² dφ²`. -/
structure RotationalProfile (f : ℝ → ℝ) : Prop where
  pos : ∀ r ∈ Ioc (0 : ℝ) 1, 0 < f r
  cont : ContinuousOn f (Ioc 0 1)
  ratio : Tendsto (fun r => f r / r) (𝓝[>] 0) (𝓝 1)
  integrable : IntervalIntegrable (fun t => 1 / f t - 1 / t) volume 0 1

namespace RotationalProfile

variable {f : ℝ → ℝ} (hf : RotationalProfile f)

/-- The integrand `1/f − 1/t`. -/
def kern (f : ℝ → ℝ) (t : ℝ) : ℝ := 1 / f t - 1 / t

/-- `φ r = ∫_r^1 (1/f − 1/t)`. -/
def phi (f : ℝ → ℝ) (r : ℝ) : ℝ := ∫ t in r..1, kern f t

/-- `ρ r = r · exp (−φ r)`. -/
def rho (f : ℝ → ℝ) (r : ℝ) : ℝ := r * Real.exp (-phi f r)

include hf

theorem kern_continuousOn : ContinuousOn (kern f) (Ioo 0 1) :=
  (continuousOn_const.div (hf.cont.mono Ioo_subset_Ioc_self) fun t ht =>
    (hf.pos t ⟨ht.1, ht.2.le⟩).ne').sub
    (continuousOn_const.div continuousOn_id fun _ ht => ht.1.ne')

theorem phi_continuousOn : ContinuousOn (phi f) (Icc 0 1) := by
  have h := hf.integrable
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one] at h
  have h' := continuousOn_primitive_interval_left (μ := volume) (a := (0 : ℝ)) (b := 1)
    (f := kern f) (by rw [uIcc_of_le zero_le_one]; exact h)
  rwa [uIcc_of_le zero_le_one] at h'

theorem phi_hasStrictDerivAt {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    HasStrictDerivAt (phi f) (-kern f r) r := by
  have hint : IntervalIntegrable (kern f) volume r 1 :=
    hf.integrable.mono_set (by
      rw [uIcc_of_le hr.2.le, uIcc_of_le zero_le_one]
      exact Icc_subset_Icc hr.1.le le_rfl)
  exact integral_hasStrictDerivAt_left hint
    (hf.kern_continuousOn.stronglyMeasurableAtFilter isOpen_Ioo r hr)
    (hf.kern_continuousOn.continuousAt (isOpen_Ioo.mem_nhds hr))

theorem rho_hasStrictDerivAt {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    HasStrictDerivAt (rho f) (rho f r / f r) r := by
  have h : HasStrictDerivAt (fun x => x * Real.exp (-phi f x))
      (1 * Real.exp (-phi f r) + r * (Real.exp (-phi f r) * -(-kern f r))) r :=
    (hasStrictDerivAt_id r).mul (hf.phi_hasStrictDerivAt hr).neg.exp
  have hfr : f r ≠ 0 := (hf.pos r ⟨hr.1, hr.2.le⟩).ne'
  have hr0 : r ≠ 0 := hr.1.ne'
  rw [show rho f = fun x => x * Real.exp (-phi f x) from rfl]
  convert h using 1
  simp only [kern, neg_neg]
  field_simp
  ring

theorem rho_continuousOn : ContinuousOn (rho f) (Icc 0 1) :=
  continuousOn_id.mul (Real.continuous_exp.comp_continuousOn hf.phi_continuousOn.neg)

omit hf in
theorem rho_zero : rho f 0 = 0 := by simp [rho]

omit hf in
theorem rho_one : rho f 1 = 1 := by simp [rho, phi]

omit hf in
theorem rho_pos {r : ℝ} (hr : 0 < r) : 0 < rho f r := mul_pos hr (Real.exp_pos _)

theorem rho_strictMonoOn : StrictMonoOn (rho f) (Icc 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) hf.rho_continuousOn fun x hx => ?_
  rw [interior_Icc] at hx
  rw [(hf.rho_hasStrictDerivAt hx).hasDerivAt.deriv]
  exact div_pos (rho_pos hx.1) (hf.pos x ⟨hx.1, hx.2.le⟩)

theorem rho_surjOn : SurjOn (rho f) (Icc 0 1) (Icc 0 1) := by
  intro y hy
  have h := intermediate_value_Icc zero_le_one hf.rho_continuousOn
  rw [rho_zero, rho_one] at h
  exact h hy

end RotationalProfile

open RotationalProfile

/-- **The isothermal radius**: the inverse of `ρ` on `[0, 1]`, extended by the identity. -/
def isoRadius (f : ℝ → ℝ) (y : ℝ) : ℝ :=
  if y ∈ Icc (0 : ℝ) 1 then Function.invFunOn (rho f) (Icc 0 1) y else y

theorem isoRadius_of_mem {f : ℝ → ℝ} {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    isoRadius f y = Function.invFunOn (rho f) (Icc 0 1) y := by
  unfold isoRadius; split_ifs; rfl

theorem isoRadius_of_not_mem {f : ℝ → ℝ} {y : ℝ} (hy : y ∉ Icc (0 : ℝ) 1) :
    isoRadius f y = y := by
  unfold isoRadius; split_ifs; rfl

namespace RotationalProfile

variable {f : ℝ → ℝ} (hf : RotationalProfile f)
include hf

theorem isoRadius_spec {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    isoRadius f y ∈ Icc (0 : ℝ) 1 ∧ rho f (isoRadius f y) = y := by
  rw [isoRadius_of_mem hy]
  exact Function.invFunOn_pos (hf.rho_surjOn hy)

theorem isoRadius_rho {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : isoRadius f (rho f x) = x := by
  have hy : rho f x ∈ Icc (0 : ℝ) 1 := by
    have := hf.rho_strictMonoOn.monotoneOn
    exact ⟨rho_zero (f := f) ▸ this ⟨le_rfl, zero_le_one⟩ hx hx.1,
      rho_one (f := f) ▸ this hx ⟨zero_le_one, le_rfl⟩ hx.2⟩
  obtain ⟨hm, he⟩ := hf.isoRadius_spec hy
  exact hf.rho_strictMonoOn.injOn hm hx he

theorem isoRadius_zero : isoRadius f 0 = 0 := by
  simpa [rho_zero] using hf.isoRadius_rho (x := 0) ⟨le_rfl, zero_le_one⟩

theorem isoRadius_one : isoRadius f 1 = 1 := by
  simpa [rho_one] using hf.isoRadius_rho (x := 1) ⟨zero_le_one, le_rfl⟩

theorem isoRadius_strictMonoOn : StrictMonoOn (isoRadius f) (Icc 0 1) := by
  intro a ha b hb hab
  obtain ⟨hma, hea⟩ := hf.isoRadius_spec ha
  obtain ⟨hmb, heb⟩ := hf.isoRadius_spec hb
  by_contra h
  have := hf.rho_strictMonoOn.monotoneOn hmb hma (not_lt.1 h)
  rw [hea, heb] at this
  linarith

theorem isoRadius_monotone : Monotone (isoRadius f) := by
  intro a b hab
  by_cases ha : a ∈ Icc (0 : ℝ) 1 <;> by_cases hb : b ∈ Icc (0 : ℝ) 1
  · exact hf.isoRadius_strictMonoOn.monotoneOn ha hb hab
  · have hb1 : 1 < b := by
      by_contra h; exact hb ⟨ha.1.trans hab, not_lt.1 h⟩
    rw [isoRadius_of_not_mem hb]
    exact (hf.isoRadius_spec ha).1.2.trans hb1.le
  · have ha0 : a < 0 := by
      by_contra h; exact ha ⟨not_lt.1 h, hab.trans hb.2⟩
    rw [isoRadius_of_not_mem ha]
    exact ha0.le.trans (hf.isoRadius_spec hb).1.1
  · rw [isoRadius_of_not_mem ha, isoRadius_of_not_mem hb]; exact hab

theorem isoRadius_continuous : Continuous (isoRadius f) := by
  refine hf.isoRadius_monotone.continuous_of_surjective fun x => ?_
  by_cases hx : x ∈ Icc (0 : ℝ) 1
  · exact ⟨rho f x, hf.isoRadius_rho hx⟩
  · exact ⟨x, isoRadius_of_not_mem hx⟩

theorem isoRadius_mem_Ioo {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    isoRadius f s ∈ Ioo (0 : ℝ) 1 := by
  have hs' := Ioo_subset_Icc_self hs
  obtain ⟨hm, he⟩ := hf.isoRadius_spec hs'
  refine ⟨hm.1.lt_of_ne fun h => ?_, hm.2.lt_of_ne fun h => ?_⟩
  · rw [← h, rho_zero] at he; exact hs.1.ne' he.symm
  · rw [h, rho_one] at he; exact hs.2.ne he.symm

/-- **The isothermal ODE** `R' (s) = f (R s) / s`. -/
theorem isoRadius_hasStrictDerivAt {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    HasStrictDerivAt (isoRadius f) (f (isoRadius f s) / s) s := by
  have hR := hf.isoRadius_mem_Ioo hs
  have he := (hf.isoRadius_spec (Ioo_subset_Icc_self hs)).2
  have hd := hf.rho_hasStrictDerivAt hR
  rw [he] at hd
  have hfR : 0 < f (isoRadius f s) := hf.pos _ ⟨hR.1, hR.2.le⟩
  have h := HasStrictDerivAt.of_local_left_inverse hf.isoRadius_continuous.continuousAt hd
    (div_pos hs.1 hfR).ne' (by
      filter_upwards [isOpen_Ioo.mem_nhds hs] with y hy
      exact (hf.isoRadius_spec (Ioo_subset_Icc_self hy)).2)
  rwa [inv_div] at h

/-- `R s / s = exp (φ (R s))` on `(0, 1)`. -/
theorem isoRadius_div {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    isoRadius f s / s = Real.exp (phi f (isoRadius f s)) := by
  have hR := hf.isoRadius_mem_Ioo hs
  have he := (hf.isoRadius_spec (Ioo_subset_Icc_self hs)).2
  rw [rho] at he
  have hx : Real.exp (-phi f (isoRadius f s)) * Real.exp (phi f (isoRadius f s)) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rw [div_eq_iff hs.1.ne']
  linear_combination Real.exp (phi f (isoRadius f s)) * he + (-(isoRadius f s)) * hx

/-- The centre factor `c = exp (φ 0)`. -/
def centre (f : ℝ → ℝ) : ℝ := Real.exp (phi f 0)

theorem tendsto_isoRadius_zero :
    ∀ ε > 0, ∃ δ > 0, ∀ s ∈ Ioo (0 : ℝ) δ, |isoRadius f s| < ε := by
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.1 hf.isoRadius_continuous.continuousAt ε hε
  refine ⟨δ, hδ, fun s hs => ?_⟩
  have := h (show dist s 0 < δ by rw [Real.dist_eq, sub_zero, abs_of_pos hs.1]; exact hs.2)
  rwa [hf.isoRadius_zero, Real.dist_eq, sub_zero] at this

theorem g_lim : ∀ ε > 0, ∃ δ > 0, ∀ s ∈ Ioo 0 δ, |isoRadius f s / s - centre f| ≤ ε := by
  intro ε hε
  have hc : ContinuousWithinAt (fun r => Real.exp (phi f r)) (Icc 0 1) 0 :=
    (Real.continuous_exp.comp_continuousOn hf.phi_continuousOn) 0 ⟨le_rfl, zero_le_one⟩
  obtain ⟨δ₁, hδ₁, h₁⟩ := Metric.continuousWithinAt_iff.1 hc ε hε
  obtain ⟨δ₂, hδ₂, h₂⟩ := hf.tendsto_isoRadius_zero δ₁ hδ₁
  refine ⟨min 1 δ₂, lt_min one_pos hδ₂, fun s hs => ?_⟩
  have hs1 : s ∈ Ioo (0 : ℝ) 1 := ⟨hs.1, hs.2.trans_le (min_le_left _ _)⟩
  have hR := hf.isoRadius_mem_Ioo hs1
  have hRs := h₂ s ⟨hs.1, hs.2.trans_le (min_le_right _ _)⟩
  have := h₁ (Ioo_subset_Icc_self hR) (by rwa [Real.dist_eq, sub_zero])
  rw [hf.isoRadius_div hs1, centre]
  rw [Real.dist_eq] at this
  exact this.le

omit hf in
theorem centre_pos : 0 < centre f := Real.exp_pos _

theorem s_mul_deriv {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun t => isoRadius f t / t)
      ((f (isoRadius f s) / s * s - isoRadius f s * 1) / s ^ 2) s :=
  (hf.isoRadius_hasStrictDerivAt hs).hasDerivAt.div (hasDerivAt_id s) hs.1.ne'

theorem g_deriv : ∀ ε > 0, ∃ δ > 0, ∀ s ∈ Ioo 0 δ,
    DifferentiableAt ℝ (fun t => isoRadius f t / t) s ∧
      |s * deriv (fun t => isoRadius f t / t) s| ≤ ε := by
  intro ε hε
  set C := centre f + 1
  have hC : 0 < C := by have := (centre_pos (f := f)); positivity
  obtain ⟨δ₁, hδ₁, h₁⟩ := hf.g_lim 1 one_pos
  obtain ⟨η, hη, hratio⟩ := Metric.tendsto_nhdsWithin_nhds.1 hf.ratio (ε / C) (by positivity)
  obtain ⟨δ₂, hδ₂, h₂⟩ := hf.tendsto_isoRadius_zero η hη
  refine ⟨min 1 (min δ₁ δ₂), lt_min one_pos (lt_min hδ₁ hδ₂), fun s hs => ?_⟩
  have hs1 : s ∈ Ioo (0 : ℝ) 1 := ⟨hs.1, hs.2.trans_le (min_le_left _ _)⟩
  have hsa : s < δ₁ := hs.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hsb : s < δ₂ := hs.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hd := hf.s_mul_deriv hs1
  refine ⟨hd.differentiableAt, ?_⟩
  rw [hd.deriv]
  have hR := hf.isoRadius_mem_Ioo hs1
  set R := isoRadius f s
  have hs0 : s ≠ 0 := hs1.1.ne'
  have hR0 : R ≠ 0 := hR.1.ne'
  have heq : s * ((f R / s * s - R * 1) / s ^ 2) = (R / s) * (f R / R - 1) := by
    field_simp
  rw [heq, abs_mul]
  have hg : |R / s| ≤ C := by
    have := h₁ s ⟨hs.1, hsa⟩
    have hpos : 0 ≤ R / s := (div_pos hR.1 hs1.1).le
    rw [abs_of_nonneg hpos]
    linarith [(abs_le.1 this).2]
  have hRη : |R| < η := h₂ s ⟨hs.1, hsb⟩
  have hk := hratio (show R ∈ Ioi (0 : ℝ) from hR.1)
    (by rwa [Real.dist_eq, sub_zero])
  rw [Real.dist_eq] at hk
  calc |R / s| * |f R / R - 1| ≤ C * (ε / C) :=
        mul_le_mul hg hk.le (abs_nonneg _) hC.le
    _ = ε := by field_simp

end RotationalProfile

namespace RotationalDiskData

variable {M : Type*} [MetricSpace M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {F : IsometricFilling M}

/-- **A rotationally symmetric disk filling from its chart and profile alone.** -/
def ofProfile (Ψ : ℂ → M) (f : ℝ → ℝ) (hf : RotationalProfile f)
    (Ψ_cont : ContinuousOn Ψ (closedBall 0 1)) (Ψ_inj : InjOn Ψ (ball 0 1))
    (Ψ_bdry : ∀ θ : ℝ, Ψ (Circle.exp θ) = F.ι (θ : Circle2Pi))
    (Ψ_center : HasMetricNormAt Ψ (fun v => ‖v‖) 0)
    (Ψ_polar : ∀ p ∈ ball (0 : ℂ) 1, p ≠ 0 → HasMetricNormAt Ψ (rotNorm f p) p) :
    RotationalDiskData F where
  Ψ := Ψ
  f := f
  R := isoRadius f
  c := centre f
  Ψ_cont := Ψ_cont
  Ψ_inj := Ψ_inj
  Ψ_bdry := Ψ_bdry
  Ψ_center := Ψ_center
  Ψ_polar := Ψ_polar
  f_pos := fun r hr => hf.pos r ⟨hr.1, hr.2.le⟩
  f_cont := hf.cont.mono Ioo_subset_Ioc_self
  R_cont := hf.isoRadius_continuous.continuousOn
  R_zero := hf.isoRadius_zero
  R_one := hf.isoRadius_one
  R_mono := hf.isoRadius_strictMonoOn
  R_ode := fun _ hs => hf.isoRadius_hasStrictDerivAt hs
  c_pos := (centre_pos (f := f))
  g_lim := hf.g_lim
  g_deriv := hf.g_deriv

/-- **Gromov's bound for rotationally symmetric disk fillings**, from the polar metric
`dr² + f(r)² dφ²` alone. -/
theorem eight_le_of_rotationalProfile (Ψ : ℂ → M) (f : ℝ → ℝ) (hf : RotationalProfile f)
    (Ψ_cont : ContinuousOn Ψ (closedBall 0 1)) (Ψ_inj : InjOn Ψ (ball 0 1))
    (Ψ_bdry : ∀ θ : ℝ, Ψ (Circle.exp θ) = F.ι (θ : Circle2Pi))
    (Ψ_center : HasMetricNormAt Ψ (fun v => ‖v‖) 0)
    (Ψ_polar : ∀ p ∈ ball (0 : ℂ) 1, p ≠ 0 → HasMetricNormAt Ψ (rotNorm f p) p) :
    (8 : ENNReal) ≤ Measure.hausdorffMeasure 2 (univ : Set M) :=
  (ofProfile Ψ f hf Ψ_cont Ψ_inj Ψ_bdry Ψ_center Ψ_polar).eight_le

end RotationalDiskData

end
