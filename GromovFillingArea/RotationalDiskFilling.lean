/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.RadialOrigin
public import GromovFillingArea.CapExcessSymmetricBound

/-!
# Rotationally symmetric disk fillings are conformal disk fillings

`RotationalDiskData F` describes a filling `M` parametrized by the closed unit disk through
`Ψ`, carrying the rotationally symmetric metric `dr² + f(r)² dφ²` in polar coordinates
(`Ψ_polar`), Euclidean to first order at the centre (`Ψ_center`), together with an
**isothermal radius** `R`: an increasing homeomorphism of `[0, 1]` solving
`R' (s) = f (R s) / s`, with `R (s) / s → c > 0` and `s (R (s) / s)' → 0` at `0`.

`RotationalDiskData.isRadialConformalDiskFilling`: `Ψ ∘ T` with `T w = (R ‖w‖ / ‖w‖) • w` is a
conformal parametrization with the radial factor `f (R s) / s` (and `c` at the centre).
Hence (`RotationalDiskData.eight_le`) `8 ≤ μH[2] univ`, and, for finite area,
`4 ≤ mean_ball + totalCapDeficit`.
-/

open Metric Filter Topology Set
open MetricChainRule RadialIsothermal RadialOrigin

@[expose] public section

noncomputable section

variable {M : Type*} [MetricSpace M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]

/-- A rotationally symmetric disk filling with an isothermal radius. -/
structure RotationalDiskData (F : IsometricFilling M) where
  Ψ : ℂ → M
  f : ℝ → ℝ
  R : ℝ → ℝ
  c : ℝ
  Ψ_cont : ContinuousOn Ψ (closedBall 0 1)
  Ψ_inj : InjOn Ψ (ball 0 1)
  Ψ_bdry : ∀ θ : ℝ, Ψ (Circle.exp θ) = F.ι (θ : Circle2Pi)
  Ψ_center : HasMetricNormAt Ψ (fun v => ‖v‖) 0
  Ψ_polar : ∀ p ∈ ball (0 : ℂ) 1, p ≠ 0 → HasMetricNormAt Ψ (rotNorm f p) p
  f_pos : ∀ r ∈ Ioo (0 : ℝ) 1, 0 < f r
  f_cont : ContinuousOn f (Ioo 0 1)
  R_cont : ContinuousOn R (Icc 0 1)
  R_zero : R 0 = 0
  R_one : R 1 = 1
  R_mono : StrictMonoOn R (Icc 0 1)
  R_ode : ∀ s ∈ Ioo (0 : ℝ) 1, HasStrictDerivAt R (f (R s) / s) s
  c_pos : 0 < c
  g_lim : ∀ ε > 0, ∃ δ > 0, ∀ s ∈ Ioo 0 δ, |R s / s - c| ≤ ε
  g_deriv : ∀ ε > 0, ∃ δ > 0, ∀ s ∈ Ioo 0 δ,
    DifferentiableAt ℝ (fun t => R t / t) s ∧ |s * deriv (fun t => R t / t) s| ≤ ε

namespace RotationalDiskData

variable {F : IsometricFilling M} (D : RotationalDiskData F)

theorem R_mem_Ioo {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) : D.R s ∈ Ioo (0 : ℝ) 1 := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hs' : s ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hs
  exact ⟨D.R_zero ▸ D.R_mono h0 hs' hs.1, D.R_one ▸ D.R_mono hs' h1 hs.2⟩

theorem R_nonneg {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : 0 ≤ D.R s := by
  rcases hs.1.eq_or_lt with rfl | h
  · rw [D.R_zero]
  rcases hs.2.eq_or_lt with rfl | h'
  · rw [D.R_one]; exact zero_le_one
  exact (D.R_mem_Ioo ⟨h, h'⟩).1.le

theorem R_le_one {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : D.R s ≤ 1 := by
  rcases hs.2.eq_or_lt with rfl | h'
  · rw [D.R_one]
  exact D.R_one ▸ (D.R_mono.lt_iff_lt hs ⟨zero_le_one, le_rfl⟩).2 h' |>.le

/-- `‖T y‖ = R ‖y‖` on the closed disk. -/
theorem norm_radialMap_eq {y : ℂ} (hy : ‖y‖ ≤ 1) : ‖radialMap D.R y‖ = D.R ‖y‖ := by
  rcases (norm_nonneg y).eq_or_lt with h | h
  · have : y = 0 := norm_eq_zero.1 h.symm
    simp [this, radialMap, D.R_zero]
  rw [radialMap, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg (D.R_nonneg ⟨h.le, hy⟩) h.le)]
  field_simp

theorem radialMap_zero : radialMap D.R 0 = 0 := by simp [radialMap]

theorem mapsTo_closedBall : MapsTo (radialMap D.R) (closedBall 0 1) (closedBall 0 1) := by
  intro y hy
  rw [mem_closedBall_zero_iff] at hy ⊢
  rw [D.norm_radialMap_eq hy]
  exact D.R_le_one ⟨norm_nonneg _, hy⟩

theorem mapsTo_ball : MapsTo (radialMap D.R) (ball 0 1) (ball 0 1) := by
  intro y hy
  rw [mem_ball_zero_iff] at hy ⊢
  rw [D.norm_radialMap_eq hy.le]
  rcases (norm_nonneg y).eq_or_lt with h | h
  · rw [← h, D.R_zero]; exact zero_lt_one
  exact (D.R_mem_Ioo ⟨h, hy⟩).2

theorem continuousOn_radialMap : ContinuousOn (radialMap D.R) (closedBall 0 1) := by
  intro y hy
  rw [mem_closedBall_zero_iff] at hy
  rcases eq_or_ne y 0 with rfl | hy0
  · rw [ContinuousWithinAt, D.radialMap_zero, tendsto_zero_iff_norm_tendsto_zero]
    have hR : Tendsto (fun x : ℂ => D.R ‖x‖) (𝓝[closedBall 0 1] 0) (𝓝 0) := by
      have h := (D.R_cont (0 : ℝ) ⟨le_rfl, zero_le_one⟩).tendsto.comp
        (tendsto_nhdsWithin_iff.2
          ⟨(continuous_norm.tendsto' (0 : ℂ) (0 : ℝ) norm_zero).mono_left nhdsWithin_le_nhds,
            eventually_nhdsWithin_of_forall fun x hx =>
              ⟨norm_nonneg x, mem_closedBall_zero_iff.1 hx⟩⟩)
      rwa [D.R_zero] at h
    refine hR.congr' (eventually_nhdsWithin_of_forall fun x hx => ?_)
    exact (D.norm_radialMap_eq (mem_closedBall_zero_iff.1 hx)).symm
  · have hn : ContinuousWithinAt (fun x : ℂ => ‖x‖) (closedBall 0 1) y :=
      continuous_norm.continuousWithinAt
    have hRn : ContinuousWithinAt (fun x : ℂ => D.R ‖x‖) (closedBall 0 1) y :=
      (D.R_cont ‖y‖ ⟨norm_nonneg _, hy⟩).comp hn fun x hx =>
        ⟨norm_nonneg x, mem_closedBall_zero_iff.1 hx⟩
    exact ((hRn.div hn (norm_ne_zero_iff.2 hy0)).smul continuousWithinAt_id)

theorem injOn_radialMap : InjOn (radialMap D.R) (ball 0 1) := by
  intro x hx y hy hxy
  have hx1 := mem_ball_zero_iff.1 hx
  have hy1 := mem_ball_zero_iff.1 hy
  have hn : D.R ‖x‖ = D.R ‖y‖ := by
    rw [← D.norm_radialMap_eq hx1.le, ← D.norm_radialMap_eq hy1.le, hxy]
  have hnorm : ‖x‖ = ‖y‖ :=
    D.R_mono.injOn ⟨norm_nonneg _, hx1.le⟩ ⟨norm_nonneg _, hy1.le⟩ hn
  rcases (norm_nonneg x).eq_or_lt with h | h
  · have hx0 : x = 0 := norm_eq_zero.1 h.symm
    have hy0 : y = 0 := norm_eq_zero.1 (hnorm ▸ h).symm
    rw [hx0, hy0]
  have hpos : 0 < D.R ‖x‖ := (D.R_mem_Ioo ⟨h, hx1⟩).1
  have hc : D.R ‖x‖ / ‖x‖ ≠ 0 := (div_pos hpos h).ne'
  rw [radialMap, radialMap, ← hnorm] at hxy
  exact smul_right_injective ℂ hc hxy

/-- The radial conformal factor: `f (R s) / s` off the centre, `c` at it. -/
def factor (s : ℝ) : ℝ := if s = 0 then D.c else D.f (D.R s) / s

theorem factor_pos {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) : 0 < D.factor ‖w‖ := by
  unfold factor
  split_ifs with h
  · exact D.c_pos
  have hw1 := mem_ball_zero_iff.1 hw
  have hs : ‖w‖ ∈ Ioo (0 : ℝ) 1 := ⟨(norm_nonneg w).lt_of_ne (Ne.symm h), hw1⟩
  exact div_pos (D.f_pos _ (D.R_mem_Ioo hs)) hs.1

/-- `f (R s) / s = R s / s + s (R / id)' (s)`: the product rule for `R = s · (R s / s)`. -/
theorem factor_eq {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    (hd : DifferentiableAt ℝ (fun t => D.R t / t) s) :
    D.f (D.R s) / s = D.R s / s + s * deriv (fun t => D.R t / t) s := by
  have h1 : HasDerivAt (fun t => t * (D.R t / t)) (1 * (D.R s / s) +
      s * deriv (fun t => D.R t / t) s) s :=
    (hasDerivAt_id s).mul hd.hasDerivAt
  have h2 : (fun t => t * (D.R t / t)) =ᶠ[𝓝 s] D.R := by
    filter_upwards [lt_mem_nhds hs.1] with t ht
    field_simp
  have h3 := (h1.congr_of_eventuallyEq h2.symm).unique (D.R_ode s hs).hasDerivAt
  linarith

theorem continuousOn_factor : ContinuousOn (fun w : ℂ => D.factor ‖w‖) (ball 0 1) := by
  intro w hw
  have hw1 := mem_ball_zero_iff.1 hw
  apply ContinuousAt.continuousWithinAt
  rcases eq_or_ne w 0 with rfl | hw0
  · rw [ContinuousAt, Metric.tendsto_nhds_nhds]
    intro ε hε
    obtain ⟨δ₁, hδ₁, h₁⟩ := D.g_lim (ε / 3) (by positivity)
    obtain ⟨δ₂, hδ₂, h₂⟩ := D.g_deriv (ε / 3) (by positivity)
    refine ⟨min 1 (min δ₁ δ₂), lt_min one_pos (lt_min hδ₁ hδ₂), fun x hx => ?_⟩
    rw [dist_zero_right] at hx
    have hx1 : ‖x‖ < 1 := hx.trans_le (min_le_left _ _)
    have hxa : ‖x‖ < δ₁ := hx.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hxb : ‖x‖ < δ₂ := hx.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    simp only [norm_zero, factor, Real.dist_eq]
    split_ifs with h0
    · simpa using hε
    have hs : ‖x‖ ∈ Ioo (0 : ℝ) 1 := ⟨(norm_nonneg x).lt_of_ne (Ne.symm h0), hx1⟩
    obtain ⟨hd, hb⟩ := h₂ _ ⟨hs.1, hxb⟩
    have ha := h₁ _ ⟨hs.1, hxa⟩
    rw [D.factor_eq hs hd]
    calc |D.R ‖x‖ / ‖x‖ + ‖x‖ * deriv (fun t => D.R t / t) ‖x‖ - D.c|
        ≤ |D.R ‖x‖ / ‖x‖ - D.c| + |‖x‖ * deriv (fun t => D.R t / t) ‖x‖| := by
          rw [show D.R ‖x‖ / ‖x‖ + ‖x‖ * deriv (fun t => D.R t / t) ‖x‖ - D.c =
            (D.R ‖x‖ / ‖x‖ - D.c) + ‖x‖ * deriv (fun t => D.R t / t) ‖x‖ by ring]
          exact abs_add_le _ _
      _ ≤ ε / 3 + ε / 3 := add_le_add ha hb
      _ < ε := by linarith
  · have hs : ‖w‖ ∈ Ioo (0 : ℝ) 1 := ⟨norm_pos_iff.2 hw0, hw1⟩
    have hev : (fun x : ℂ => D.factor ‖x‖) =ᶠ[𝓝 w]
        fun x => D.f (D.R ‖x‖) / ‖x‖ := by
      filter_upwards [(continuous_norm.isOpen_preimage _ (isOpen_Ioi (a := (0 : ℝ)))).mem_nhds
        (show w ∈ (fun x : ℂ => ‖x‖) ⁻¹' Ioi 0 from norm_pos_iff.2 hw0)] with x hx
      simp [factor, (show ‖x‖ ≠ 0 from ne_of_gt hx)]
    refine ContinuousAt.congr ?_ hev.symm
    have hRc : ContinuousAt (fun x : ℂ => D.R ‖x‖) w :=
      (D.R_ode _ hs).hasDerivAt.continuousAt.comp continuous_norm.continuousAt
    have hfc : ContinuousAt D.f (D.R ‖w‖) :=
      D.f_cont.continuousAt (isOpen_Ioo.mem_nhds (D.R_mem_Ioo hs))
    exact (ContinuousAt.comp (f := fun x : ℂ => D.R ‖x‖) hfc hRc).div
      continuous_norm.continuousAt (norm_pos_iff.2 hw0).ne'

theorem conformal (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) :
    HasMetricNormAt (D.Ψ ∘ radialMap D.R) (fun v => D.factor ‖z‖ * ‖v‖) z := by
  rcases eq_or_ne z 0 with rfl | hz0
  · have h := radial_conformal_zero (g := fun t => D.R t / t) D.c_pos.le D.g_lim D.g_deriv
      D.Ψ_center
    exact (show HasMetricNormAt (D.Ψ ∘ radialMap D.R) (fun v => D.c * ‖v‖) 0 from h).congr
      fun v => by simp [factor]
  have hz1 := mem_ball_zero_iff.1 hz
  have hs : ‖z‖ ∈ Ioo (0 : ℝ) 1 := ⟨norm_pos_iff.2 hz0, hz1⟩
  have hRpos : 0 < D.R ‖z‖ := (D.R_mem_Ioo hs).1
  have hp0 : radialMap D.R z ≠ 0 := by
    rw [← norm_ne_zero_iff, D.norm_radialMap_eq hz1.le]; exact hRpos.ne'
  have h := radial_conformal_of_ne_zero hz0 (D.R_ode _ hs) hRpos rfl
    (div_pos (D.f_pos _ (D.R_mem_Ioo hs)) hs.1).le
    (D.Ψ_polar _ (D.mapsTo_ball hz) hp0)
  simpa [factor, hz0] using h

/-- **Rotationally symmetric disk fillings are radial conformal disk fillings.** -/
theorem isRadialConformalDiskFilling (D : RotationalDiskData F) :
    IsRadialConformalDiskFilling F := by
  refine ⟨D.Ψ ∘ radialMap D.R, D.factor, D.Ψ_cont.comp D.continuousOn_radialMap
    D.mapsTo_closedBall, D.Ψ_inj.comp D.injOn_radialMap D.mapsTo_ball,
    D.continuousOn_factor, fun w hw => D.factor_pos hw, fun z hz => D.conformal z hz,
    fun θ => ?_⟩
  have h1 : ‖((Circle.exp θ : Circle) : ℂ)‖ = 1 := by simp
  simp only [Function.comp_apply, radialMap, h1, D.R_one, div_one]
  rw [one_smul]
  exact D.Ψ_bdry θ

/-- **Gromov's bound for rotationally symmetric disk fillings.** -/
theorem eight_le (D : RotationalDiskData F) :
    (8 : ENNReal) ≤ MeasureTheory.Measure.hausdorffMeasure 2 (univ : Set M) :=
  eight_le_of_conformalDiskFilling D.isRadialConformalDiskFilling.isConformalDiskFilling

/-- **`4 ≤ mean_ball + totalCapDeficit`** for finite-area rotationally symmetric fillings. -/
theorem mean_ball_add_deficit_ge_four (D : RotationalDiskData F)
    (h_fin : MeasureTheory.Measure.hausdorffMeasure 2 (univ : Set M) ≠ ⊤) :
    4 ≤ (∫ θ : Circle2Pi, boundaryBallMeasureReal F θ ∂AddCircle.haarAddCircle) +
      totalCapDeficit F :=
  mean_ball_add_deficit_ge_four_of_radial D.isRadialConformalDiskFilling h_fin

end RotationalDiskData

end
