/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.ConformalHausdorffBridge
public import GromovFillingArea.HemisphereWitness

/-!
# `8 ≤ μH[2]` for metrics `ρ² g_round` on the round hemisphere

`ConformalHausdorffBridge` proves `8 ≤ μH[2]` for spaces conformally parametrized by the closed
unit disk (the stereographic chart). This module states and proves the bound directly on the
**round hemisphere** `Hemi ⊂ ℝ³` with its great-circle metric (`HemisphereWitness`).

* `stereo`, `hemiOf`: inverse stereographic projection `w ↦ (2w, 1 - |w|²) / (1 + |w|²)` of
  the closed unit disk onto `Hemi`; `hemiOf_exp`: it maps `e^{iθ}` to the boundary point `ι θ`.
* `norm_stereo_sub`: the exact **chordal identity**
  `‖S w₁ - S w₂‖ = 2 |w₁ - w₂| / √((1 + |w₁|²)(1 + |w₂|²))` on the closed disk.
* `hemiOf_conformal`: with `angle - chord ≤ angle³ / 24` this makes `hemiOf` metrically conformal
  with factor `roundLam w = 2 / (1 + |w|²)` (local bi-Lipschitz comparison, both directions).
* `pu_conformal_eight`: **any metric space `M` parametrized by the round hemisphere through a
  map that is metrically conformal with a continuous positive factor `ρ` (the metric
  `ρ² g_round`), injective on the open hemisphere, and with antipodal boundary points at
  distance `≥ π`, has `ENNReal.ofReal 8 ≤ μH[2] univ`.** The proof composes with `hemiOf` and runs
  the bridge chain: Pu's inequality by Crofton (`PuCrofton.conformal_hemisphere_area_ge_two_pi`)
  gives `∫ λ² ≥ 2π`, and the lower area formula, which rests on the planar isodiametric
  inequality (`IsodiametricPlane.planarIsodiametricInequality`), gives `μH[2] ≥ (4/π) ∫ λ²`.
* `eight_le_muH_hemi`: the round hemisphere itself has `8 ≤ μH[2]` (it was previously known
  to have `μH[2] ≥ 2π²/3`). Its true value is `8`; the upper bound is not formalized here.
* `hemisphereFactor`, `pu_conformal_eight_disk`: the same statement for the conformal length
  space `ConformalDisk` built from a factor `ρ` on the hemisphere.
-/

open MeasureTheory Set Real Filter Metric Topology InnerProductGeometry
open scoped ENNReal NNReal

@[expose] public section

noncomputable section

namespace PuConformalEight

open Hemisphere ConformalHausdorffBridge

/-! ### Inverse stereographic projection -/

/-- The denominator `1 + |w|²`. -/
def den (w : ℂ) : ℝ := 1 + ‖w‖ ^ 2

theorem den_pos (w : ℂ) : 0 < den w := by unfold den; positivity

theorem one_le_den (w : ℂ) : 1 ≤ den w := by unfold den; nlinarith [sq_nonneg ‖w‖]

theorem continuous_den : Continuous den :=
  continuous_const.add (continuous_norm.pow 2)

theorem sq_norm_eq (w : ℂ) : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; ring

/-- Inverse stereographic projection (with `|1 - |w|²|`, so it is total and lands in the closed
upper hemisphere; on the closed disk the absolute value is harmless). -/
def stereo (w : ℂ) : E3 :=
  !₂[2 * w.re / den w, 2 * w.im / den w, |1 - ‖w‖ ^ 2| / den w]

theorem stereo0 (w : ℂ) : stereo w 0 = 2 * w.re / den w := by simp [stereo]

theorem stereo1 (w : ℂ) : stereo w 1 = 2 * w.im / den w := by simp [stereo]

theorem stereo2 (w : ℂ) : stereo w 2 = |1 - ‖w‖ ^ 2| / den w := by simp [stereo]

theorem norm_stereo (w : ℂ) : ‖stereo w‖ = 1 := by
  refine eq_one_of_sq (norm_nonneg _) ?_
  rw [norm_sq_E3, stereo0, stereo1, stereo2, div_pow, div_pow, div_pow, sq_abs]
  have hd := den_pos w
  simp only [den, sq_norm_eq] at hd ⊢
  field_simp
  ring

/-- Inverse stereographic projection as a map into the round hemisphere. -/
def hemiOf (w : ℂ) : Hemi :=
  ⟨stereo w, norm_stereo w, by rw [stereo2]; exact div_nonneg (abs_nonneg _) (den_pos w).le⟩

theorem dist_hemiOf (w₁ w₂ : ℂ) :
    dist (hemiOf w₁) (hemiOf w₂) = angle (stereo w₁) (stereo w₂) := rfl

theorem one_sub_nonneg {w : ℂ} (h : ‖w‖ ≤ 1) : 0 ≤ 1 - ‖w‖ ^ 2 := by
  nlinarith [norm_nonneg w]

/-- **Chordal identity**, squared form. -/
theorem norm_stereo_sub_sq {w₁ w₂ : ℂ} (h₁ : ‖w₁‖ ≤ 1) (h₂ : ‖w₂‖ ≤ 1) :
    ‖stereo w₁ - stereo w₂‖ ^ 2 = 4 * ‖w₁ - w₂‖ ^ 2 / (den w₁ * den w₂) := by
  rw [norm_sq_E3]
  simp only [PiLp.sub_apply, stereo0, stereo1, stereo2]
  rw [abs_of_nonneg (one_sub_nonneg h₁), abs_of_nonneg (one_sub_nonneg h₂)]
  have hd₁ := den_pos w₁
  have hd₂ := den_pos w₂
  simp only [den, sq_norm_eq, Complex.sub_re, Complex.sub_im] at hd₁ hd₂ ⊢
  field_simp
  ring

/-- The chordal factor `2 / √((1 + |w₁|²)(1 + |w₂|²))`. -/
def cfac (p : ℂ × ℂ) : ℝ := 2 / √(den p.1 * den p.2)

theorem cfac_pos (p : ℂ × ℂ) : 0 < cfac p :=
  div_pos two_pos (Real.sqrt_pos.2 (mul_pos (den_pos _) (den_pos _)))

theorem cfac_le_two (p : ℂ × ℂ) : cfac p ≤ 2 :=
  div_le_self zero_le_two (Real.one_le_sqrt.2
    (one_le_mul_of_one_le_of_one_le (one_le_den _) (one_le_den _)))

theorem continuous_cfac : Continuous cfac :=
  continuous_const.div
    ((continuous_den.comp continuous_fst).mul (continuous_den.comp continuous_snd)).sqrt
    fun p => (Real.sqrt_pos.2 (mul_pos (den_pos _) (den_pos _))).ne'

/-- The round conformal factor `2 / (1 + |w|²)` of the stereographic chart. -/
def roundLam (w : ℂ) : ℝ := 2 / den w

theorem roundLam_pos (w : ℂ) : 0 < roundLam w := div_pos two_pos (den_pos w)

theorem continuous_roundLam : Continuous roundLam :=
  continuous_const.div continuous_den fun w => (den_pos w).ne'

theorem cfac_diag (z : ℂ) : cfac (z, z) = roundLam z := by
  rw [cfac, roundLam, Real.sqrt_mul_self (den_pos z).le]

/-- **Chordal identity.** -/
theorem norm_stereo_sub {w₁ w₂ : ℂ} (h₁ : ‖w₁‖ ≤ 1) (h₂ : ‖w₂‖ ≤ 1) :
    ‖stereo w₁ - stereo w₂‖ = cfac (w₁, w₂) * ‖w₁ - w₂‖ := by
  have hD : 0 < den w₁ * den w₂ := mul_pos (den_pos _) (den_pos _)
  rw [← Real.sqrt_sq (norm_nonneg (stereo w₁ - stereo w₂)), norm_stereo_sub_sq h₁ h₂]
  have hsq : 4 * ‖w₁ - w₂‖ ^ 2 / (den w₁ * den w₂) = (cfac (w₁, w₂) * ‖w₁ - w₂‖) ^ 2 := by
    rw [cfac, mul_pow, div_pow, Real.sq_sqrt hD.le]
    ring
  rw [hsq]
  exact Real.sqrt_sq (mul_nonneg (cfac_pos _).le (norm_nonneg _))

/-! ### Arc versus chord -/

theorem angle_sub_norm_le {x y : E3} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    angle x y - ‖x - y‖ ≤ angle x y ^ 3 / 24 := by
  rw [norm_sub_eq_two_mul_sin hx hy]
  have h := Real.sin_ge_sub_cube (by linarith [angle_nonneg x y] : 0 ≤ angle x y / 2)
  have hc : (angle x y / 2) ^ 3 = angle x y ^ 3 / 8 := by ring
  rw [hc] at h
  linarith

theorem dist_hemiOf_le {w₁ w₂ : ℂ} (h₁ : ‖w₁‖ ≤ 1) (h₂ : ‖w₂‖ ≤ 1) :
    dist (hemiOf w₁) (hemiOf w₂) ≤ 4 * ‖w₁ - w₂‖ := by
  rw [dist_hemiOf]
  have ha := angle_le_mul_norm_sub (norm_stereo w₁) (norm_stereo w₂)
  rw [norm_stereo_sub h₁ h₂] at ha
  have hc := cfac_le_two (w₁, w₂)
  have hn := norm_nonneg (w₁ - w₂)
  have hπ := Real.pi_le_four
  have h1 : π / 2 * (cfac (w₁, w₂) * ‖w₁ - w₂‖) ≤ 2 * (2 * ‖w₁ - w₂‖) :=
    mul_le_mul (by linarith) (mul_le_mul_of_nonneg_right hc hn)
      (mul_nonneg (cfac_pos _).le hn) zero_le_two
  linarith

theorem continuousOn_hemiOf : ContinuousOn hemiOf (closedBall (0 : ℂ) 1) := by
  have h : LipschitzOnWith (4 : ℝ≥0) hemiOf (closedBall (0 : ℂ) 1) := by
    refine LipschitzOnWith.of_dist_le_mul fun w₁ h₁ w₂ h₂ => ?_
    rw [mem_closedBall_zero_iff] at h₁ h₂
    rw [dist_eq_norm w₁ w₂]
    exact_mod_cast dist_hemiOf_le h₁ h₂
  exact h.continuousOn

/-- `hemiOf` is continuous on all of `ℂ` (angle `≤ (π/2)` chord). -/
theorem continuous_hemiOf : Continuous hemiOf := by
  have h0 : Continuous fun w => stereo w 0 := by
    simp only [stereo0]
    exact (continuous_const.mul Complex.continuous_re).div continuous_den
      fun w => (den_pos w).ne'
  have h1 : Continuous fun w => stereo w 1 := by
    simp only [stereo1]
    exact (continuous_const.mul Complex.continuous_im).div continuous_den
      fun w => (den_pos w).ne'
  have h2 : Continuous fun w => stereo w 2 := by
    simp only [stereo2]
    exact (continuous_const.sub (continuous_norm.pow 2)).abs.div continuous_den
      fun w => (den_pos w).ne'
  refine continuous_iff_continuousAt.2 fun b => ?_
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  have hb : ∀ a, dist (hemiOf a) (hemiOf b) ≤ π / 2 * (|stereo a 0 - stereo b 0| +
      |stereo a 1 - stereo b 1| + |stereo a 2 - stereo b 2|) := by
    intro a
    rw [dist_hemiOf]
    have ha := angle_le_mul_norm_sub (norm_stereo a) (norm_stereo b)
    have hs := norm_le_sum_abs (stereo a - stereo b)
    simp only [PiLp.sub_apply] at hs
    nlinarith [Real.pi_pos]
  refine squeeze_zero (fun _ => dist_nonneg) hb ?_
  have e0 : Continuous fun t => |stereo t 0 - stereo b 0| := (h0.sub continuous_const).abs
  have e1 : Continuous fun t => |stereo t 1 - stereo b 1| := (h1.sub continuous_const).abs
  have e2 : Continuous fun t => |stereo t 2 - stereo b 2| := (h2.sub continuous_const).abs
  have hcont : Continuous fun t => π / 2 * (|stereo t 0 - stereo b 0| +
      |stereo t 1 - stereo b 1| + |stereo t 2 - stereo b 2|) :=
    continuous_const.mul ((e0.add e1).add e2)
  have ht := hcont.tendsto b
  simpa using ht

/-- **`hemiOf` is metrically conformal with factor `roundLam`** at every point, for pairs of
points of the closed disk. -/
theorem hemiOf_conformal (z : ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ w₁ w₂ : ℂ, ‖w₁‖ ≤ 1 → ‖w₂‖ ≤ 1 → w₁ ∈ ball z δ → w₂ ∈ ball z δ →
      |dist (hemiOf w₁) (hemiOf w₂) - roundLam z * ‖w₁ - w₂‖| ≤ ε * ‖w₁ - w₂‖ := by
  obtain ⟨δ₁, hδ₁, hc⟩ := Metric.continuous_iff.1 continuous_cfac (z, z) (ε / 2) (by positivity)
  refine ⟨min δ₁ (min 1 (ε / 32)), by positivity, fun w₁ w₂ h₁ h₂ hw₁ hw₂ => ?_⟩
  rw [mem_ball] at hw₁ hw₂
  have hδa : min δ₁ (min 1 (ε / 32)) ≤ δ₁ := min_le_left _ _
  have hδb : min δ₁ (min 1 (ε / 32)) ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hδc : min δ₁ (min 1 (ε / 32)) ≤ ε / 32 := (min_le_right _ _).trans (min_le_right _ _)
  have hpair : dist (w₁, w₂) (z, z) < δ₁ := by
    rw [Prod.dist_eq]; exact max_lt (by linarith) (by linarith)
  have hcl := hc (w₁, w₂) hpair
  rw [Real.dist_eq, cfac_diag] at hcl
  have hΔ0 : 0 ≤ ‖w₁ - w₂‖ := norm_nonneg _
  have hΔ : ‖w₁ - w₂‖ ≤ 2 * min δ₁ (min 1 (ε / 32)) := by
    have := dist_triangle_right w₁ w₂ z
    rw [dist_eq_norm] at this
    linarith
  have hch := norm_stereo_sub h₁ h₂
  have hθc := angle_sub_norm_le (norm_stereo w₁) (norm_stereo w₂)
  have hcθ := norm_sub_le_angle (norm_stereo w₁) (norm_stereo w₂)
  have hθ0 : 0 ≤ angle (stereo w₁) (stereo w₂) := angle_nonneg _ _
  have hθ4 : angle (stereo w₁) (stereo w₂) ≤ 4 * ‖w₁ - w₂‖ := by
    have := dist_hemiOf_le h₁ h₂
    rwa [dist_hemiOf] at this
  rw [hch] at hθc hcθ
  have hcube : angle (stereo w₁) (stereo w₂) ^ 3 ≤ (4 * ‖w₁ - w₂‖) ^ 3 :=
    pow_le_pow_left₀ hθ0 hθ4 3
  have hΔ2 : ‖w₁ - w₂‖ ^ 2 ≤ ε / 8 := by nlinarith
  have hcube' : angle (stereo w₁) (stereo w₂) ^ 3 / 24 ≤ ε / 3 * ‖w₁ - w₂‖ := by nlinarith
  have hcl2 := abs_le.1 hcl.le
  have hlo := mul_le_mul_of_nonneg_right hcl2.1 hΔ0
  have hhi := mul_le_mul_of_nonneg_right hcl2.2 hΔ0
  rw [dist_hemiOf, abs_le]
  constructor
  · nlinarith
  · nlinarith

/-- On the open disk `hemiOf` lands in the open upper hemisphere. -/
theorem hemiOf_two_pos {w : ℂ} (h : ‖w‖ < 1) : 0 < (hemiOf w).1 2 := by
  change 0 < stereo w 2
  rw [stereo2]
  refine div_pos (abs_pos.2 ?_) (den_pos w)
  nlinarith [norm_nonneg w]

theorem hemiOf_injective {w₁ w₂ : ℂ} (h₁ : ‖w₁‖ ≤ 1) (h₂ : ‖w₂‖ ≤ 1)
    (h : hemiOf w₁ = hemiOf w₂) : w₁ = w₂ := by
  have hs : stereo w₁ = stereo w₂ := congrArg Subtype.val h
  have h0 := norm_stereo_sub h₁ h₂
  rw [hs, sub_self, norm_zero] at h0
  have := (mul_eq_zero.1 h0.symm).resolve_left (cfac_pos _).ne'
  exact sub_eq_zero.1 (norm_eq_zero.1 this)

theorem hemiOf_exp (t : ℝ) : hemiOf (Circle.exp t) = ι (t : Circle2Pi) := by
  apply Subtype.ext
  change stereo _ = lift _
  ext i
  fin_cases i <;>
    simp [stereo, den, lift, toCircle_coe, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im] <;> (try ring)

/-! ### The main theorem -/

/-- **Pu–Gromov `8 ≤ μH[2]` for metrics conformal to the round hemisphere.** Let `Φ` parametrize
a metric space `M` by the round hemisphere so that `Φ` is continuous, injective on the open
hemisphere, and metrically conformal with a continuous positive factor `ρ` (the metric
`ρ² g_round`), and so that antipodal boundary points are at distance `≥ π`. Then
`ENNReal.ofReal 8 ≤ μH[2] univ`, i.e. `Area ≥ 2π`. -/
theorem pu_conformal_eight {M : Type*} [MetricSpace M] [MeasurableSpace M] [BorelSpace M]
    (Φ : Hemi → M) (ρ : Hemi → ℝ) (hΦc : Continuous Φ)
    (hΦi : ∀ p q : Hemi, 0 < p.1 2 → 0 < q.1 2 → Φ p = Φ q → p = q)
    (hρc : Continuous ρ) (hρp : ∀ p : Hemi, 0 < ρ p)
    (hconf : ∀ p : Hemi, 0 < p.1 2 → ∀ ε > 0, ∃ δ > 0, ∀ q₁ q₂ : Hemi,
      dist q₁ p < δ → dist q₂ p < δ → |dist (Φ q₁) (Φ q₂) - ρ p * dist q₁ q₂| ≤ ε * dist q₁ q₂)
    (hanti : ∀ θ : ℝ, π ≤ dist (Φ (ι (θ : Circle2Pi))) (Φ (ι ((θ + π : ℝ) : Circle2Pi)))) :
    ENNReal.ofReal 8 ≤ μH[2] (univ : Set M) := by
  have hball : ∀ {w : ℂ}, w ∈ ball (0 : ℂ) 1 → ‖w‖ < 1 := fun h => mem_ball_zero_iff.1 h
  have key := eight_le_muH_of_conformal_antipodal (fun w => Φ (hemiOf w))
    (fun w => ρ (hemiOf w) * roundLam w)
    (hΦc.comp_continuousOn continuousOn_hemiOf)
    (fun w₁ h₁ w₂ h₂ h => hemiOf_injective (hball h₁).le (hball h₂).le
      (hΦi _ _ (hemiOf_two_pos (hball h₁)) (hemiOf_two_pos (hball h₂)) h))
    (((hρc.comp_continuousOn continuousOn_hemiOf).mul
      continuous_roundLam.continuousOn).mono ball_subset_closedBall)
    (fun w _ => mul_pos (hρp _) (roundLam_pos w))
    (fun z hz ε hε => by
      have hz1 := hball hz
      set p := hemiOf z
      have hp := hemiOf_two_pos hz1
      have hρ := hρp p
      have hl2 : roundLam z ≤ 2 := div_le_self zero_le_two (one_le_den z)
      obtain ⟨δΦ, hδΦ, hΦ⟩ := hconf p hp (ε / 8) (by positivity)
      have hε₂ : 0 < min 1 (ε / (2 * (ρ p + 1))) := by positivity
      obtain ⟨δh, hδh, hh⟩ := hemiOf_conformal z hε₂
      refine ⟨min (min δh (1 - ‖z‖)) (δΦ / 4), by
        have : 0 < 1 - ‖z‖ := by linarith
        positivity, fun w₁ hw₁ w₂ hw₂ => ?_⟩
      rw [mem_ball] at hw₁ hw₂
      have hd1 : min (min δh (1 - ‖z‖)) (δΦ / 4) ≤ δh :=
        (min_le_left _ _).trans (min_le_left _ _)
      have hd2 : min (min δh (1 - ‖z‖)) (δΦ / 4) ≤ 1 - ‖z‖ :=
        (min_le_left _ _).trans (min_le_right _ _)
      have hd3 : min (min δh (1 - ‖z‖)) (δΦ / 4) ≤ δΦ / 4 := min_le_right _ _
      have hn : ∀ w : ℂ, dist w z < min (min δh (1 - ‖z‖)) (δΦ / 4) → ‖w‖ ≤ 1 := by
        intro w hw
        have := norm_le_norm_add_norm_sub' w z
        have := norm_sub_rev w z
        rw [dist_eq_norm] at hw
        linarith
      have hnz : ‖z‖ ≤ 1 := hz1.le
      have hq : ∀ w : ℂ, dist w z < min (min δh (1 - ‖z‖)) (δΦ / 4) →
          dist (hemiOf w) p < δΦ := by
        intro w hw
        have h4 := dist_hemiOf_le (hn w hw) hnz
        rw [← dist_eq_norm] at h4
        have : 4 * dist w z < δΦ := by linarith
        linarith
      have hΦ' := hΦ _ _ (hq w₁ hw₁) (hq w₂ hw₂)
      have hh' := hh w₁ w₂ (hn w₁ hw₁) (hn w₂ hw₂) (by rw [mem_ball]; linarith)
        (by rw [mem_ball]; linarith)
      have h4 := dist_hemiOf_le (hn w₁ hw₁) (hn w₂ hw₂)
      set d := dist (hemiOf w₁) (hemiOf w₂)
      set Δ := ‖w₁ - w₂‖
      have hΔ0 : 0 ≤ Δ := norm_nonneg _
      have hsplit : |dist (Φ (hemiOf w₁)) (Φ (hemiOf w₂)) - ρ p * roundLam z * Δ| ≤
          |dist (Φ (hemiOf w₁)) (Φ (hemiOf w₂)) - ρ p * d| +
            ρ p * |d - roundLam z * Δ| := by
        have := abs_sub_le (dist (Φ (hemiOf w₁)) (Φ (hemiOf w₂))) (ρ p * d)
          (ρ p * roundLam z * Δ)
        rw [show ρ p * d - ρ p * roundLam z * Δ = ρ p * (d - roundLam z * Δ) by ring,
          abs_mul, abs_of_pos hρ] at this
        exact this
      have hε2 : min 1 (ε / (2 * (ρ p + 1))) ≤ ε / (2 * (ρ p + 1)) := min_le_right _ _
      have hρε : ρ p * (ε / (2 * (ρ p + 1))) ≤ ε / 2 := by
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith
      have hA : ε / 8 * d ≤ ε / 2 * Δ := by nlinarith
      have hB : ρ p * |d - roundLam z * Δ| ≤ ε / 2 * Δ := by
        calc ρ p * |d - roundLam z * Δ| ≤ ρ p * (min 1 (ε / (2 * (ρ p + 1))) * Δ) :=
              mul_le_mul_of_nonneg_left hh' hρ.le
          _ ≤ ρ p * (ε / (2 * (ρ p + 1)) * Δ) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hε2 hΔ0) hρ.le
          _ = ρ p * (ε / (2 * (ρ p + 1))) * Δ := by ring
          _ ≤ ε / 2 * Δ := mul_le_mul_of_nonneg_right hρε hΔ0
      linarith)
    (fun φ => by
      have h := hanti (φ - π / 2)
      rw [show φ - π / 2 + π = φ + π / 2 by ring] at h
      simpa only [hemiOf_exp] using h)
  calc ENNReal.ofReal 8 = 8 := by norm_num
    _ ≤ μH[2] (univ : Set M) := key

/-- `dist (ι θ) (ι (θ + π)) = π` on the round hemisphere. -/
theorem dist_ι_add_pi (θ : ℝ) :
    dist (ι (θ : Circle2Pi)) (ι ((θ + π : ℝ) : Circle2Pi)) = π := by
  rw [dist_ι, AddCircle.coe_add, circle2Pi_dist_add_pi]

/-- **The round hemisphere satisfies Gromov's bound: `8 ≤ μH[2](Hemi)`.** -/
theorem eight_le_muH_hemi : ENNReal.ofReal 8 ≤ μH[2] (univ : Set Hemi) :=
  pu_conformal_eight id (fun _ => 1) continuous_id (fun _ _ _ _ h => h) continuous_const
    (fun _ => one_pos)
    (fun _ _ ε hε => ⟨1, one_pos, fun q₁ q₂ _ _ => by
      simp only [id, one_mul, sub_self, abs_zero]
      exact mul_nonneg hε.le dist_nonneg⟩)
    (fun θ => (dist_ι_add_pi θ).ge)

/-! ### The conformal length space of a factor on the hemisphere -/

/-- The stereographic factor `ρ(S w) · 2 / (1 + |w|²)` of the metric `ρ² g_round`. -/
def hemisphereFactor (ρ : Hemi → ℝ) (hρc : Continuous ρ) (hρp : ∀ p, 0 < ρ p) :
    ConformalFactor where
  toFun w := ρ (hemiOf w) * roundLam w
  continuous := (hρc.comp continuous_hemiOf).mul continuous_roundLam
  pos w _ := mul_pos (hρp _) (roundLam_pos w)

/-- **`8 ≤ μH[2]` for the length space of `ρ² g_round`** (in the stereographic chart) under the
antipodal boundary condition, via `conformalHausdorffBridge`. -/
theorem pu_conformal_eight_disk (ρ : Hemi → ℝ) (hρc : Continuous ρ) (hρp : ∀ p, 0 < ρ p)
    (hanti : ∀ φ : ℝ, π ≤ cdist (hemisphereFactor ρ hρc hρp) (Circle.exp (φ - π / 2))
      (Circle.exp (φ + π / 2))) :
    ENNReal.ofReal 8 ≤ μH[2] (univ : Set (ConformalDisk (hemisphereFactor ρ hρc hρp))) := by
  calc ENNReal.ofReal 8 = 8 := by norm_num
    _ ≤ _ := conformalHausdorffBridge _ hanti

end PuConformalEight
