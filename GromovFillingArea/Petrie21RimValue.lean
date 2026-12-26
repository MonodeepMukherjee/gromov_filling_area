/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.Petrie21Anchors
public import GromovFillingArea.Petrie21Rim

/-!
# The twenty-one boundary distance functions on the circle

On the boundary circle, with the parameter `s = 42 t / π`, the function `anchor ι k` is half of
the piecewise linear function `Petrie21Rim.interpZ k` (`anchor_bpt`). So the boundary integrals of
the unit ramps of the actual distance functions add up to `obj8 / 8` (`anchor_boundary_total`).
-/

@[expose] public section

namespace Petrie21RimValue

open TorusAnchors hiding anchor anchors_anchor
open Petrie21Anchors Petrie21Calibration Petrie21Rim TorusBoundary Set MeasureTheory

/-- The circle distance to `0` at the point `π/42 (n + θ)`, in units of `π/42`. -/
theorem norm_coe_tent (n : ℤ) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    42 / Real.pi * ‖((Real.pi / 42 * (n + θ) : ℝ) : Circle2Pi)‖ =
      tentZ n + (tentZ (n + 1) - tentZ n) * θ := by
  have hπ := Real.pi_pos
  have h2π : (2 * Real.pi) ≠ 0 := by positivity
  have hred : ((Real.pi / 42 * (n + θ) : ℝ) : Circle2Pi) =
      ((Real.pi / 42 * ((n % 84 : ℤ) + θ) : ℝ) : Circle2Pi) := by
    have hn : (n : ℝ) = (n % 84 : ℤ) + 84 * (n / 84 : ℤ) := by
      exact_mod_cast (Int.emod_add_mul_ediv n 84).symm
    have he : Real.pi / 42 * (n + θ) =
        Real.pi / 42 * ((n % 84 : ℤ) + θ) + (n / 84 : ℤ) • (2 * Real.pi) := by
      rw [zsmul_eq_mul]
      conv_lhs => rw [hn]
      ring
    rw [he, AddCircle.coe_add, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero, add_zero]
  rw [hred]
  have hr0 : 0 ≤ n % 84 := Int.emod_nonneg n (by norm_num)
  have hr1 : n % 84 < 84 := Int.emod_lt_of_pos n (by norm_num)
  have ht1 : tentZ (n + 1) - tentZ n = if n % 84 < 42 then 1 else -1 := by
    unfold tentZ
    split_ifs <;> omega
  have ht0 : tentZ n = if n % 84 < 42 then n % 84 else 84 - n % 84 := by
    unfold tentZ
    split_ifs <;> omega
  have ht1' : (tentZ (n + 1) : ℝ) - tentZ n = ((if n % 84 < 42 then 1 else -1 : ℤ) : ℝ) := by
    exact_mod_cast ht1
  rw [ht1', ht0]
  generalize n % 84 = r at *
  have hr0' : (0 : ℝ) ≤ r := by exact_mod_cast hr0
  split_ifs with h
  · have hr : (r : ℝ) ≤ 41 := by exact_mod_cast (show r ≤ 41 by omega)
    have hnn : 0 ≤ Real.pi / 42 * (r + θ) := by positivity
    rw [(AddCircle.norm_coe_eq_abs_iff (2 * Real.pi) h2π).2, abs_of_nonneg hnn]
    · push_cast
      field_simp
    · rw [abs_of_nonneg hnn, abs_of_pos (by positivity)]
      nlinarith
  · have hr : (42 : ℝ) ≤ r := by exact_mod_cast (show 42 ≤ r by omega)
    have hr' : (r : ℝ) ≤ 83 := by exact_mod_cast (show r ≤ 83 by omega)
    have hshift : ((Real.pi / 42 * (r + θ) : ℝ) : Circle2Pi) =
        ((Real.pi / 42 * (r + θ) - 2 * Real.pi : ℝ) : Circle2Pi) := by
      rw [AddCircle.coe_sub, AddCircle.coe_period, sub_zero]
    have hneg : Real.pi / 42 * (r + θ) - 2 * Real.pi ≤ 0 := by nlinarith
    rw [hshift, (AddCircle.norm_coe_eq_abs_iff (2 * Real.pi) h2π).2, abs_of_nonpos hneg]
    · push_cast
      field_simp
      ring
    · rw [abs_of_nonpos hneg, abs_of_pos (by positivity)]
      nlinarith

/-- The circle distance in units of `π/42`, as the interpolated triangle wave. -/
theorem norm_coe_interp (k : ℤ) (s : ℝ) :
    42 / Real.pi * ‖((Real.pi / 42 * (s - 2 * k) : ℝ) : Circle2Pi)‖ = interpZ k s + 21 := by
  have h := norm_coe_tent (⌊s⌋ - 2 * k) (θ := s - ⌊s⌋) (by linarith [Int.floor_le s])
    (by linarith [Int.lt_floor_add_one s])
  have he : (((⌊s⌋ - 2 * k : ℤ) : ℝ) + (s - ⌊s⌋)) = s - 2 * k := by
    push_cast
    ring
  rw [he] at h
  rw [h, interpZ, uZ, uZ, show ⌊s⌋ + 1 - 2 * k = ⌊s⌋ - 2 * k + 1 by ring]
  push_cast
  ring

variable {M : Type*} [MetricSpace M]

/-- **Rim values.** On the circle, the boundary distance function is half the interpolated
wave. -/
theorem anchor_bpt {ι : Circle2Pi → M} (hι : Isometry ι) (k : ℕ) (s : ℝ) :
    anchor ι k (bpt ι (Real.pi / 42 * s)) = interpZ k s / 2 := by
  have h1 := norm_coe_interp k s
  have h2 := norm_coe_interp (k + 21) s
  have hd1 : dist (bpt ι (Real.pi / 42 * s)) (bpt ι (k * (Real.pi / 21))) =
      ‖((Real.pi / 42 * (s - 2 * (k : ℤ)) : ℝ) : Circle2Pi)‖ := by
    rw [bpt, bpt, hι.dist_eq, dist_eq_norm, ← AddCircle.coe_sub]
    congr 2
    push_cast
    ring
  have hd2 : dist (bpt ι (Real.pi / 42 * s)) (bpt ι (k * (Real.pi / 21) + Real.pi)) =
      ‖((Real.pi / 42 * (s - 2 * ((k : ℤ) + 21 : ℤ)) : ℝ) : Circle2Pi)‖ := by
    rw [bpt, bpt, hι.dist_eq, dist_eq_norm, ← AddCircle.coe_sub]
    congr 2
    push_cast
    ring
  -- the antipodal wave is the negative
  have hanti : ∀ m : ℤ, uZ (k + 21) m = -uZ k m := by
    intro m
    unfold uZ tentZ
    omega
  have h3 : interpZ (k + 21) s = -interpZ k s := by
    unfold interpZ
    rw [hanti, hanti]
    push_cast
    ring
  rw [h3] at h2
  rw [anchor, hd1, hd2]
  have e : ∀ x y : ℝ, 21 / 2 / Real.pi * (x - y) =
      (42 / Real.pi * x - 42 / Real.pi * y) / 4 := fun x y => by ring
  rw [e, h1, h2]
  ring

/-- **The boundary total of the actual distance functions.** -/
theorem anchor_boundary_total {ι : Circle2Pi → M} (hι : Isometry ι) :
    ∑ i ∈ Finset.range 21, ∑ j ∈ Finset.range 21, (if i < j then
      ∑ a ∈ Finset.range 22, ∑ b ∈ Finset.range 22, (wz (j - i) (mrg a) (mrg b) : ℝ) *
        ∫ t in (0 : ℝ)..2 * Real.pi, clampc ((a : ℤ) - 11) (anchor ι i (bpt ι t)) *
          deriv (fun t => clampc ((b : ℤ) - 11) (anchor ι j (bpt ι t))) t
      else 0) = (obj8 : ℝ) / 8 := by
  have hπ := Real.pi_pos
  rw [← boundary_total]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split_ifs
  · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    congr 1
    set c := Real.pi / 42 with hc
    have hc0 : 0 < c := by positivity
    set f : ℝ → ℝ := fun t => clampc ((a : ℤ) - 11) (anchor ι i (bpt ι t)) with hf
    set g : ℝ → ℝ := fun t => clampc ((b : ℤ) - 11) (anchor ι j (bpt ι t)) with hg
    have hfs : ∀ s, clampc ((a : ℤ) - 11) (interpZ i s / 2) = f (c * s) := fun s => by
      rw [hf]
      simp only [hc, anchor_bpt hι]
    have hgs : (fun s => clampc ((b : ℤ) - 11) (interpZ j s / 2)) = fun s => g (c * s) := by
      funext s
      rw [hg]
      simp only [hc, anchor_bpt hι]
    rw [hgs]
    simp only [hfs]
    have hder : ∀ s, deriv (fun s => g (c * s)) s = c * deriv g (c * s) := fun s => by
      rw [deriv_comp_mul_left c g s, smul_eq_mul]
    simp only [hder]
    have h := intervalIntegral.integral_comp_mul_left (a := 0) (b := 84)
      (fun t => f t * deriv g t) hc0.ne'
    have h84 : c * 84 = 2 * Real.pi := by
      rw [hc]
      ring
    rw [mul_zero, h84, smul_eq_mul] at h
    calc ∫ t in (0 : ℝ)..2 * Real.pi, f t * deriv g t
        = c * (c⁻¹ * ∫ t in (0 : ℝ)..2 * Real.pi, f t * deriv g t) := by
          rw [← mul_assoc, mul_inv_cancel₀ hc0.ne', one_mul]
      _ = c * ∫ s in (0 : ℝ)..84, f (c * s) * deriv g (c * s) := by rw [← h]
      _ = ∫ s in (0 : ℝ)..84, f (c * s) * (c * deriv g (c * s)) := by
          rw [← intervalIntegral.integral_const_mul]
          congr 1
          funext s
          ring
  · rfl

end Petrie21RimValue
