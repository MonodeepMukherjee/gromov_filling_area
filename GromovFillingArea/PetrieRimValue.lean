/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.PetrieAnchors
public import GromovFillingArea.PetrieRim

/-!
# The nineteen boundary distance functions on the circle

On the boundary circle, with the parameter `s = 38 t / π`, the function `anchor ι k` is half of
the piecewise linear function `PetrieRim.interpZ k` (`anchor_bpt`). So the boundary integrals of
the unit ramps of the actual distance functions add up to `obj8 / 8` (`anchor_boundary_total`).
-/

@[expose] public section

namespace PetrieRimValue

open TorusAnchors hiding anchor anchors_anchor
open PetrieAnchors PetrieCalibration PetrieRim TorusBoundary Set MeasureTheory

/-- The circle distance to `0` at the point `π/38 (n + θ)`, in units of `π/38`. -/
theorem norm_coe_tent (n : ℤ) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    38 / Real.pi * ‖((Real.pi / 38 * (n + θ) : ℝ) : Circle2Pi)‖ =
      tentZ n + (tentZ (n + 1) - tentZ n) * θ := by
  have hπ := Real.pi_pos
  have h2π : (2 * Real.pi) ≠ 0 := by positivity
  have hred : ((Real.pi / 38 * (n + θ) : ℝ) : Circle2Pi) =
      ((Real.pi / 38 * ((n % 76 : ℤ) + θ) : ℝ) : Circle2Pi) := by
    have hn : (n : ℝ) = (n % 76 : ℤ) + 76 * (n / 76 : ℤ) := by
      exact_mod_cast (Int.emod_add_mul_ediv n 76).symm
    have he : Real.pi / 38 * (n + θ) =
        Real.pi / 38 * ((n % 76 : ℤ) + θ) + (n / 76 : ℤ) • (2 * Real.pi) := by
      rw [zsmul_eq_mul]
      conv_lhs => rw [hn]
      ring
    rw [he, AddCircle.coe_add, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero, add_zero]
  rw [hred]
  have hr0 : 0 ≤ n % 76 := Int.emod_nonneg n (by norm_num)
  have hr1 : n % 76 < 76 := Int.emod_lt_of_pos n (by norm_num)
  have ht1 : tentZ (n + 1) - tentZ n = if n % 76 < 38 then 1 else -1 := by
    unfold tentZ
    split_ifs <;> omega
  have ht0 : tentZ n = if n % 76 < 38 then n % 76 else 76 - n % 76 := by
    unfold tentZ
    split_ifs <;> omega
  have ht1' : (tentZ (n + 1) : ℝ) - tentZ n = ((if n % 76 < 38 then 1 else -1 : ℤ) : ℝ) := by
    exact_mod_cast ht1
  rw [ht1', ht0]
  generalize n % 76 = r at *
  have hr0' : (0 : ℝ) ≤ r := by exact_mod_cast hr0
  split_ifs with h
  · have hr : (r : ℝ) ≤ 37 := by exact_mod_cast (show r ≤ 37 by omega)
    have hnn : 0 ≤ Real.pi / 38 * (r + θ) := by positivity
    rw [(AddCircle.norm_coe_eq_abs_iff (2 * Real.pi) h2π).2, abs_of_nonneg hnn]
    · push_cast
      field_simp
    · rw [abs_of_nonneg hnn, abs_of_pos (by positivity)]
      nlinarith
  · have hr : (38 : ℝ) ≤ r := by exact_mod_cast (show 38 ≤ r by omega)
    have hr' : (r : ℝ) ≤ 75 := by exact_mod_cast (show r ≤ 75 by omega)
    have hshift : ((Real.pi / 38 * (r + θ) : ℝ) : Circle2Pi) =
        ((Real.pi / 38 * (r + θ) - 2 * Real.pi : ℝ) : Circle2Pi) := by
      rw [AddCircle.coe_sub, AddCircle.coe_period, sub_zero]
    have hneg : Real.pi / 38 * (r + θ) - 2 * Real.pi ≤ 0 := by nlinarith
    rw [hshift, (AddCircle.norm_coe_eq_abs_iff (2 * Real.pi) h2π).2, abs_of_nonpos hneg]
    · push_cast
      field_simp
      ring
    · rw [abs_of_nonpos hneg, abs_of_pos (by positivity)]
      nlinarith

/-- The circle distance in units of `π/38`, as the interpolated triangle wave. -/
theorem norm_coe_interp (k : ℤ) (s : ℝ) :
    38 / Real.pi * ‖((Real.pi / 38 * (s - 2 * k) : ℝ) : Circle2Pi)‖ = interpZ k s + 19 := by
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
    anchor ι k (bpt ι (Real.pi / 38 * s)) = interpZ k s / 2 := by
  have h1 := norm_coe_interp k s
  have h2 := norm_coe_interp (k + 19) s
  have hd1 : dist (bpt ι (Real.pi / 38 * s)) (bpt ι (k * (Real.pi / 19))) =
      ‖((Real.pi / 38 * (s - 2 * (k : ℤ)) : ℝ) : Circle2Pi)‖ := by
    rw [bpt, bpt, hι.dist_eq, dist_eq_norm, ← AddCircle.coe_sub]
    congr 2
    push_cast
    ring
  have hd2 : dist (bpt ι (Real.pi / 38 * s)) (bpt ι (k * (Real.pi / 19) + Real.pi)) =
      ‖((Real.pi / 38 * (s - 2 * ((k : ℤ) + 19 : ℤ)) : ℝ) : Circle2Pi)‖ := by
    rw [bpt, bpt, hι.dist_eq, dist_eq_norm, ← AddCircle.coe_sub]
    congr 2
    push_cast
    ring
  -- the antipodal wave is the negative
  have hanti : ∀ m : ℤ, uZ (k + 19) m = -uZ k m := by
    intro m
    unfold uZ tentZ
    omega
  have h3 : interpZ (k + 19) s = -interpZ k s := by
    unfold interpZ
    rw [hanti, hanti]
    push_cast
    ring
  rw [h3] at h2
  rw [anchor, hd1, hd2]
  have e : ∀ x y : ℝ, 19 / 2 / Real.pi * (x - y) =
      (38 / Real.pi * x - 38 / Real.pi * y) / 4 := fun x y => by ring
  rw [e, h1, h2]
  ring

/-- **The boundary total of the actual distance functions.** -/
theorem anchor_boundary_total {ι : Circle2Pi → M} (hι : Isometry ι) :
    ∑ i ∈ Finset.range 19, ∑ j ∈ Finset.range 19, (if i < j then
      ∑ a ∈ Finset.range 20, ∑ b ∈ Finset.range 20, (wz (j - i) (mrg a) (mrg b) : ℝ) *
        ∫ t in (0 : ℝ)..2 * Real.pi, clampc ((a : ℤ) - 10) (anchor ι i (bpt ι t)) *
          deriv (fun t => clampc ((b : ℤ) - 10) (anchor ι j (bpt ι t))) t
      else 0) = (obj8 : ℝ) / 8 := by
  have hπ := Real.pi_pos
  rw [← boundary_total]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split_ifs
  · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    congr 1
    set c := Real.pi / 38 with hc
    have hc0 : 0 < c := by positivity
    set f : ℝ → ℝ := fun t => clampc ((a : ℤ) - 10) (anchor ι i (bpt ι t)) with hf
    set g : ℝ → ℝ := fun t => clampc ((b : ℤ) - 10) (anchor ι j (bpt ι t)) with hg
    have hfs : ∀ s, clampc ((a : ℤ) - 10) (interpZ i s / 2) = f (c * s) := fun s => by
      rw [hf]
      simp only [hc, anchor_bpt hι]
    have hgs : (fun s => clampc ((b : ℤ) - 10) (interpZ j s / 2)) = fun s => g (c * s) := by
      funext s
      rw [hg]
      simp only [hc, anchor_bpt hι]
    rw [hgs]
    simp only [hfs]
    have hder : ∀ s, deriv (fun s => g (c * s)) s = c * deriv g (c * s) := fun s => by
      rw [deriv_comp_mul_left c g s, smul_eq_mul]
    simp only [hder]
    have h := intervalIntegral.integral_comp_mul_left (a := 0) (b := 76)
      (fun t => f t * deriv g t) hc0.ne'
    have h76 : c * 76 = 2 * Real.pi := by
      rw [hc]
      ring
    rw [mul_zero, h76, smul_eq_mul] at h
    calc ∫ t in (0 : ℝ)..2 * Real.pi, f t * deriv g t
        = c * (c⁻¹ * ∫ t in (0 : ℝ)..2 * Real.pi, f t * deriv g t) := by
          rw [← mul_assoc, mul_inv_cancel₀ hc0.ne', one_mul]
      _ = c * ∫ s in (0 : ℝ)..76, f (c * s) * deriv g (c * s) := by rw [← h]
      _ = ∫ s in (0 : ℝ)..76, f (c * s) * (c * deriv g (c * s)) := by
          rw [← intervalIntegral.integral_const_mul]
          congr 1
          funext s
          ring
  · rfl

end PetrieRimValue
