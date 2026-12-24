/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.TorusAnchors
public import GromovFillingArea.TorusRim

/-!
# The boundary distance functions on the circle

On the boundary circle, with the parameter `s = 12 t / π`, the function `anchor ι k` is the
piecewise-linear function `TorusRim.interpZ k` (`anchor_bpt`). So the boundary integrals of
the unit ramps of the actual distance functions add up to `obj2 / 2` (`anchor_boundary_total`).
-/

@[expose] public section

namespace TorusRimValue

open TorusAnchors TorusObjective TorusRim TorusBoundary Set MeasureTheory

/-- The circle distance to `0` at the point `π/12 (n + θ)`, in units of `π/12`. -/
theorem norm_coe_tent (n : ℤ) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    12 / Real.pi * ‖((Real.pi / 12 * (n + θ) : ℝ) : Circle2Pi)‖ =
      tentZ n + (tentZ (n + 1) - tentZ n) * θ := by
  have hπ := Real.pi_pos
  have h2π : (2 * Real.pi) ≠ 0 := by positivity
  have hred : ((Real.pi / 12 * (n + θ) : ℝ) : Circle2Pi) =
      ((Real.pi / 12 * ((n % 24 : ℤ) + θ) : ℝ) : Circle2Pi) := by
    have hn : (n : ℝ) = (n % 24 : ℤ) + 24 * (n / 24 : ℤ) := by
      exact_mod_cast (Int.emod_add_mul_ediv n 24).symm
    have he : Real.pi / 12 * (n + θ) =
        Real.pi / 12 * ((n % 24 : ℤ) + θ) + (n / 24 : ℤ) • (2 * Real.pi) := by
      rw [zsmul_eq_mul]
      conv_lhs => rw [hn]
      ring
    rw [he, AddCircle.coe_add, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero, add_zero]
  rw [hred]
  have hr0 : 0 ≤ n % 24 := Int.emod_nonneg n (by norm_num)
  have hr1 : n % 24 < 24 := Int.emod_lt_of_pos n (by norm_num)
  have ht1 : tentZ (n + 1) - tentZ n = if n % 24 < 12 then 1 else -1 := by
    unfold tentZ
    split_ifs <;> omega
  have ht0 : tentZ n = if n % 24 < 12 then n % 24 else 24 - n % 24 := by
    unfold tentZ
    split_ifs <;> omega
  have ht1' : (tentZ (n + 1) : ℝ) - tentZ n = ((if n % 24 < 12 then 1 else -1 : ℤ) : ℝ) := by
    exact_mod_cast ht1
  rw [ht1', ht0]
  generalize n % 24 = r at *
  have hr0' : (0 : ℝ) ≤ r := by exact_mod_cast hr0
  split_ifs with h
  · have hr : (r : ℝ) ≤ 11 := by exact_mod_cast (show r ≤ 11 by omega)
    have hnn : 0 ≤ Real.pi / 12 * (r + θ) := by positivity
    rw [(AddCircle.norm_coe_eq_abs_iff (2 * Real.pi) h2π).2, abs_of_nonneg hnn]
    · push_cast
      field_simp
    · rw [abs_of_nonneg hnn, abs_of_pos (by positivity)]
      nlinarith
  · have hr : (12 : ℝ) ≤ r := by exact_mod_cast (show 12 ≤ r by omega)
    have hr' : (r : ℝ) ≤ 23 := by exact_mod_cast (show r ≤ 23 by omega)
    have hshift : ((Real.pi / 12 * (r + θ) : ℝ) : Circle2Pi) =
        ((Real.pi / 12 * (r + θ) - 2 * Real.pi : ℝ) : Circle2Pi) := by
      rw [AddCircle.coe_sub, AddCircle.coe_period, sub_zero]
    have hneg : Real.pi / 12 * (r + θ) - 2 * Real.pi ≤ 0 := by nlinarith
    rw [hshift, (AddCircle.norm_coe_eq_abs_iff (2 * Real.pi) h2π).2, abs_of_nonpos hneg]
    · push_cast
      field_simp
      ring
    · rw [abs_of_nonpos hneg, abs_of_pos (by positivity)]
      nlinarith

/-- The circle distance in units of `π/12`, as the interpolated triangle wave. -/
theorem norm_coe_interp (k : ℤ) (s : ℝ) :
    12 / Real.pi * ‖((Real.pi / 12 * (s - k) : ℝ) : Circle2Pi)‖ = interpZ k s + 6 := by
  have h := norm_coe_tent (⌊s⌋ - k) (θ := s - ⌊s⌋) (by linarith [Int.floor_le s])
    (by linarith [Int.lt_floor_add_one s])
  have he : (((⌊s⌋ - k : ℤ) : ℝ) + (s - ⌊s⌋)) = s - k := by
    push_cast
    ring
  rw [he] at h
  rw [h, interpZ, uZ, uZ, show ⌊s⌋ + 1 - k = ⌊s⌋ - k + 1 by ring]
  push_cast
  ring

variable {M : Type*} [MetricSpace M]

/-- **Rim values.** On the circle, the boundary distance function is the interpolated wave. -/
theorem anchor_bpt {ι : Circle2Pi → M} (hι : Isometry ι) (k : ℕ) (s : ℝ) :
    anchor ι k (bpt ι (Real.pi / 12 * s)) = interpZ k s := by
  have hπ := Real.pi_pos
  have h1 := norm_coe_interp k s
  have h2 := norm_coe_interp (k + 12) s
  have hd1 : dist (bpt ι (Real.pi / 12 * s)) (bpt ι (k * (Real.pi / 12))) =
      ‖((Real.pi / 12 * (s - (k : ℤ)) : ℝ) : Circle2Pi)‖ := by
    rw [bpt, bpt, hι.dist_eq, dist_eq_norm, ← AddCircle.coe_sub]
    congr 2
    push_cast
    ring
  have hd2 : dist (bpt ι (Real.pi / 12 * s)) (bpt ι (k * (Real.pi / 12) + Real.pi)) =
      ‖((Real.pi / 12 * (s - ((k : ℤ) + 12 : ℤ)) : ℝ) : Circle2Pi)‖ := by
    rw [bpt, bpt, hι.dist_eq, dist_eq_norm, ← AddCircle.coe_sub]
    congr 2
    push_cast
    ring
  -- the antipodal wave is the negative
  have hanti : ∀ m : ℤ, uZ (k + 12) m = -uZ k m := by
    intro m
    unfold uZ tentZ
    omega
  have h3 : interpZ (k + 12) s = -interpZ k s := by
    unfold interpZ
    rw [hanti, hanti]
    push_cast
    ring
  rw [h3] at h2
  rw [anchor, hd1, hd2]
  have : 6 / Real.pi * (‖((Real.pi / 12 * (s - (k : ℤ)) : ℝ) : Circle2Pi)‖ -
      ‖((Real.pi / 12 * (s - ((k : ℤ) + 12 : ℤ)) : ℝ) : Circle2Pi)‖) =
      (12 / Real.pi * ‖((Real.pi / 12 * (s - (k : ℤ)) : ℝ) : Circle2Pi)‖ -
      12 / Real.pi * ‖((Real.pi / 12 * (s - ((k : ℤ) + 12 : ℤ)) : ℝ) : Circle2Pi)‖) / 2 := by ring
  rw [this, h1, h2]
  ring

/-- **The boundary total of the actual distance functions.** -/
theorem anchor_boundary_total {ι : Circle2Pi → M} (hι : Isometry ι) :
    ∑ i ∈ Finset.range 12, ∑ j ∈ Finset.range 12, (if i < j then
      ∑ a ∈ Finset.range 12, ∑ b ∈ Finset.range 12, (wtZ (j - i) a b : ℝ) *
        ∫ t in (0 : ℝ)..2 * Real.pi, clampc ((a : ℤ) - 6) (anchor ι i (bpt ι t)) *
          deriv (fun t => clampc ((b : ℤ) - 6) (anchor ι j (bpt ι t))) t
      else 0) = (obj2 : ℝ) / 2 := by
  have hπ := Real.pi_pos
  rw [← boundary_total]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split_ifs
  · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    congr 1
    set c := Real.pi / 12 with hc
    have hc0 : 0 < c := by positivity
    set f : ℝ → ℝ := fun t => clampc ((a : ℤ) - 6) (anchor ι i (bpt ι t)) with hf
    set g : ℝ → ℝ := fun t => clampc ((b : ℤ) - 6) (anchor ι j (bpt ι t)) with hg
    have hfs : ∀ s, clampc ((a : ℤ) - 6) (interpZ i s) = f (c * s) := fun s => by
      rw [hf]
      simp only [hc, anchor_bpt hι]
    have hgs : (fun s => clampc ((b : ℤ) - 6) (interpZ j s)) = fun s => g (c * s) := by
      funext s
      rw [hg]
      simp only [hc, anchor_bpt hι]
    rw [hgs]
    simp only [hfs]
    have hder : ∀ s, deriv (fun s => g (c * s)) s = c * deriv g (c * s) := fun s => by
      rw [deriv_comp_mul_left c g s, smul_eq_mul]
    simp only [hder]
    have h := intervalIntegral.integral_comp_mul_left (a := 0) (b := 24)
      (fun t => f t * deriv g t) hc0.ne'
    have h24 : c * 24 = 2 * Real.pi := by
      rw [hc]
      ring
    rw [mul_zero, h24, smul_eq_mul] at h
    calc ∫ t in (0 : ℝ)..2 * Real.pi, f t * deriv g t
        = c * (c⁻¹ * ∫ t in (0 : ℝ)..2 * Real.pi, f t * deriv g t) := by
          rw [← mul_assoc, mul_inv_cancel₀ hc0.ne', one_mul]
      _ = c * ∫ s in (0 : ℝ)..24, f (c * s) * deriv g (c * s) := by rw [← h]
      _ = ∫ s in (0 : ℝ)..24, f (c * s) * (c * deriv g (c * s)) := by
          rw [← intervalIntegral.integral_const_mul]
          congr 1
          funext s
          ring
  · rfl

end TorusRimValue
