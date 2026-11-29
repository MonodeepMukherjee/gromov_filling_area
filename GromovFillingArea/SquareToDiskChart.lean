/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.DiskToSquareContraction

/-!
# Explicit Radial Disk-to-Square Map

`DiskToSquareContraction` shows that the coordinate map `z ↦ (re z, im z)` sends the
Euclidean disk `closedBall (0 : ℂ) R` onto the disk *inscribed* in the sup-square
`[-R, R]²`. This file writes down the radial rescaling that fixes this.

* `diskToSupSquare z` stretches `z` along its own ray by `‖z‖ / max |re z| |im z|`.
* `diskToSupSquare_norm_eq`: `‖diskToSupSquare z‖ = ‖z‖`, with the sup norm on the left
  and the Euclidean norm on the right. Every Euclidean circle of radius `ρ` goes onto the
  boundary of the sup-square of radius `ρ`.
* `supSquareToDisk` is the explicit radial inverse, and
  `diskToSupSquare_supSquareToDisk` / `supSquareToDisk_diskToSupSquare` show the two maps
  are mutually inverse bijections `ℂ ≃ (Fin 2 → ℝ)`.
* `diskToSupSquare_mapsTo_closedBall` and `diskToSupSquare_surjOn_closedBall`: the map
  sends `closedBall (0 : ℂ) R` into, and onto, the sup-ball `closedBall 0 R`.

The map is not Lipschitz-`1` (it stretches the diagonal directions by `√2`), so it does
not by itself transfer area bounds. It only records the exact radial correspondence.
-/

open Metric Set

@[expose] public section

noncomputable section

/-- The radial disk-to-sup-square map: `0 ↦ 0`, otherwise
`z ↦ (‖z‖ / max |re z| |im z|) • (re z, im z)`. -/
def diskToSupSquare (z : ℂ) : Fin 2 → ℝ :=
  if z = 0 then 0 else
    ![(‖z‖ / max |z.re| |z.im|) * z.re, (‖z‖ / max |z.re| |z.im|) * z.im]

/-- The radial sup-square-to-disk map: `0 ↦ 0`, otherwise
`v ↦ (‖v‖ / √(v₀² + v₁²)) • (v₀ + v₁ i)`. -/
def supSquareToDisk (v : Fin 2 → ℝ) : ℂ :=
  if v = 0 then 0 else
    ((‖v‖ / Real.sqrt (v 0 ^ 2 + v 1 ^ 2) : ℝ) : ℂ) * ⟨v 0, v 1⟩

/-- Unfolding `diskToSupSquare` away from `0` (helper). -/
theorem diskToSupSquare_of_ne {z : ℂ} (hz : z ≠ 0) : diskToSupSquare z =
    ![(‖z‖ / max |z.re| |z.im|) * z.re, (‖z‖ / max |z.re| |z.im|) * z.im] := by
  simp [diskToSupSquare, hz]

/-- Unfolding `supSquareToDisk` away from `0` (helper). -/
theorem supSquareToDisk_of_ne {v : Fin 2 → ℝ} (hv : v ≠ 0) : supSquareToDisk v =
    ((‖v‖ / Real.sqrt (v 0 ^ 2 + v 1 ^ 2) : ℝ) : ℂ) * ⟨v 0, v 1⟩ := by
  simp [supSquareToDisk, hv]

/-- The sup norm on `Fin 2 → ℝ` is `max |v 0| |v 1|` (helper). -/
theorem norm_fin_two_eq_max (v : Fin 2 → ℝ) : ‖v‖ = max |v 0| |v 1| := by
  apply le_antisymm
  · refine (pi_norm_le_iff_of_nonneg (le_max_of_le_left (abs_nonneg _))).2 fun i => ?_
    fin_cases i
    · exact (Real.norm_eq_abs _).trans_le (le_max_left _ _)
    · exact (Real.norm_eq_abs _).trans_le (le_max_right _ _)
  · refine max_le ?_ ?_
    · exact (Real.norm_eq_abs (v 0)).symm.trans_le (norm_le_pi_norm v 0)
    · exact (Real.norm_eq_abs (v 1)).symm.trans_le (norm_le_pi_norm v 1)

/-- The sup norm of `![a, b]` is `max |a| |b|` (helper). -/
theorem norm_vecCons_two (a b : ℝ) : ‖(![a, b] : Fin 2 → ℝ)‖ = max |a| |b| := by
  rw [norm_fin_two_eq_max]
  simp

/-- For `z ≠ 0`, `max |re z| |im z| > 0` (helper). -/
theorem max_abs_re_im_pos {z : ℂ} (hz : z ≠ 0) : 0 < max |z.re| |z.im| := by
  by_contra h
  push Not at h
  have hre : z.re = 0 := abs_nonpos_iff.mp ((le_max_left _ _).trans h)
  have him : z.im = 0 := abs_nonpos_iff.mp ((le_max_right _ _).trans h)
  exact hz (Complex.ext hre him)

/-- For a scale `0 ≤ c`, `max |c a| |c b| = c * max |a| |b|` (helper). -/
theorem max_abs_mul_of_nonneg {c : ℝ} (hc : 0 ≤ c) (a b : ℝ) :
    max |c * a| |c * b| = c * max |a| |b| := by
  rw [abs_mul, abs_mul, abs_of_nonneg hc, mul_max_of_nonneg _ _ hc]

/-- **Theorem 1 (`diskToSupSquare` is a sup-norm/Euclidean-norm isometry on radii):**
for every `z : ℂ`, the sup norm of `diskToSupSquare z` equals `‖z‖`. -/
theorem diskToSupSquare_norm_eq (z : ℂ) : ‖diskToSupSquare z‖ = ‖z‖ := by
  by_cases hz : z = 0
  · simp [diskToSupSquare, hz]
  · have hm := max_abs_re_im_pos hz
    have hc : 0 ≤ ‖z‖ / max |z.re| |z.im| := div_nonneg (norm_nonneg z) hm.le
    rw [diskToSupSquare_of_ne hz, norm_vecCons_two, max_abs_mul_of_nonneg hc,
      div_mul_cancel₀ _ hm.ne']

/-- The Euclidean norm of `⟨a, b⟩ : ℂ` is `√(a² + b²)` (helper). -/
theorem norm_mk_eq_sqrt (a b : ℝ) : ‖(⟨a, b⟩ : ℂ)‖ = Real.sqrt (a ^ 2 + b ^ 2) := by
  rw [Complex.norm_def, Complex.normSq_mk]
  ring_nf

/-- **Lemma (`supSquareToDisk` preserves radii):** `‖supSquareToDisk v‖ = ‖v‖`. -/
theorem supSquareToDisk_norm_eq (v : Fin 2 → ℝ) : ‖supSquareToDisk v‖ = ‖v‖ := by
  by_cases hv : v = 0
  · simp [supSquareToDisk, hv]
  · have he : 0 < Real.sqrt (v 0 ^ 2 + v 1 ^ 2) := by
      rw [← norm_mk_eq_sqrt]
      refine norm_pos_iff.mpr fun h => hv ?_
      have h0 : v 0 = 0 := congrArg Complex.re h
      have h1 : v 1 = 0 := congrArg Complex.im h
      funext i
      fin_cases i <;> simp [h0, h1]
    rw [supSquareToDisk_of_ne hv, norm_mul, Complex.norm_real, norm_mk_eq_sqrt,
      Real.norm_of_nonneg (div_nonneg (norm_nonneg v) he.le), div_mul_cancel₀ _ he.ne']

/-- `supSquareToDisk v = 0` iff `v = 0` (helper). -/
theorem supSquareToDisk_eq_zero_iff (v : Fin 2 → ℝ) : supSquareToDisk v = 0 ↔ v = 0 := by
  constructor
  · intro h
    have := supSquareToDisk_norm_eq v
    rw [h, norm_zero] at this
    exact norm_eq_zero.mp this.symm
  · rintro rfl
    simp [supSquareToDisk]

/-- `diskToSupSquare z = 0` iff `z = 0` (helper). -/
theorem diskToSupSquare_eq_zero_iff (z : ℂ) : diskToSupSquare z = 0 ↔ z = 0 := by
  constructor
  · intro h
    have := diskToSupSquare_norm_eq z
    rw [h, norm_zero] at this
    exact norm_eq_zero.mp this.symm
  · rintro rfl
    simp [diskToSupSquare]

/-- **Lemma (right inverse):** `diskToSupSquare (supSquareToDisk v) = v`. -/
theorem diskToSupSquare_supSquareToDisk (v : Fin 2 → ℝ) :
    diskToSupSquare (supSquareToDisk v) = v := by
  by_cases hv : v = 0
  · subst hv
    simp [supSquareToDisk, diskToSupSquare]
  · set w := supSquareToDisk v with hw
    have hw0 : w ≠ 0 := fun h => hv ((supSquareToDisk_eq_zero_iff v).mp h)
    have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have he : 0 < Real.sqrt (v 0 ^ 2 + v 1 ^ 2) := by
      rw [← norm_mk_eq_sqrt]
      refine norm_pos_iff.mpr fun h => hv ?_
      have h0 : v 0 = 0 := congrArg Complex.re h
      have h1 : v 1 = 0 := congrArg Complex.im h
      funext i
      fin_cases i <;> simp [h0, h1]
    set k := ‖v‖ / Real.sqrt (v 0 ^ 2 + v 1 ^ 2) with hk
    have hkpos : 0 < k := div_pos hvpos he
    have hre : w.re = k * v 0 := by
      rw [hw, supSquareToDisk_of_ne hv, ← hk]
      simp [Complex.mul_re]
    have him : w.im = k * v 1 := by
      rw [hw, supSquareToDisk_of_ne hv, ← hk]
      simp [Complex.mul_im]
    have hmax : max |w.re| |w.im| = k * ‖v‖ := by
      rw [hre, him, max_abs_mul_of_nonneg hkpos.le, norm_fin_two_eq_max]
    have hnorm : ‖w‖ = ‖v‖ := supSquareToDisk_norm_eq v
    have hc : ‖w‖ / max |w.re| |w.im| = k⁻¹ := by
      rw [hmax, hnorm]
      field_simp
    rw [diskToSupSquare_of_ne hw0, hc, hre, him, inv_mul_cancel_left₀ hkpos.ne',
      inv_mul_cancel_left₀ hkpos.ne']
    funext i
    fin_cases i <;> simp

/-- **Lemma (two-sided inverse):** `supSquareToDisk (diskToSupSquare z) = z`. -/
theorem supSquareToDisk_diskToSupSquare (z : ℂ) :
    supSquareToDisk (diskToSupSquare z) = z := by
  by_cases hz : z = 0
  · subst hz
    simp [supSquareToDisk, diskToSupSquare]
  · have hm := max_abs_re_im_pos hz
    have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    set c := ‖z‖ / max |z.re| |z.im| with hc
    have hcpos : 0 < c := div_pos hzpos hm
    set v := diskToSupSquare z with hv
    have hv0 : v ≠ 0 := fun h => hz ((diskToSupSquare_eq_zero_iff z).mp h)
    have hv0' : v 0 = c * z.re := by rw [hv, diskToSupSquare_of_ne hz, ← hc]; simp
    have hv1' : v 1 = c * z.im := by rw [hv, diskToSupSquare_of_ne hz, ← hc]; simp
    have hnv : ‖v‖ = ‖z‖ := diskToSupSquare_norm_eq z
    have hsq : Real.sqrt (v 0 ^ 2 + v 1 ^ 2) = c * ‖z‖ := by
      rw [← norm_mk_eq_sqrt, hv0', hv1']
      have : (⟨c * z.re, c * z.im⟩ : ℂ) = (c : ℂ) * z := by
        apply Complex.ext <;> simp
      rw [this, norm_mul, Complex.norm_real, Real.norm_of_nonneg hcpos.le]
    have hk : ‖v‖ / Real.sqrt (v 0 ^ 2 + v 1 ^ 2) = c⁻¹ := by
      rw [hsq, hnv]
      field_simp
    rw [supSquareToDisk_of_ne hv0, hk, hv0', hv1']
    apply Complex.ext
    · simp [Complex.mul_re]
      field_simp
    · simp [Complex.mul_im]
      field_simp

/-- **Theorem 2a (`diskToSupSquare` maps disks into sup-balls):** for every `R : ℝ`,
`diskToSupSquare` maps `closedBall (0 : ℂ) R` into `closedBall (0 : Fin 2 → ℝ) R`. -/
theorem diskToSupSquare_mapsTo_closedBall (R : ℝ) :
    MapsTo diskToSupSquare (closedBall (0 : ℂ) R) (closedBall (0 : Fin 2 → ℝ) R) := by
  intro z hz
  rw [mem_closedBall_zero_iff] at hz ⊢
  rw [diskToSupSquare_norm_eq]
  exact hz

/-- **Theorem 2b (`diskToSupSquare` is onto the sup-ball):** for `0 ≤ R`, every point of
`closedBall (0 : Fin 2 → ℝ) R` is `diskToSupSquare` of a point of `closedBall (0 : ℂ) R`,
namely of its radial preimage `supSquareToDisk v`. -/
theorem diskToSupSquare_surjOn_closedBall {R : ℝ} (_hR : 0 ≤ R) :
    SurjOn diskToSupSquare (closedBall (0 : ℂ) R) (closedBall (0 : Fin 2 → ℝ) R) := by
  intro v hv
  refine ⟨supSquareToDisk v, ?_, diskToSupSquare_supSquareToDisk v⟩
  rw [mem_closedBall_zero_iff] at hv ⊢
  rw [supSquareToDisk_norm_eq]
  exact hv

/-- **Theorem 2 (combined):** `diskToSupSquare '' closedBall (0 : ℂ) R` is exactly the
sup-ball `closedBall (0 : Fin 2 → ℝ) R` for `0 ≤ R`. -/
theorem diskToSupSquare_image_closedBall {R : ℝ} (hR : 0 ≤ R) :
    diskToSupSquare '' closedBall (0 : ℂ) R = closedBall (0 : Fin 2 → ℝ) R :=
  Subset.antisymm (diskToSupSquare_mapsTo_closedBall R).image_subset
    (diskToSupSquare_surjOn_closedBall hR)

/-- The radial map packaged as an equivalence `ℂ ≃ (Fin 2 → ℝ)`. -/
def diskSupSquareEquiv : ℂ ≃ (Fin 2 → ℝ) where
  toFun := diskToSupSquare
  invFun := supSquareToDisk
  left_inv := supSquareToDisk_diskToSupSquare
  right_inv := diskToSupSquare_supSquareToDisk

end

end
