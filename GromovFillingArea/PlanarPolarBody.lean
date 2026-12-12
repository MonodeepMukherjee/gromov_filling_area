/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Analysis.Convex.Basic

/-!
# Polar bodies in the plane

For `B ⊆ Fin 2 → ℝ`, `polar B = {v | ∀ u ∈ B, |u 0 * v 0 + u 1 * v 1| ≤ 1}`.

* `isClosed_polar`, `convex_polar`, `neg_mem_polar`, `polar_anti`: basic structure.
* `abs_det_mul_volume_le_four`: if `a, b ∈ polar B` then `B` lies in the parallelogram
  `{x | |⟨a,x⟩| ≤ 1, |⟨b,x⟩| ≤ 1}` of area `4 / |det(a,b)|`, so
  `|det(a,b)| · λ(B) ≤ 4`. This is the Busemann–Hausdorff form of the Kuratowski pullback bound.
-/

open MeasureTheory Set
open scoped ENNReal

@[expose] public section

noncomputable section

namespace PlanarPolar

/-- The planar dot product. -/
def dot (u v : Fin 2 → ℝ) : ℝ := u 0 * v 0 + u 1 * v 1

/-- The (symmetric) polar body. -/
def polar (B : Set (Fin 2 → ℝ)) : Set (Fin 2 → ℝ) := {v | ∀ u ∈ B, |dot u v| ≤ 1}

/-- `det(a, b) = a₀ b₁ - a₁ b₀`. -/
def det2 (a b : Fin 2 → ℝ) : ℝ := a 0 * b 1 - a 1 * b 0

theorem polar_anti {B C : Set (Fin 2 → ℝ)} (h : B ⊆ C) : polar C ⊆ polar B :=
  fun _ hv u hu => hv u (h hu)

theorem neg_mem_polar {B : Set (Fin 2 → ℝ)} {v : Fin 2 → ℝ} (hv : v ∈ polar B) :
    -v ∈ polar B := by
  intro u hu
  have := hv u hu
  simp only [dot, Pi.neg_apply] at this ⊢
  rw [show u 0 * -v 0 + u 1 * -v 1 = -(u 0 * v 0 + u 1 * v 1) by ring, abs_neg]
  exact this

theorem convex_polar (B : Set (Fin 2 → ℝ)) : Convex ℝ (polar B) := by
  intro v hv w hw s t hs ht hst u hu
  have h1 := hv u hu
  have h2 := hw u hu
  simp only [dot, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 ⊢
  rw [show u 0 * (s * v 0 + t * w 0) + u 1 * (s * v 1 + t * w 1) =
    s * (u 0 * v 0 + u 1 * v 1) + t * (u 0 * w 0 + u 1 * w 1) by ring]
  calc |s * (u 0 * v 0 + u 1 * v 1) + t * (u 0 * w 0 + u 1 * w 1)|
      ≤ |s * (u 0 * v 0 + u 1 * v 1)| + |t * (u 0 * w 0 + u 1 * w 1)| := abs_add_le _ _
    _ = s * |u 0 * v 0 + u 1 * v 1| + t * |u 0 * w 0 + u 1 * w 1| := by
        rw [abs_mul, abs_mul, abs_of_nonneg hs, abs_of_nonneg ht]
    _ ≤ s * 1 + t * 1 := by gcongr
    _ = 1 := by rw [mul_one, mul_one, hst]

theorem isClosed_polar (B : Set (Fin 2 → ℝ)) : IsClosed (polar B) := by
  have : polar B = ⋂ u ∈ B, {v : Fin 2 → ℝ | |u 0 * v 0 + u 1 * v 1| ≤ 1} := by
    ext v; simp [polar, dot]
  rw [this]
  exact isClosed_biInter fun u _ =>
    isClosed_le (by fun_prop) continuous_const

/-- The linear map `x ↦ (⟨a,x⟩, ⟨b,x⟩)`, of determinant `det(a,b)`. -/
def pairMap (a b : Fin 2 → ℝ) : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
  Matrix.toLin' !![a 0, a 1; b 0, b 1]

theorem pairMap_apply (a b x : Fin 2 → ℝ) :
    pairMap a b x = ![dot x a, dot x b] := by
  ext i
  fin_cases i <;>
    simp [pairMap, Matrix.mulVec, dotProduct, Fin.sum_univ_two, dot, mul_comm]

theorem det_pairMap (a b : Fin 2 → ℝ) : LinearMap.det (pairMap a b) = det2 a b := by
  rw [pairMap, LinearMap.det_toLin', Matrix.det_fin_two_of, det2]

/-- **Busemann–Hausdorff pullback bound.** If `a, b ∈ polar B` then `|det(a,b)| · λ(B) ≤ 4`. -/
theorem abs_det_mul_volume_le_four {B : Set (Fin 2 → ℝ)} {a b : Fin 2 → ℝ}
    (ha : a ∈ polar B) (hb : b ∈ polar B) :
    ENNReal.ofReal |det2 a b| * volume B ≤ 4 := by
  rcases eq_or_ne (det2 a b) 0 with h0 | h0
  · simp [h0]
  have hsub : B ⊆ pairMap a b ⁻¹' Icc (fun _ => -1) (fun _ => 1) := by
    intro x hx
    simp only [mem_preimage, mem_Icc, Pi.le_def, Fin.forall_fin_two, pairMap_apply]
    have h1 := abs_le.1 (ha x hx)
    have h2 := abs_le.1 (hb x hx)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨⟨h1.1, h2.1⟩, h1.2, h2.2⟩
  have hvol : volume (pairMap a b ⁻¹' Icc (fun _ => (-1 : ℝ)) (fun _ => 1)) =
      ENNReal.ofReal |(det2 a b)⁻¹| * 4 := by
    rw [Measure.addHaar_preimage_linearMap _ (by rw [det_pairMap]; exact h0), det_pairMap,
      Real.volume_Icc_pi, Fin.prod_univ_two]
    norm_num
  calc ENNReal.ofReal |det2 a b| * volume B
      ≤ ENNReal.ofReal |det2 a b| * (ENNReal.ofReal |(det2 a b)⁻¹| * 4) := by
        rw [← hvol]; gcongr
    _ = 4 := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (abs_nonneg _), ← abs_mul,
          mul_inv_cancel₀ h0]
        simp

end PlanarPolar

namespace PlanarPolar

/-- The linear map `(s, t) ↦ s (a+b)/2 + t (a-b)/2`, sending the square onto `conv(±a, ±b)`. -/
def diamondMap (a b : Fin 2 → ℝ) : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
  Matrix.toLin' !![(a 0 + b 0) / 2, (a 0 - b 0) / 2; (a 1 + b 1) / 2, (a 1 - b 1) / 2]

theorem diamondMap_apply (a b s : Fin 2 → ℝ) (i : Fin 2) :
    diamondMap a b s i = (s 0 + s 1) / 2 * a i + (s 0 - s 1) / 2 * b i := by
  fin_cases i <;>
    simp [diamondMap, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

theorem det_diamondMap (a b : Fin 2 → ℝ) :
    LinearMap.det (diamondMap a b) = -(det2 a b) / 2 := by
  rw [diamondMap, LinearMap.det_toLin', Matrix.det_fin_two_of, det2]
  ring

theorem diamondMap_mem_polar {B : Set (Fin 2 → ℝ)} {a b : Fin 2 → ℝ}
    (ha : a ∈ polar B) (hb : b ∈ polar B) {s : Fin 2 → ℝ}
    (hs : s ∈ Icc (fun _ => (-1 : ℝ)) (fun _ => 1)) : diamondMap a b s ∈ polar B := by
  intro u hu
  simp only [mem_Icc, Pi.le_def, Fin.forall_fin_two] at hs
  have h1 := ha u hu
  have h2 := hb u hu
  have e : dot u (diamondMap a b s) =
      (s 0 + s 1) / 2 * dot u a + (s 0 - s 1) / 2 * dot u b := by
    simp only [dot, diamondMap_apply]; ring
  rw [e]
  have hab : |(s 0 + s 1) / 2| + |(s 0 - s 1) / 2| ≤ 1 := by
    rcases abs_cases ((s 0 + s 1) / 2) with ⟨h, -⟩ | ⟨h, -⟩ <;>
    rcases abs_cases ((s 0 - s 1) / 2) with ⟨h', -⟩ | ⟨h', -⟩ <;>
    · rw [h, h']; linarith [hs.1.1, hs.1.2, hs.2.1, hs.2.2]
  calc |(s 0 + s 1) / 2 * dot u a + (s 0 - s 1) / 2 * dot u b|
      ≤ |(s 0 + s 1) / 2| * |dot u a| + |(s 0 - s 1) / 2| * |dot u b| := by
        rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
    _ ≤ |(s 0 + s 1) / 2| * 1 + |(s 0 - s 1) / 2| * 1 := by gcongr
    _ ≤ 1 := by linarith

/-- **Holmes–Thompson pullback bound.** If `a, b ∈ polar B` then the diamond `conv(±a, ±b)` of
area `2 |det(a,b)|` lies in `polar B`, so `2 |det(a,b)| ≤ λ(polar B)`. -/
theorem two_abs_det_le_volume_polar {B : Set (Fin 2 → ℝ)} {a b : Fin 2 → ℝ}
    (ha : a ∈ polar B) (hb : b ∈ polar B) :
    ENNReal.ofReal (2 * |det2 a b|) ≤ volume (polar B) := by
  have hsub : diamondMap a b '' Icc (fun _ => (-1 : ℝ)) (fun _ => 1) ⊆ polar B := by
    rintro _ ⟨s, hs, rfl⟩
    exact diamondMap_mem_polar ha hb hs
  refine le_trans (le_of_eq ?_) (measure_mono hsub)
  rw [Measure.addHaar_image_linearMap, det_diamondMap, Real.volume_Icc_pi, Fin.prod_univ_two]
  norm_num
  rw [abs_div, abs_neg, abs_two, show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num,
    ← ENNReal.ofReal_mul (by positivity), show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
    ← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  ring

end PlanarPolar
