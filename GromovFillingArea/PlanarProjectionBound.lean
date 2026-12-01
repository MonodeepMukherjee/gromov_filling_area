/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.RectifiableFilling
public import GromovFillingArea.CubeSectionProjection

/-!
# Planar Projection Bound

For a 2-plane `P ⊂ ℝ³` through `0` with normal `n ≠ 0`, let `B_P = P ∩ [-1,1]³` be the unit
ball of the sup norm on `P`, with Euclidean area `λ(B_P) = cubeSectionArea n`. This module proves

* `cubeSectionArea_bound`: `0 < λ(B_P)` and `(|n₀| + |n₁| + |n₂|) · λ(B_P) ≤ 9`;
* `four_ninths_mul_le_supDensity`: `(4/9)(|n₀| + |n₁| + |n₂|) ≤ 4 / λ(B_P)`.

Equality holds for the diagonal plane `n ∝ (1, 1, 1)`, whose section is the regular hexagon
of area `3√3`.

For a unit normal, `|n_k|` is the factor by which the projection to the coordinate plane
orthogonal to `e_k` shrinks area on `P`. So the bound says that for every `E ⊆ P`,
`Σ_k λ(π_k E) ≤ (9/4) · (4 / λ(B_P)) · λ_P(E)`.

**Proof.** Suppose `|n_k|` is largest, and let `a, b` be the other two components divided by
`n_k`, so `|a|, |b| ≤ 1`. The projection of `B_P` is `centralStrip a b ⊆ [-1,1]²`. The affine
map `z ↦ (z + (1,1)) / 2` carries it onto `cubeStrip a b ((1 - a - b)/2) ⊆ [0,1]²`
(`centralStrip_eq_preimage`), so it has `4` times the area (`volume_centralStrip`). Then
`cubeStrip_projection_sum_le` gives `(1 + |a| + |b|) · λ(centralStrip a b) ≤ 9`, which is the
claim after multiplying through by `|n_k|`. Positivity holds because the strip contains
`[-1/2, 1/2]²`.

This is step (b) of the rectifiable `16π²/27` route (`plans/sixteen_pi_sq_27.md`).
-/

open MeasureTheory Set CubeSection RectifiableFilling
open scoped Pointwise

@[expose] public section

noncomputable section

namespace PlanarProjection

/-- The central strip is the affine rescaling of a strip of `CubeSectionProjection`. -/
theorem centralStrip_eq_preimage (a b : ℝ) :
    centralStrip a b = (fun z : ℝ × ℝ => ((1 : ℝ), (1 : ℝ)) + z) ⁻¹'
      ((2 : ℝ) • cubeStrip a b ((1 - a - b) / 2)) := by
  ext ⟨u, v⟩
  rw [mem_preimage, mem_smul_set_iff_inv_smul_mem₀ (two_ne_zero' ℝ)]
  change (u ∈ Icc (-1 : ℝ) 1 ∧ v ∈ Icc (-1 : ℝ) 1 ∧ |a * u + b * v| ≤ 1) ↔
    ((2 : ℝ)⁻¹ * (1 + u) ∈ Icc (0 : ℝ) 1 ∧ (2 : ℝ)⁻¹ * (1 + v) ∈ Icc (0 : ℝ) 1 ∧
      0 ≤ a * ((2 : ℝ)⁻¹ * (1 + u)) + b * ((2 : ℝ)⁻¹ * (1 + v)) + (1 - a - b) / 2 ∧
      a * ((2 : ℝ)⁻¹ * (1 + u)) + b * ((2 : ℝ)⁻¹ * (1 + v)) + (1 - a - b) / 2 ≤ 1)
  simp only [mem_Icc, abs_le]
  constructor
  · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5, h6⟩
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5, h6⟩
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-- The central strip has `4` times the area of the corresponding unit-square strip. -/
theorem volume_centralStrip (a b : ℝ) :
    volume (centralStrip a b) = 4 * volume (cubeStrip a b ((1 - a - b) / 2)) := by
  rw [centralStrip_eq_preimage, Measure.volume_eq_prod, measure_preimage_add,
    Measure.addHaar_smul,
    Module.finrank_prod, Module.finrank_self]
  congr 1
  norm_num

theorem volume_centralStrip_ne_top (a b : ℝ) : volume (centralStrip a b) ≠ ⊤ := by
  rw [volume_centralStrip]
  exact ENNReal.mul_ne_top (by simp) (volume_cubeStrip_ne_top _ _ _)

/-- **Cube-section bound on `[-1,1]²`.** `(1 + |a| + |b|) · λ(centralStrip a b) ≤ 9`. -/
theorem centralStrip_bound {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
    (1 + |a| + |b|) * (volume (centralStrip a b)).toReal ≤ 9 := by
  have h := cubeStrip_projection_sum_le ((1 - a - b) / 2) ha hb
  rw [volume_centralStrip, ENNReal.toReal_mul, ENNReal.toReal_ofNat]
  linarith

/-- The strip contains the square `[-1/2, 1/2]²`, so it has area at least `1`. -/
theorem one_le_volume_centralStrip {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
    1 ≤ volume (centralStrip a b) := by
  have hsub : Icc (-(1 / 2) : ℝ) (1 / 2) ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2) ⊆
      centralStrip a b := by
    rintro ⟨u, v⟩ ⟨hu, hv⟩
    have hu' : |u| ≤ 1 / 2 := abs_le.2 hu
    have hv' : |v| ≤ 1 / 2 := abs_le.2 hv
    refine ⟨⟨by linarith [hu.1], by linarith [hu.2]⟩, ⟨by linarith [hv.1], by linarith [hv.2]⟩,
      ?_⟩
    calc |a * u + b * v| ≤ |a * u| + |b * v| := abs_add_le _ _
      _ = |a| * |u| + |b| * |v| := by rw [abs_mul, abs_mul]
      _ ≤ 1 := by
        nlinarith [abs_nonneg a, abs_nonneg b, abs_nonneg u, abs_nonneg v,
          mul_le_mul ha hu' (abs_nonneg u) zero_le_one,
          mul_le_mul hb hv' (abs_nonneg v) zero_le_one]
  calc (1 : ENNReal) = volume (Icc (-(1 / 2) : ℝ) (1 / 2) ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2)) := by
        rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
        norm_num
    _ ≤ volume (centralStrip a b) := measure_mono hsub

theorem one_le_toReal_volume_centralStrip {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
    1 ≤ (volume (centralStrip a b)).toReal := by
  have h := (ENNReal.toReal_le_toReal ENNReal.one_ne_top (volume_centralStrip_ne_top a b)).2
    (one_le_volume_centralStrip ha hb)
  rwa [ENNReal.toReal_one] at h

/-- The section bound when the normal component `r` dominates `p` and `q`. -/
theorem projSectionArea_bound {p q r : ℝ} (hr : r ≠ 0) (hp : |p| ≤ |r|) (hq : |q| ≤ |r|) :
    0 < projSectionArea p q r ∧ (|p| + |q| + |r|) * projSectionArea p q r ≤ 9 := by
  have hr' : 0 < |r| := abs_pos.2 hr
  have ha : |p / r| ≤ 1 := by
    rw [abs_div, div_le_one hr']
    exact hp
  have hb : |q / r| ≤ 1 := by
    rw [abs_div, div_le_one hr']
    exact hq
  have hV1 := one_le_toReal_volume_centralStrip ha hb
  have hB := centralStrip_bound ha hb
  unfold projSectionArea
  set V := (volume (centralStrip (p / r) (q / r))).toReal
  rw [abs_div, abs_div] at hB
  refine ⟨div_pos (by linarith) hr', ?_⟩
  have e : (|p| + |q| + |r|) * (V / |r|) = (1 + |p| / |r| + |q| / |r|) * V := by
    field_simp
    ring
  rw [e]
  exact hB

theorem abs_pos_of_ne_zero_vec {n : Fin 3 → ℝ} (hn : n ≠ 0) {k : Fin 3}
    (hk : ∀ i, |n i| ≤ |n k|) : 0 < |n k| := by
  by_contra h
  push Not at h
  refine hn (funext fun i => ?_)
  have := (hk i).trans h
  exact abs_nonpos_iff.1 this

/-- **Cube-section bound.** For a plane with normal `n ≠ 0`, the central section `B_P` of
`[-1,1]³` has positive area and `(|n₀| + |n₁| + |n₂|) · λ(B_P) ≤ 9`. -/
theorem cubeSectionArea_bound {n : Fin 3 → ℝ} (hn : n ≠ 0) :
    0 < cubeSectionArea n ∧ (|n 0| + |n 1| + |n 2|) * cubeSectionArea n ≤ 9 := by
  unfold cubeSectionArea
  split_ifs with h1 h2
  · have hpos : 0 < |n 0| := abs_pos_of_ne_zero_vec hn (k := 0) fun i => by
      fin_cases i
      · exact le_rfl
      · exact h1.1
      · exact h1.2
    obtain ⟨hp, hb⟩ := projSectionArea_bound (abs_pos.1 hpos) h1.1 h1.2
    exact ⟨hp, by linarith⟩
  · have h01 : |n 0| ≤ |n 1| := by
      by_contra hc
      push Not at hc
      exact h1 ⟨hc.le, h2.trans hc.le⟩
    have hpos : 0 < |n 1| := abs_pos_of_ne_zero_vec hn (k := 1) fun i => by
      fin_cases i
      · exact h01
      · exact le_rfl
      · exact h2
    obtain ⟨hp, hb⟩ := projSectionArea_bound (abs_pos.1 hpos) h01 h2
    exact ⟨hp, by linarith⟩
  · push Not at h2
    have h02 : |n 0| ≤ |n 2| := by
      by_contra hc
      push Not at hc
      exact h1 ⟨(h2.trans hc).le, hc.le⟩
    have hpos : 0 < |n 2| := abs_pos_of_ne_zero_vec hn (k := 2) fun i => by
      fin_cases i
      · exact h02
      · exact h2.le
      · exact le_rfl
    obtain ⟨hp, hb⟩ := projSectionArea_bound (abs_pos.1 hpos) h02 h2.le
    exact ⟨hp, by linarith⟩

/-- **Planar projection bound.** For every 2-plane `P ⊂ ℝ³` with normal `n ≠ 0`,
`(4/9)(|n₀| + |n₁| + |n₂|) ≤ 4 / λ(B_P)`, where `B_P = P ∩ [-1,1]³`. -/
theorem four_ninths_mul_le_supDensity {n : Fin 3 → ℝ} (hn : n ≠ 0) :
    4 / 9 * (|n 0| + |n 1| + |n 2|) ≤ 4 / cubeSectionArea n := by
  obtain ⟨hpos, hb⟩ := cubeSectionArea_bound hn
  rw [le_div_iff₀ hpos]
  linarith

theorem ne_zero_of_unit {n : Fin 3 → ℝ} (h : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1) : n ≠ 0 := by
  rintro rfl
  simp at h

/-- The planar projection bound for a unit normal, in terms of `supDensity`. -/
theorem four_ninths_mul_le_supDensity_of_unit {n : Fin 3 → ℝ}
    (h : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1) :
    4 / 9 * (|n 0| + |n 1| + |n 2|) ≤ supDensity n :=
  four_ninths_mul_le_supDensity (ne_zero_of_unit h)

end PlanarProjection
