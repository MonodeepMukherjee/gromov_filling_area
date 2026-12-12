/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.OrientedN7Certificate

/-!
# A conditional `n = 13` signed circulant bound beating `2π²/3`

The `n = 13` analogue of `OrientedN7Certificate`. Thirteen anchors `ι (2πk/13)` give 1-Lipschitz
coordinates `x_k = dist(·, ι (2πk/13))`. The antisymmetric circulant weights are
`w_{ij} = wgap (j - i mod 13)`, equal to `c_d / 2` for gap `d ≤ 6` and `-c_{13-d} / 2` for gap
`d ≥ 7`, with

  `c₁ = 3349/952538`, `c₂ = 4111/554836`, `c₃ = 461/31664`,
  `c₄ = 14969/768002`, `c₅ = 2571/56917`, `c₆ = 76737/677614`

from `scripts/synthesize_oriented_certificates.py` (`benchmarks/oriented_certificates_n9_13.jsonl`,
`n = 13`). The weighted boundary circulation is exactly `π² · qc` with `qc = ∑ q_k c_k`,
`q_k = 4k(13 - 2k)/13` (`weighted_circulation_eq`).

`area_gt_of_comass`: for an oriented PL filling, if

* (`hcomass`) on every face the weighted signed area is at most `rho · A f`, with
  `rho = 500001/500000`, and
* (`hbdry`) the boundary polygon flux of each anchor pair equals the circle circulation,

then `∑ A f > 2π²/3` (the bound is `π² qc / rho ≈ 6.7558 ≈ 1.0268 · 2π²/3`).

Both hypotheses are NOT proved here:
* `rho` is the largest comass ratio a numerical Grassmannian search found
  (`1 + 8·10⁻¹¹`, rounded up). No certificate covers `Gr(2, 13)`.
* `hbdry` holds when the boundary polygon runs once around the circle through every multiple
  of `π/13`; that polygon lemma is not formalized.
-/

open BoundaryCirculation

@[expose] public section

noncomputable section

namespace OrientedN13

/-- Cyclic gap `j - i mod 13` of two anchor indices. -/
def gap (i j : Fin 13) : ℕ := (j - i).val

theorem gap_of_le {i j : Fin 13} (h : i.val ≤ j.val) : gap i j = j.val - i.val :=
  Fin.coe_sub_iff_le.2 (Fin.le_iff_val_le_val.2 h)

theorem gap_of_lt {i j : Fin 13} (h : j.val < i.val) : gap i j = 13 + j.val - i.val :=
  Fin.coe_sub_iff_lt.2 (Fin.lt_def.2 h)

/-- A function of the gap, summed over all ordered pairs of anchors, is `13 ×` its sum over
gaps (for each `i`, `j ↦ j - i` is a bijection). -/
theorem sum_gap (g : ℕ → ℝ) :
    ∑ i : Fin 13, ∑ j : Fin 13, g (gap i j) = 13 * ∑ d ∈ Finset.range 13, g d := by
  have h : ∀ i : Fin 13, ∑ j : Fin 13, g (gap i j) = ∑ d ∈ Finset.range 13, g d := by
    intro i
    rw [← Fin.sum_univ_eq_sum_range]
    exact Fintype.sum_equiv (Equiv.subRight i) _ _ (fun j => rfl)
  simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num

/-! ### The weights -/

/-- Gap-1 weight. -/
def c1 : ℝ := 3349 / 952538
/-- Gap-2 weight. -/
def c2 : ℝ := 4111 / 554836
/-- Gap-3 weight. -/
def c3 : ℝ := 461 / 31664
/-- Gap-4 weight. -/
def c4 : ℝ := 14969 / 768002
/-- Gap-5 weight. -/
def c5 : ℝ := 2571 / 56917
/-- Gap-6 weight. -/
def c6 : ℝ := 76737 / 677614

/-- Antisymmetric circulant weights by gap (halved: each unordered pair is counted twice). -/
def wgap : ℕ → ℝ
  | 1 => c1 / 2
  | 2 => c2 / 2
  | 3 => c3 / 2
  | 4 => c4 / 2
  | 5 => c5 / 2
  | 6 => c6 / 2
  | 7 => -(c6 / 2)
  | 8 => -(c5 / 2)
  | 9 => -(c4 / 2)
  | 10 => -(c3 / 2)
  | 11 => -(c2 / 2)
  | 12 => -(c1 / 2)
  | _ => 0

/-- The weight of the ordered anchor pair `(i, j)`. -/
def weight (i j : Fin 13) : ℝ := wgap (gap i j)

/-- `∑_k q_k c_k` with `q_k = 4k(13 - 2k)/13`. -/
def qc : ℝ :=
  44 / 13 * c1 + 72 / 13 * c2 + 84 / 13 * c3 + 80 / 13 * c4 + 60 / 13 * c5 + 24 / 13 * c6

/-- The numerical comass ratio of the weights, rounded up. NOT certified. -/
def rho : ℝ := 500001 / 500000

/-! ### Exact boundary circulation -/

/-- The anchor angle `2πk/13`. -/
def angle (k : Fin 13) : ℝ := 2 * Real.pi * (k.val : ℝ) / 13

theorem circulation_angle (i j : Fin 13) :
    circulation (angle i) (angle j) = sCirc 13 (gap i j) := by
  have hi : (i.val : ℝ) < 13 := by exact_mod_cast i.isLt
  have hj : (j.val : ℝ) < 13 := by exact_mod_cast j.isLt
  have hi0 : (0 : ℝ) ≤ i.val := Nat.cast_nonneg _
  have hj0 : (0 : ℝ) ≤ j.val := Nat.cast_nonneg _
  unfold angle
  rcases le_or_gt i.val j.val with h | h
  · have hr : (i.val : ℝ) ≤ j.val := by exact_mod_cast h
    rw [gap_of_le h, Nat.cast_sub h]
    exact circulation_anchor (by norm_num) hr (by linarith)
  · have hr : (j.val : ℝ) < i.val := by exact_mod_cast h
    rw [gap_of_lt h, Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_ofNat,
      ← OrientedN7.circulation_add_two_pi_right,
      show 2 * Real.pi * (j.val : ℝ) / 13 + 2 * Real.pi =
        2 * Real.pi * ((j.val : ℝ) + 13) / 13 by ring, add_comm (13 : ℝ)]
    exact circulation_anchor (by norm_num) (by linarith) (by linarith)

/-- The weighted boundary circulation of the thirteen anchors is exactly `π² · qc`. -/
theorem weighted_circulation_eq :
    ∑ i : Fin 13, ∑ j : Fin 13, weight i j * circulation (angle i) (angle j) =
      Real.pi ^ 2 * qc := by
  simp only [weight, circulation_angle]
  rw [sum_gap (fun d => wgap d * sCirc 13 d)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, wgap, sCirc, qc]
  norm_num
  ring

/-- The exact rational comparison: `π² qc / rho > 2π²/3`. -/
theorem two_pi_sq_div_three_lt : 2 * Real.pi ^ 2 / 3 < Real.pi ^ 2 * qc / rho := by
  have hπ : 0 < Real.pi ^ 2 := by positivity
  rw [lt_div_iff₀ (by norm_num [rho])]
  have : 2 * rho < 3 * qc := by norm_num [rho, qc, c1, c2, c3, c4, c5, c6]
  nlinarith

/-! ### The conditional area bound -/

variable {M : Type*} [MetricSpace M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]

/-- The anchor coordinate `x_k = dist(·, ι (2πk/13))`. -/
def anchor (F : OrientedPLFilling M) (k : Fin 13) : M → ℝ :=
  fun x => dist x (F.ι (angle k : Circle2Pi))

/-- **Conditional `n = 13` bound.** Given the (uncertified) comass bound `rho` on every face and
exact boundary flux, the face areas `A f` of an oriented PL filling sum to more than `2π²/3`. -/
theorem area_gt_of_comass (F : OrientedPLFilling M) (A : F.Face → ℝ)
    (hcomass : ∀ f, F.sign f * ∑ i, ∑ j, weight i j * F.faceArea (anchor F i) (anchor F j) f ≤
      rho * A f)
    (hbdry : ∀ i j, F.boundaryFlux (anchor F i) (anchor F j) = circulation (angle i) (angle j)) :
    2 * Real.pi ^ 2 / 3 < ∑ f, A f := by
  have h := F.area_ge_boundaryFlux (anchor F) weight (fun f => rho * A f) hcomass
  simp only [hbdry, weighted_circulation_eq, ← Finset.mul_sum] at h
  have hρ : (0 : ℝ) < rho := by norm_num [rho]
  calc 2 * Real.pi ^ 2 / 3 < Real.pi ^ 2 * qc / rho := two_pi_sq_div_three_lt
    _ ≤ ∑ f, A f := by rw [div_le_iff₀ hρ]; linarith

end OrientedN13

end

end
