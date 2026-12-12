/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.BoundaryCirculation
public import GromovFillingArea.OrientedPLFilling

/-!
# A conditional `n = 7` signed circulant bound beating `2π²/3`

Seven anchors `ι (2πk/7)` give 1-Lipschitz coordinates `x_k = dist(·, ι (2πk/7))`. Take the
antisymmetric circulant weights `w_{ij} = wgap (j - i mod 7)` with gap weights
`c₁/2, c₂/2, c₃/2, -c₃/2, -c₂/2, -c₁/2` (gaps `1, …, 6`), where

  `c₁ = 7911/378688`, `c₂ = 53747/725011`, `c₃ = 202101/971927`

are the rationalized weights from `scripts/synthesize_oriented_certificates.py`
(`benchmarks/oriented_certificates.jsonl`, `n = 7`). By `BoundaryCirculation.circulation_anchor`
the weighted boundary circulation is exactly `π² · qc` with
`qc = 20/7 c₁ + 24/7 c₂ + 12/7 c₃` (`weighted_circulation_eq`).

`area_gt_of_comass` combines this with the discrete Stokes bound
`OrientedPLFilling.area_ge_boundaryFlux`: for an oriented PL filling, if

* (`hcomass`) on every face the weighted signed area is at most `rho · A f`, with
  `rho = 1000049/1000000`, and
* (`hbdry`) the boundary polygon flux of each anchor pair equals the circle circulation,

then `∑ A f > 2π²/3` (the bound is `π² qc / rho ≈ 6.6155 ≈ 1.0054 · 2π²/3`).

Both hypotheses are NOT proved here:
* `rho` is the largest comass ratio a numerical Grassmannian search found (`1.000048`, rounded
  up). No certificate covers `Gr(2, 7)`.
* `hbdry` holds when the boundary polygon runs once around the circle through every multiple
  of `π/7` (all kinks of the anchor profiles), since the trapezoid edge flux is then exact.
  That polygon lemma is not formalized.
-/

open BoundaryCirculation

@[expose] public section

noncomputable section

namespace OrientedN7

/-- Cyclic gap `j - i mod 7` of two anchor indices, as a natural number in `[0, 7)`. -/
def gap (i j : Fin 7) : ℕ := if i.val ≤ j.val then j.val - i.val else j.val + 7 - i.val

/-- A function of the gap, summed over all ordered pairs of anchors, is `7 ×` its sum over
gaps. -/
theorem sum_gap (g : ℕ → ℝ) :
    ∑ i : Fin 7, ∑ j : Fin 7, g (gap i j) = 7 * ∑ d ∈ Finset.range 7, g d := by
  simp only [Fin.sum_univ_seven, Finset.sum_range_succ, Finset.sum_range_zero, gap]
  norm_num
  ring

/-! ### The weights -/

/-- Gap-1 weight. -/
def c1 : ℝ := 7911 / 378688
/-- Gap-2 weight. -/
def c2 : ℝ := 53747 / 725011
/-- Gap-3 weight. -/
def c3 : ℝ := 202101 / 971927

/-- Antisymmetric circulant weights by gap (halved: each unordered pair is counted twice). -/
def wgap : ℕ → ℝ
  | 1 => c1 / 2
  | 2 => c2 / 2
  | 3 => c3 / 2
  | 4 => -(c3 / 2)
  | 5 => -(c2 / 2)
  | 6 => -(c1 / 2)
  | _ => 0

/-- The weight of the ordered anchor pair `(i, j)`. -/
def weight (i j : Fin 7) : ℝ := wgap (gap i j)

/-- `∑_k q_k c_k` with `q_k = 4k(7 - 2k)/7`. -/
def qc : ℝ := 20 / 7 * c1 + 24 / 7 * c2 + 12 / 7 * c3

/-- The numerical comass ratio of the weights, rounded up. NOT certified. -/
def rho : ℝ := 1000049 / 1000000

/-! ### Exact boundary circulation -/

/-- The anchor angle `2πk/7`. -/
def angle (k : Fin 7) : ℝ := 2 * Real.pi * (k.val : ℝ) / 7

theorem circulation_add_two_pi_right (α β : ℝ) :
    circulation α (β + 2 * Real.pi) = circulation α β := by
  have h : (fun s => prof (s - (β + 2 * Real.pi))) = fun s => prof (s - β) := by
    funext s
    rw [show s - (β + 2 * Real.pi) = s - β - 2 * Real.pi by ring, prof_periodic.sub_eq]
  rw [circulation, circulation, h]

theorem circulation_angle (i j : Fin 7) :
    circulation (angle i) (angle j) = sCirc 7 (gap i j) := by
  have hi : (i.val : ℝ) < 7 := by exact_mod_cast i.isLt
  have hj : (j.val : ℝ) < 7 := by exact_mod_cast j.isLt
  have hi0 : (0 : ℝ) ≤ i.val := Nat.cast_nonneg _
  have hj0 : (0 : ℝ) ≤ j.val := Nat.cast_nonneg _
  unfold gap angle
  split_ifs with h
  · have hr : (i.val : ℝ) ≤ j.val := by exact_mod_cast h
    rw [Nat.cast_sub h]
    exact circulation_anchor (by norm_num) hr (by linarith)
  · have hr : (j.val : ℝ) < i.val := by exact_mod_cast not_le.mp h
    rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_ofNat, ← circulation_add_two_pi_right,
      show 2 * Real.pi * (j.val : ℝ) / 7 + 2 * Real.pi =
        2 * Real.pi * ((j.val : ℝ) + 7) / 7 by ring]
    exact circulation_anchor (by norm_num) (by linarith) (by linarith)

/-- The weighted boundary circulation of the seven anchors is exactly `π² · qc`. -/
theorem weighted_circulation_eq :
    ∑ i : Fin 7, ∑ j : Fin 7, weight i j * circulation (angle i) (angle j) =
      Real.pi ^ 2 * qc := by
  simp only [weight, circulation_angle]
  rw [sum_gap (fun d => wgap d * sCirc 7 d)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, wgap, sCirc, qc]
  norm_num
  ring

/-- The exact rational comparison: `π² qc / rho > 2π²/3`. -/
theorem two_pi_sq_div_three_lt : 2 * Real.pi ^ 2 / 3 < Real.pi ^ 2 * qc / rho := by
  have hπ : 0 < Real.pi ^ 2 := by positivity
  rw [lt_div_iff₀ (by norm_num [rho])]
  have : 2 * rho < 3 * qc := by norm_num [rho, qc, c1, c2, c3]
  nlinarith

/-! ### The conditional area bound -/

variable {M : Type*} [MetricSpace M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]

/-- The anchor coordinate `x_k = dist(·, ι (2πk/7))`. -/
def anchor (F : OrientedPLFilling M) (k : Fin 7) : M → ℝ :=
  fun x => dist x (F.ι (angle k : Circle2Pi))

/-- **Conditional `n = 7` bound.** Given the (uncertified) comass bound `rho` on every face and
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

end OrientedN7

end

end
