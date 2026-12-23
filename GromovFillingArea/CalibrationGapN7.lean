/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FinCases

/-!
# Calibrations cannot prove the discrete filling area conjecture at `n = 7`

Cossarini (arXiv:2009.02415) reduced Gromov's conjecture for self-reverse Finsler metrics to a
count of squares: a square-celled surface filling the cycle `C_{2n}` without shortcuts should
have at least `n (n - 1) / 2` squares. He asked (§14.1) for the first `n` at which *rational*
fillings do better.

The vertices of the bipartite injective hull of `C_{14}` are the height functions
`f : Fin 7 → ℤ` with unit steps (`IsHull`); two are adjacent if they differ by exactly `1`
everywhere (`HullAdj`). This file lists `41` squares of that hull (`sq`) whose oriented boundary
is *twice* the cycle `C_{14}`. Two copies of any filling with `21 = 7 · 6 / 2` squares would use
`42`.

* `double_filling`: the `41` squares are genuine squares of the hull, and for every antisymmetric
  edge function the sum over their sides is twice the sum along `C_{14}`.
* `calibration_le`: hence every antisymmetric edge function `α` with flux at most `1` through every
  square of the hull has boundary flux at most `41/2 < 21`. No calibration, constant or not, can
  prove the conjectured bound `21` for `C_{14}`.

The data were found by a linear program (`scripts/finsler/`); the proof below only checks them.
-/

open Finset

@[expose] public section

namespace CalibrationGapN7

/-- Height functions of the hull of `C_{14}`: unit steps, also across the antipodal seam
`f 7 = 7 - f 0`. -/
def IsHull (f : Fin 7 → ℤ) : Prop :=
  (∀ p : Fin 6, |f p.succ - f p.castSucc| = 1) ∧ |7 - f 0 - f 6| = 1

/-- Adjacency in the hull: the heights differ by exactly `1` everywhere. -/
def HullAdj (f g : Fin 7 → ℤ) : Prop := ∀ p, |f p - g p| = 1

instance (f : Fin 7 → ℤ) : Decidable (IsHull f) := by unfold IsHull; infer_instance

instance (f g : Fin 7 → ℤ) : Decidable (HullAdj f g) := by unfold HullAdj; infer_instance

/-- Distance along the cycle `C_{14}` from `k` to `p`. -/
def cycDist (k p : ℕ) : ℤ := min (((k + 14 - p) % 14 : ℕ) : ℤ) (((p + 14 - k) % 14 : ℕ) : ℤ)

/-- The boundary vertex `k` of `C_{14}` in the hull: its distances to `0, …, 6`. -/
def cyc (k : Fin 14) : Fin 7 → ℤ := fun p => cycDist k.val p.val

/-- The 42 vertices used; the first `14` are the cycle `C_{14}` (`vtx_castLE`). -/
def vtx : Fin 42 → Fin 7 → ℤ :=
  ![
    ![0, 1, 2, 3, 4, 5, 6], ![1, 0, 1, 2, 3, 4, 5], ![2, 1, 0, 1, 2, 3, 4], ![3, 2, 1, 0, 1, 2, 3],
    ![4, 3, 2, 1, 0, 1, 2], ![5, 4, 3, 2, 1, 0, 1], ![6, 5, 4, 3, 2, 1, 0], ![7, 6, 5, 4, 3, 2, 1],
    ![6, 7, 6, 5, 4, 3, 2], ![5, 6, 7, 6, 5, 4, 3], ![4, 5, 6, 7, 6, 5, 4], ![3, 4, 5, 6, 7, 6, 5],
    ![2, 3, 4, 5, 6, 7, 6], ![1, 2, 3, 4, 5, 6, 7], ![1, 2, 1, 2, 3, 4, 5], ![1, 2, 3, 4, 5, 4, 5],
    ![1, 2, 3, 4, 5, 6, 5], ![2, 1, 2, 3, 4, 3, 4], ![2, 3, 2, 1, 2, 3, 4], ![2, 3, 2, 3, 4, 5, 6],
    ![2, 3, 4, 3, 2, 3, 4], ![2, 3, 4, 5, 4, 3, 4], ![2, 3, 4, 5, 6, 5, 4], ![3, 2, 1, 2, 1, 2, 3],
    ![3, 2, 1, 2, 3, 2, 3], ![3, 2, 3, 2, 3, 4, 5], ![3, 2, 3, 4, 3, 4, 3], ![3, 4, 3, 2, 1, 2, 3],
    ![3, 4, 3, 4, 5, 6, 5], ![3, 4, 5, 4, 3, 2, 3], ![3, 4, 5, 6, 5, 4, 3], ![4, 3, 2, 3, 2, 1, 2],
    ![4, 3, 2, 3, 4, 3, 2], ![4, 3, 2, 3, 4, 5, 4], ![4, 5, 4, 3, 2, 1, 2], ![4, 5, 4, 5, 6, 5, 4],
    ![4, 5, 6, 5, 4, 3, 2], ![5, 4, 3, 4, 3, 2, 1], ![5, 4, 3, 4, 5, 4, 3], ![5, 6, 5, 4, 3, 2, 1],
    ![5, 6, 5, 6, 5, 4, 3], ![6, 5, 4, 5, 4, 3, 2]]

/-- The `41` squares, as cyclic lists of vertices. -/
def sq : Fin 41 → Fin 4 → Fin 42 :=
  ![
    ![0, 1, 2, 14], ![0, 1, 17, 15], ![0, 14, 19, 13], ![0, 15, 22, 16], ![0, 16, 12, 13],
    ![1, 2, 24, 17], ![2, 3, 4, 23], ![2, 3, 18, 14], ![2, 23, 31, 24], ![3, 4, 27, 18],
    ![4, 5, 31, 23], ![4, 5, 34, 27], ![5, 6, 37, 31], ![5, 6, 39, 34], ![6, 7, 8, 39],
    ![6, 7, 41, 37], ![7, 8, 40, 41], ![8, 9, 10, 40], ![8, 9, 36, 39], ![9, 10, 30, 36],
    ![10, 11, 22, 30], ![10, 11, 35, 40], ![11, 12, 16, 22], ![11, 12, 28, 35], ![12, 13, 19, 28],
    ![14, 18, 25, 19], ![15, 17, 26, 21], ![15, 21, 30, 22], ![17, 24, 32, 26], ![18, 27, 20, 25],
    ![19, 25, 33, 28], ![20, 26, 33, 25], ![20, 27, 34, 29], ![20, 29, 21, 26], ![21, 29, 36, 30],
    ![24, 31, 37, 32], ![26, 32, 38, 33], ![28, 33, 38, 35], ![29, 34, 39, 36], ![32, 37, 41, 38],
    ![35, 38, 41, 40]]

/-- Index set of directed sides: the `4 · 41` sides of the squares and the reversed boundary
cycle, twice. -/
abbrev Side := (Fin 41 × Fin 4) ⊕ (Fin 2 × Fin 14)

/-- Vertex `k` of the cycle. -/
def bv (k : Fin 14) : Fin 42 := Fin.castLE (by norm_num) k

/-- The endpoints of a directed side. -/
def side : Side → Fin 42 × Fin 42
  | .inl (f, i) => (sq f i, sq f (i + 1))
  | .inr (_, k) => (bv (k + 1), bv k)

/-- The side glued to each side, as a table. -/
def partnerTable : Fin 192 → Fin 192 :=
  ![
    164, 165, 31, 8, 178, 23, 104, 12, 3, 103, 97, 177, 7, 111, 90, 16,
    15, 89, 176, 191, 179, 35, 112, 5, 166, 167, 43, 32, 180, 39, 100, 2,
    27, 42, 140, 21, 181, 47, 116, 29, 168, 51, 33, 26, 182, 55, 129, 37,
    169, 63, 141, 41, 183, 59, 153, 45, 170, 171, 75, 53, 184, 67, 157, 49,
    185, 71, 162, 61, 172, 173, 87, 65, 186, 79, 154, 58, 187, 83, 138, 73,
    174, 91, 110, 77, 188, 95, 163, 70, 175, 17, 14, 81, 189, 99, 151, 85,
    190, 10, 123, 93, 30, 119, 120, 9, 6, 115, 134, 108, 107, 139, 82, 13,
    22, 143, 144, 105, 38, 128, 127, 101, 102, 126, 148, 98, 135, 147, 121, 118,
    117, 46, 152, 132, 131, 136, 106, 124, 133, 155, 78, 109, 34, 50, 156, 113,
    114, 159, 149, 125, 122, 146, 160, 94, 130, 54, 74, 137, 142, 62, 161, 145,
    150, 158, 66, 86, 0, 1, 24, 25, 40, 48, 56, 57, 68, 69, 80, 88,
    18, 11, 4, 20, 28, 36, 44, 52, 60, 64, 72, 76, 84, 92, 96, 19]

/-- Position of a side in the table. -/
def code : Side → Fin 192
  | .inl (f, i) => ⟨4 * f.val + i.val, by omega⟩
  | .inr (r, k) => ⟨164 + 14 * r.val + k.val, by omega⟩

/-- The side at a position of the table. -/
def decode (j : Fin 192) : Side :=
  if h : j.val < 164 then .inl (⟨j.val / 4, by omega⟩, ⟨j.val % 4, by omega⟩)
  else .inr (⟨(j.val - 164) / 14, by omega⟩, ⟨(j.val - 164) % 14, by omega⟩)

/-- The gluing: every side is matched with a side running the other way. -/
def partner (s : Side) : Side := decode (partnerTable (code s))

theorem partner_partner : ∀ s, partner (partner s) = s := by decide +kernel

theorem side_partner : ∀ s, side (partner s) = (side s).swap := by decide +kernel

theorem vtx_bv : ∀ k, vtx (bv k) = cyc k := by decide +kernel

theorem isHull_vtx : ∀ v, IsHull (vtx v) := by decide +kernel

theorem hullAdj_sq : ∀ f i, HullAdj (vtx (sq f i)) (vtx (sq f (i + 1))) := by decide +kernel

/-- The matching of the sides as an equivalence. -/
def partnerEquiv : Side ≃ Side := ⟨partner, partner, partner_partner, partner_partner⟩

/-- **The double filling.** For every antisymmetric edge function the total flux through the `41`
squares is twice its sum along the cycle `C_{14}`. -/
theorem double_filling (α : (Fin 7 → ℤ) → (Fin 7 → ℤ) → ℝ) (hα : ∀ f g, α g f = -α f g) :
    ∑ f, ∑ i, α (vtx (sq f i)) (vtx (sq f (i + 1))) = 2 * ∑ k, α (cyc k) (cyc (k + 1)) := by
  set g : Side → ℝ := fun s => α (vtx (side s).1) (vtx (side s).2) with hg
  have h0 : ∑ s, g s = 0 := by
    have h1 : ∑ s, g s = ∑ s, g (partner s) := (Equiv.sum_comp partnerEquiv g).symm
    have h2 : ∀ s, g (partner s) = -g s := fun s => by
      simp only [hg, side_partner, Prod.fst_swap, Prod.snd_swap]
      exact hα _ _
    simp only [h2, sum_neg_distrib] at h1
    linarith
  have h3 : ∑ r : Fin 2, ∑ k : Fin 14, g (.inr (r, k)) = -(2 * ∑ k, α (cyc k) (cyc (k + 1))) := by
    have : ∀ (r : Fin 2) (k : Fin 14), g (.inr (r, k)) = -α (cyc k) (cyc (k + 1)) := fun r k => by
      simp only [hg, side, vtx_bv]
      exact hα _ _
    simp only [this, sum_neg_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type, h3] at h0
  have h4 : ∑ f, ∑ i, g (.inl (f, i)) = ∑ f, ∑ i, α (vtx (sq f i)) (vtx (sq f (i + 1))) := rfl
  rw [← h4]
  linarith

/-- **No calibration proves `21` for `C_{14}`.** If an antisymmetric edge function has flux at most
`1` through every square of the hull, its boundary flux is at most `41/2`. -/
theorem calibration_le (α : (Fin 7 → ℤ) → (Fin 7 → ℤ) → ℝ) (hα : ∀ f g, α g f = -α f g)
    (hflux : ∀ q : Fin 4 → Fin 7 → ℤ, (∀ i, IsHull (q i)) → (∀ i, HullAdj (q i) (q (i + 1))) →
      ∑ i, α (q i) (q (i + 1)) ≤ 1) :
    ∑ k, α (cyc k) (cyc (k + 1)) ≤ 41 / 2 := by
  have h := double_filling α hα
  have h1 : ∑ f, ∑ i, α (vtx (sq f i)) (vtx (sq f (i + 1))) ≤ ∑ _f : Fin 41, (1 : ℝ) :=
    sum_le_sum fun f _ => hflux (fun i => vtx (sq f i)) (fun i => isHull_vtx _) (hullAdj_sq f)
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h1
  push_cast at h1
  linarith

/-- The gap: `41/2` is strictly below the conjectured `7 · 6 / 2 = 21`. -/
theorem calibration_lt (α : (Fin 7 → ℤ) → (Fin 7 → ℤ) → ℝ) (hα : ∀ f g, α g f = -α f g)
    (hflux : ∀ q : Fin 4 → Fin 7 → ℤ, (∀ i, IsHull (q i)) → (∀ i, HullAdj (q i) (q (i + 1))) →
      ∑ i, α (q i) (q (i + 1)) ≤ 1) :
    ∑ k, α (cyc k) (cyc (k + 1)) < 7 * 6 / 2 :=
  lt_of_le_of_lt (calibration_le α hα hflux) (by norm_num)

end CalibrationGapN7

end
