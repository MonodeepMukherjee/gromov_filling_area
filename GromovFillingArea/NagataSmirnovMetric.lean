/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The constructive Nagata–Smirnov pseudometric

Given a sequence of families of sets `B n : ι n → Set X` in a pseudometric space,
put `f U x = infDist x Uᶜ` and define the level pseudometric
`ρ n x y = ⨆ U ∈ B n, |f U x - f U y|` and the Nagata–Smirnov distance
`d_NS x y = ∑ 2⁻ⁿ · min 1 (ρ n x y)`.

We prove the pseudometric axioms for any sequence of level pseudometrics, that
`d_NS ≤ 2 · dist` when each level is non-expansive, and definiteness whenever the
families separate points by open sets (as a σ-locally finite base does).
-/

open Metric

@[expose] public section

noncomputable section

namespace NagataSmirnov

variable {X : Type*}

/-! ## Abstract weighted sum of truncated level pseudometrics -/

/-- `min 1` is subadditive on nonnegative reals. -/
lemma min_one_add_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    min 1 (a + b) ≤ min 1 a + min 1 b := by
  rcases le_total 1 a with h | h
  · rw [min_eq_left h]; linarith [min_le_left 1 (a + b), le_min zero_le_one hb]
  rcases le_total 1 b with h' | h'
  · rw [min_eq_left h']; linarith [min_le_left 1 (a + b), le_min zero_le_one ha]
  rw [min_eq_right h, min_eq_right h']; exact min_le_right _ _

/-- The `n`-th summand of the Nagata–Smirnov distance. -/
def term (ρ : ℕ → X → X → ℝ) (n : ℕ) (x y : X) : ℝ :=
  (1 / 2 : ℝ) ^ n * min 1 (ρ n x y)

/-- The Nagata–Smirnov distance built from level pseudometrics `ρ`. -/
def nsDist (ρ : ℕ → X → X → ℝ) (x y : X) : ℝ :=
  ∑' n, term ρ n x y

variable {ρ : ℕ → X → X → ℝ}

lemma term_nonneg (hρ : ∀ n x y, 0 ≤ ρ n x y) (n : ℕ) (x y : X) :
    0 ≤ term ρ n x y :=
  mul_nonneg (by positivity) (le_min zero_le_one (hρ n x y))

lemma term_le (n : ℕ) (x y : X) : term ρ n x y ≤ (1 / 2 : ℝ) ^ n :=
  mul_le_of_le_one_right (by positivity) (min_le_left _ _)

lemma summable_term (hρ : ∀ n x y, 0 ≤ ρ n x y) (x y : X) :
    Summable fun n => term ρ n x y :=
  Summable.of_nonneg_of_le (term_nonneg hρ · x y) (term_le · x y) summable_geometric_two

lemma nsDist_nonneg (hρ : ∀ n x y, 0 ≤ ρ n x y) (x y : X) : 0 ≤ nsDist ρ x y :=
  tsum_nonneg (term_nonneg hρ · x y)

lemma nsDist_le_two (hρ : ∀ n x y, 0 ≤ ρ n x y) (x y : X) : nsDist ρ x y ≤ 2 := by
  rw [← tsum_geometric_two]
  exact (summable_term hρ x y).tsum_le_tsum (term_le · x y) summable_geometric_two

lemma nsDist_self (h0 : ∀ n x, ρ n x x = 0) (x : X) : nsDist ρ x x = 0 := by
  simp [nsDist, term, h0]

lemma nsDist_comm (hs : ∀ n x y, ρ n x y = ρ n y x) (x y : X) :
    nsDist ρ x y = nsDist ρ y x := by
  simp only [nsDist, term, hs]

lemma term_triangle (hρ : ∀ n x y, 0 ≤ ρ n x y)
    (ht : ∀ n x y z, ρ n x z ≤ ρ n x y + ρ n y z) (n : ℕ) (x y z : X) :
    term ρ n x z ≤ term ρ n x y + term ρ n y z := by
  unfold term
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact (min_le_min_left 1 (ht n x y z)).trans (min_one_add_le (hρ n x y) (hρ n y z))

lemma nsDist_triangle (hρ : ∀ n x y, 0 ≤ ρ n x y)
    (ht : ∀ n x y z, ρ n x z ≤ ρ n x y + ρ n y z) (x y z : X) :
    nsDist ρ x z ≤ nsDist ρ x y + nsDist ρ y z := by
  unfold nsDist
  rw [← (summable_term hρ x y).tsum_add (summable_term hρ y z)]
  exact (summable_term hρ x z).tsum_le_tsum (term_triangle hρ ht · x y z)
    ((summable_term hρ x y).add (summable_term hρ y z))

lemma nsDist_pos (hρ : ∀ n x y, 0 ≤ ρ n x y) {x y : X} {n : ℕ} (hn : 0 < ρ n x y) :
    0 < nsDist ρ x y := by
  refine (summable_term hρ x y).tsum_pos (term_nonneg hρ · x y) n ?_
  exact mul_pos (by positivity) (lt_min zero_lt_one hn)

/-- If every level is non-expansive, the Nagata–Smirnov distance is `2`-Lipschitz. -/
lemma nsDist_le_two_mul [PseudoMetricSpace X] (hρ : ∀ n x y, 0 ≤ ρ n x y)
    (hL : ∀ n x y, ρ n x y ≤ dist x y) (x y : X) : nsDist ρ x y ≤ 2 * dist x y := by
  have hle : ∀ n, term ρ n x y ≤ dist x y * (1 / 2 : ℝ) ^ n := fun n => by
    rw [term, mul_comm]
    exact mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (hL n x y)) (by positivity)
  calc nsDist ρ x y ≤ ∑' n, dist x y * (1 / 2 : ℝ) ^ n :=
        (summable_term hρ x y).tsum_le_tsum hle (summable_geometric_two.mul_left _)
    _ = 2 * dist x y := by rw [tsum_mul_left, tsum_geometric_two, mul_comm]

/-! ## Levels from families of sets via distance to the complement -/

section Cover

variable [PseudoMetricSpace X] {ι : ℕ → Type*} (B : ∀ n, ι n → Set X)

/-- The coordinate function `f_U x = infDist x Uᶜ`. -/
def coord (U : Set X) (x : X) : ℝ := infDist x Uᶜ

lemma abs_coord_sub_le (U : Set X) (x y : X) : |coord U x - coord U y| ≤ dist x y := by
  rw [abs_sub_le_iff]
  unfold coord
  constructor
  · linarith [infDist_le_infDist_add_dist (x := x) (y := y) (s := Uᶜ)]
  · linarith [infDist_le_infDist_add_dist (x := y) (y := x) (s := Uᶜ), dist_comm x y]

lemma bddAbove_coord (n : ℕ) (x y : X) :
    BddAbove (Set.range fun i => |coord (B n i) x - coord (B n i) y|) :=
  ⟨dist x y, by rintro _ ⟨i, rfl⟩; exact abs_coord_sub_le _ x y⟩

/-- The level pseudometric `ρ n x y = sup_{U ∈ B n} |f_U x - f_U y|`. -/
def level (n : ℕ) (x y : X) : ℝ := ⨆ i, |coord (B n i) x - coord (B n i) y|

lemma level_nonneg (n : ℕ) (x y : X) : 0 ≤ level B n x y :=
  Real.iSup_nonneg fun _ => abs_nonneg _

lemma level_le_dist (n : ℕ) (x y : X) : level B n x y ≤ dist x y :=
  Real.iSup_le (fun _ => abs_coord_sub_le _ x y) dist_nonneg

lemma level_self (n : ℕ) (x : X) : level B n x x = 0 := by simp [level]

lemma level_comm (n : ℕ) (x y : X) : level B n x y = level B n y x := by
  simp only [level, abs_sub_comm]

lemma level_triangle (n : ℕ) (x y z : X) :
    level B n x z ≤ level B n x y + level B n y z := by
  refine Real.iSup_le (fun i => ?_) (add_nonneg (level_nonneg B n x y) (level_nonneg B n y z))
  exact (abs_sub_le _ _ _).trans (add_le_add (le_ciSup (bddAbove_coord B n x y) i)
    (le_ciSup (bddAbove_coord B n y z) i))

lemma level_pos {n : ℕ} (i : ι n) {x y : X} (hU : IsOpen (B n i)) (hx : x ∈ B n i)
    (hy : y ∉ B n i) : 0 < level B n x y := by
  have hy0 : coord (B n i) y = 0 := infDist_zero_of_mem hy
  have hxpos : 0 < coord (B n i) x :=
    (hU.isClosed_compl.notMem_iff_infDist_pos ⟨y, hy⟩).mp (fun h => h hx)
  refine lt_of_lt_of_le ?_ (le_ciSup (bddAbove_coord B n x y) i)
  rw [hy0, sub_zero, abs_of_pos hxpos]; exact hxpos

/-- The Nagata–Smirnov distance attached to the families `B`. -/
def coverDist (x y : X) : ℝ := nsDist (level B) x y

lemma coverDist_self (x : X) : coverDist B x x = 0 := nsDist_self (level_self B) x

lemma coverDist_comm (x y : X) : coverDist B x y = coverDist B y x :=
  nsDist_comm (level_comm B) x y

lemma coverDist_triangle (x y z : X) : coverDist B x z ≤ coverDist B x y + coverDist B y z :=
  nsDist_triangle (level_nonneg B) (level_triangle B) x y z

lemma coverDist_le_two_mul (x y : X) : coverDist B x y ≤ 2 * dist x y :=
  nsDist_le_two_mul (level_nonneg B) (level_le_dist B) x y

/-- Definiteness: if the families separate points by open sets, `d_NS` is a metric. -/
lemma coverDist_pos
    (hsep : ∀ x y : X, x ≠ y → ∃ n i, IsOpen (B n i) ∧ x ∈ B n i ∧ y ∉ B n i)
    {x y : X} (hxy : x ≠ y) : 0 < coverDist B x y := by
  obtain ⟨n, i, hU, hx, hy⟩ := hsep x y hxy
  exact nsDist_pos (level_nonneg B) (level_pos B i hU hx hy)

/-- A σ-locally finite family of open sets that separates points (e.g. a σ-locally
finite base of a metric space). -/
structure SigmaLocallyFiniteSep (B : ∀ n, ι n → Set X) : Prop where
  isOpen : ∀ n i, IsOpen (B n i)
  locallyFinite : ∀ n, LocallyFinite (B n)
  sep : ∀ x y : X, x ≠ y → ∃ n i, x ∈ B n i ∧ y ∉ B n i

lemma SigmaLocallyFiniteSep.coverDist_eq_zero_iff (h : SigmaLocallyFiniteSep B) (x y : X) :
    coverDist B x y = 0 ↔ x = y := by
  refine ⟨fun h0 => by_contra fun hxy => (coverDist_pos B ?_ hxy).ne' h0, ?_⟩
  · intro a b hab
    obtain ⟨n, i, ha, hb⟩ := h.sep a b hab
    exact ⟨n, i, h.isOpen n i, ha, hb⟩
  · rintro rfl; exact coverDist_self B x

end Cover

end NagataSmirnov
