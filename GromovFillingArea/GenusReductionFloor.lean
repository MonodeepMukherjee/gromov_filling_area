/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
public import Mathlib.Order.Monotone.Basic

/-!
# Genus reduction by surgery: the checked arithmetic of Strategy D

**Status: the filling area conjecture for genus `≥ 2` stays open.** The geometry (cutting,
capping, compactness of moduli space) is on paper in `visualizations/genus_reduction/README.md`.
This file checks the steps that are arithmetic, order theory or Hilbert space theory.

* `flat_cap_chord_lt`: a flat cap always creates a shortcut.
* `loop_floor`, `separating_loop_floor`: what cut-and-cap says about a short loop.
* `odd_piece_genus_lt`: a cut along an essential curve lowers the genus.
* `exists_unique_least_density`: a closed convex set of densities has one of least norm.
* `no_drop_iff_const`: "no genus is a strict improvement" restates the goal.
* `one_holed_torus_beats_disc`: the final inequality of an example where a handle does help.
* `loewner_strip`: flat strips can be a stable minimum.
-/

@[expose] public section

namespace GromovFillingArea.GenusReductionFloor

open Real

/-- The chord of a flat disk of perimeter `l` is shorter than the arc `s` it spans. -/
theorem flat_cap_chord_lt {l s : ℝ} (hl : 0 < l) (hs : 0 < s) :
    l / π * sin (π * s / l) < s := by
  have h : sin (π * s / l) < π * s / l := sin_lt (by positivity)
  calc l / π * sin (π * s / l) < l / π * (π * s / l) :=
        mul_lt_mul_of_pos_left h (by positivity)
    _ = s := by field_simp

/-- If capping both sides of a loop of length `l` gives area at least `P`, the loop is long. -/
theorem loop_floor {P a l : ℝ} (hl : 0 ≤ l) (h : P ≤ a + l ^ 2 / π) :
    √(π * (P - a)) ≤ l := by
  refine (sqrt_le_left hl).2 ?_
  have h1 : P - a ≤ l ^ 2 / π := by linarith
  rw [le_div_iff₀ pi_pos] at h1
  linarith

/-- For a separating loop only one cap is needed, and the area `b` cut off is saved. -/
theorem separating_loop_floor {P a b l : ℝ} (hl : 0 ≤ l)
    (h : P ≤ a - b + l ^ 2 / (2 * π)) : √(2 * π * (P - a + b)) ≤ l := by
  refine (sqrt_le_left hl).2 ?_
  have h1 : P - a + b ≤ l ^ 2 / (2 * π) := by linarith
  rw [le_div_iff₀ (by positivity)] at h1
  linarith

/-- Cut a closed surface with `χ = 1 - 2 g` along a separating curve and cap. If the piece with
even `χ = 2 k` is not a sphere, the piece with `χ = 1 - 2 g'` has smaller `g'`. -/
theorem odd_piece_genus_lt {g g' k : ℤ} (h : (1 - 2 * g') + 2 * k = (1 - 2 * g) + 2)
    (hk : 2 * k ≤ 0) : g' < g := by omega

/-- A nonempty closed convex set in a Hilbert space has exactly one element of least norm.
Applied to `L²` densities this is the extremal density of one conformal class. -/
theorem exists_unique_least_density {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {K : Set H} (hne : K.Nonempty) (hcl : IsClosed K) (hc : Convex ℝ K) :
    ∃! r, r ∈ K ∧ ∀ q ∈ K, ‖r‖ ≤ ‖q‖ := by
  obtain ⟨r, hr, hmin⟩ := exists_norm_eq_iInf_of_complete_convex hne hcl.isComplete hc 0
  have hle : ∀ q ∈ K, ‖r‖ ≤ ‖q‖ := by
    intro q hq
    have h := ciInf_le (f := fun w : K => ‖(0 : H) - w‖)
      ⟨0, by rintro _ ⟨w, rfl⟩; positivity⟩ ⟨q, hq⟩
    rw [← hmin] at h
    simpa using h
  refine ⟨r, ⟨hr, hle⟩, ?_⟩
  rintro s ⟨hs, hsle⟩
  have hmid : (1 / 2 : ℝ) • r + (1 / 2 : ℝ) • s ∈ K :=
    hc hr hs (by norm_num) (by norm_num) (by norm_num)
  have h1 := hle _ hmid
  have heq : ‖r‖ = ‖s‖ := le_antisymm (hle s hs) (hsle r hr)
  rw [← smul_add, norm_smul] at h1
  norm_num at h1
  have hp := parallelogram_law_with_norm ℝ r s
  have h2 : ‖s - r‖ = ‖r - s‖ := norm_sub_rev s r
  have h3 : ‖r - s‖ = 0 := by
    have : 2 * ‖r‖ ≤ ‖r + s‖ := by linarith
    nlinarith [norm_nonneg r, norm_nonneg (r - s)]
  rw [← sub_eq_zero, ← norm_eq_zero, h2, h3]

/-- For a nonincreasing sequence of infima, "genus `g` never beats genus `g - 1`, `g ≥ 2`" is
equivalent to "all infima equal the genus one value". Excluding a drop is the whole problem. -/
theorem no_drop_iff_const {B : ℕ → ℝ} (hB : Antitone B) :
    (∀ g ≥ 2, ¬ B g < B (g - 1)) ↔ ∀ g ≥ 1, B g = B 1 := by
  constructor
  · intro h g hg
    induction g, hg using Nat.le_induction with
    | base => rfl
    | succ n hn ih =>
      have h1 := h (n + 1) (by omega)
      rw [Nat.add_sub_cancel, not_lt] at h1
      rw [← ih]
      exact le_antisymm (hB n.le_succ) h1
  · intro h g hg
    rw [h g (by omega), h (g - 1) (by omega)]
    exact lt_irrefl _

/-- A drop somewhere forces a first drop, at some genus at least two. -/
theorem exists_first_drop {B : ℕ → ℝ} (hB : Antitone B) {g : ℕ} (hg : B g < B 1) :
    ∃ n, 2 ≤ n ∧ n ≤ g ∧ B n < B (n - 1) ∧ B (n - 1) = B 1 := by
  classical
  have hex : ∃ n, B n < B 1 := ⟨g, hg⟩
  have hs := Nat.find_spec hex
  have h2 : 2 ≤ Nat.find hex := by
    by_contra hlt
    exact absurd hs (not_lt.2 (hB (by omega)))
  have hm := Nat.find_min hex (m := Nat.find hex - 1) (by omega)
  have he : B (Nat.find hex - 1) = B 1 := le_antisymm (hB (by omega)) (not_lt.1 hm)
  exact ⟨_, h2, Nat.find_min' hex hg, hs.trans_eq he.symm, he⟩

/-- The coarea estimate for the disc: level curves at height `t` have length `≥ 2 (r - t)`. -/
theorem coarea_floor (r : ℝ) : ∫ t in (0 : ℝ)..r, 2 * (r - t) = r ^ 2 := by
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub (by simp) (by simp)]
  simp only [intervalIntegral.integral_const, integral_id, smul_eq_mul]
  ring

/-- Unit flat torus minus an open square of side `1 - e`: its area `2 e - e²` is below the
bound `((1 - e) / 6)²` for every disc with the same rim, once `e ≤ 1 / 74`. -/
theorem one_holed_torus_beats_disc {e : ℝ} (h : e ≤ 1 / 74) :
    2 * e - e ^ 2 < ((1 - e) / 6) ^ 2 := by nlinarith

/-- Flat tori of systole one: in the modular strip the area `y` is at least `√3 / 2`. -/
theorem loewner_strip {x y : ℝ} (hy : 0 ≤ y) (hx : |x| ≤ 1 / 2) (h : 1 ≤ x ^ 2 + y ^ 2) :
    √3 / 2 ≤ y := by
  have hx2 : x ^ 2 ≤ (1 / 2) ^ 2 := sq_le_sq' (abs_le.1 hx).1 (abs_le.1 hx).2
  have h3 : √3 ≤ 2 * y := (sqrt_le_left (by positivity)).2 (by nlinarith)
  linarith

/-- Three equal bands at 60° have isotropic second moment: the balance condition of a web. -/
theorem hexagonal_web_isotropic (u v : ℝ) :
    u ^ 2 + (u / 2 + √3 / 2 * v) ^ 2 + (-(u / 2) + √3 / 2 * v) ^ 2
      = 3 / 2 * (u ^ 2 + v ^ 2) := by
  have h : √3 ^ 2 = 3 := sq_sqrt (by norm_num)
  linear_combination (v ^ 2 / 2) * h

end GromovFillingArea.GenusReductionFloor
