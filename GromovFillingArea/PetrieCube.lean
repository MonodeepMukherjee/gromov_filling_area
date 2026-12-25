/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Int.ModEq
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# The rim of a filling is the Petrie polygon of a cube

Take `2n` anchors `p i`, `i : ℤ`, on the rim, with `p (i + n)` antipodal to `p i`, and put
`u i = (d(x, p i) - d(x, p (i + n))) / 2`. Then `u (i + n) = - u i`, and the edge coordinates
`edge u i = u i - u (i + 1)` satisfy `|edge u i| ≤ dist (p i) (p (i + 1))`: every filling maps to
a cube, whatever its topology.

* `edgeEquiv`: the edge coordinates are a linear bijection of the antiperiodic sequences, with
  inverse `u j = (∑ i < n, w (j + i)) / 2`, so nothing is lost;
* `abs_edge_profile_le`: the image of a metric space lies in the cube;
* `corner_step_iff`: along the rim, from the anchor `m` to the anchor `m + 1`, exactly one of
  the coordinates `0, …, n - 1` changes sign, namely the one congruent to `m` modulo `n`. So the
  rim runs through the edges of the cube in the cyclic order of a Petrie polygon.
-/

@[expose] public section

namespace PetrieCube

open Finset

/-- Sequences with `u (i + n) = - u i`. -/
def Anti (n : ℕ) (u : ℤ → ℝ) : Prop := ∀ i, u (i + n) = -u i

/-- Edge coordinates. -/
def edge (u : ℤ → ℝ) (i : ℤ) : ℝ := u i - u (i + 1)

/-- The sequence with given edge coordinates. -/
noncomputable def unedge (n : ℕ) (w : ℤ → ℝ) (j : ℤ) : ℝ := (∑ i ∈ range n, w (j + i)) / 2

variable {n : ℕ} {u w : ℤ → ℝ}

theorem Anti.edge (h : Anti n u) : Anti n (edge u) := fun i => by
  have h1 := h i
  have h2 := h (i + 1)
  rw [show i + 1 + (n : ℤ) = i + n + 1 by ring] at h2
  simp only [PetrieCube.edge, h1, h2]
  ring

theorem Anti.unedge (h : Anti n w) : Anti n (unedge n w) := fun j => by
  have h1 (i : ℕ) : w (j + n + i) = -w (j + i) := by
    rw [show j + (n : ℤ) + i = j + i + n by ring, h]
  simp only [PetrieCube.unedge, h1, sum_neg_distrib, neg_div]

theorem sum_edge (u : ℤ → ℝ) (j : ℤ) (n : ℕ) :
    ∑ i ∈ range n, edge u (j + i) = u j - u (j + n) := by
  have h := sum_range_sub' (fun i : ℕ => u (j + i)) n
  simpa [edge, add_assoc] using h

theorem unedge_edge (h : Anti n u) : unedge n (edge u) = u := by
  funext j
  rw [unedge, sum_edge, h j]
  ring

theorem edge_unedge (h : Anti n w) : edge (unedge n w) = w := by
  funext j
  have h1 := sum_range_succ (fun i : ℕ => w (j + i)) n
  have h2 := sum_range_succ' (fun i : ℕ => w (j + i)) n
  have h3 : ∑ i ∈ range n, w (j + 1 + i) = ∑ i ∈ range n, w (j + (i + 1 : ℕ)) :=
    sum_congr rfl fun i _ => by congr 1; push_cast; ring
  simp only [Nat.cast_zero, add_zero] at h2
  rw [edge, unedge, unedge, h3]
  have h4 := h j
  linarith

/-- Antiperiodic sequences and their edge coordinates determine each other. -/
noncomputable def edgeEquiv (n : ℕ) : {u // Anti n u} ≃ {w // Anti n w} where
  toFun u := ⟨edge u, u.2.edge⟩
  invFun w := ⟨unedge n w, w.2.unedge⟩
  left_inv u := Subtype.ext (unedge_edge u.2)
  right_inv w := Subtype.ext (edge_unedge w.2)

/-- In the unit cube, coordinates `k` apart differ by at most `k`. -/
theorem abs_sub_le_of_edge (h : ∀ i, |edge u i| ≤ 1) (j : ℤ) (k : ℕ) : |u j - u (j + k)| ≤ k := by
  rw [← sum_edge]
  exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => h _).trans (by simp))

section Filling

variable {X : Type*} [PseudoMetricSpace X]

/-- Half the difference of the distances to an anchor and to its antipode. -/
noncomputable def profile (n : ℕ) (p : ℤ → X) (x : X) (i : ℤ) : ℝ :=
  (dist x (p i) - dist x (p (i + n))) / 2

theorem anti_profile {p : ℤ → X} (hp : ∀ i, p (i + 2 * n) = p i) (x : X) :
    Anti n (profile n p x) := fun i => by
  have := hp i
  simp only [profile, show i + (n : ℤ) + n = i + 2 * n by ring, this]
  ring

/-- Every metric space with such anchors is mapped to the cube. -/
theorem abs_edge_profile_le {p : ℤ → X} {δ : ℝ} (hp : ∀ i, dist (p i) (p (i + 1)) ≤ δ)
    (x : X) (i : ℤ) : |edge (profile n p x) i| ≤ δ := by
  have h1 := abs_le.1 ((abs_dist_sub_le (p i) (p (i + 1)) x).trans (hp i))
  have h2 := abs_le.1 ((abs_dist_sub_le (p (i + n)) (p (i + n + 1)) x).trans (hp (i + n)))
  simp only [dist_comm _ x] at h1 h2
  simp only [edge, profile, show i + 1 + (n : ℤ) = i + n + 1 by ring]
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

end Filling

/-- Distance in the cycle with `2n` points. -/
def cyc (n : ℕ) (q : ℤ) : ℤ := min (q % (2 * n)) (2 * n - q % (2 * n))

/-- The coordinate `i` of the corner of the cube at the anchor `m`. -/
def corner (n : ℕ) (m i : ℤ) : ℤ := cyc n (m - i) - cyc n (m - (i + 1))

theorem cyc_sub_cyc (hn : 0 < n) (q : ℤ) :
    cyc n q - cyc n (q - 1) = if (q - 1) % (2 * n) < n then 1 else -1 := by
  have hN : (0 : ℤ) < 2 * n := by omega
  have h0 := Int.emod_nonneg (q - 1) hN.ne'
  have h1 := Int.emod_lt_of_pos (q - 1) hN
  have h2 : q % (2 * n) = ((q - 1) % (2 * n) + 1) % (2 * n) := by
    rw [Int.emod_add_emod, sub_add_cancel]
  rcases (show (q - 1) % (2 * n) + 1 ≤ 2 * n by omega).eq_or_lt with h | h
  · rw [h, Int.emod_self] at h2
    simp only [cyc, h2]
    split_ifs <;> omega
  · rw [Int.emod_eq_of_lt (by omega) h] at h2
    simp only [cyc, h2]
    split_ifs <;> omega

/-- The anchors are corners of the cube `[-1, 1]ⁿ`. -/
theorem corner_eq (hn : 0 < n) (m i : ℤ) :
    corner n m i = if (m - i - 1) % (2 * n) < n then 1 else -1 := by
  rw [corner, show m - (i + 1) = m - i - 1 by ring, cyc_sub_cyc hn]

/-- One step along the rim changes exactly the coordinates `i ≡ m` modulo `n`. -/
theorem corner_step_iff (hn : 0 < n) (m i : ℤ) :
    corner n (m + 1) i ≠ corner n m i ↔ (n : ℤ) ∣ m - i := by
  have hN : (0 : ℤ) < 2 * n := by omega
  rw [corner_eq hn, corner_eq hn, show m + 1 - i - 1 = m - i by ring]
  generalize m - i = q
  have h0 := Int.emod_nonneg (q - 1) hN.ne'
  have h1 := Int.emod_lt_of_pos (q - 1) hN
  have h2 : q % (2 * n) = ((q - 1) % (2 * n) + 1) % (2 * n) := by
    rw [Int.emod_add_emod, sub_add_cancel]
  have hd : (n : ℤ) ∣ q ↔ q % (2 * n) = 0 ∨ q % (2 * n) = n := by
    have h3 : (n : ℤ) ∣ q ↔ (n : ℤ) ∣ q % (2 * n) := by
      conv_lhs => rw [← Int.mul_ediv_add_emod q (2 * n)]
      exact dvd_add_right ⟨2 * (q / (2 * n)), by ring⟩
    rw [h3]
    have h4 := Int.emod_nonneg q hN.ne'
    have h5 := Int.emod_lt_of_pos q hN
    constructor
    · rintro ⟨c, hc⟩
      rw [hc] at h4 h5 ⊢
      have : 0 ≤ c := by nlinarith
      have : c < 2 := by nlinarith
      obtain rfl | rfl : c = 0 ∨ c = 1 := by omega
      · simp
      · simp
    · rintro (h | h) <;> simp [h]
  rw [hd]
  rcases (show (q - 1) % (2 * n) + 1 ≤ 2 * n by omega).eq_or_lt with h | h
  · rw [h, Int.emod_self] at h2
    rw [h2]
    split_ifs <;> omega
  · rw [Int.emod_eq_of_lt (by omega) h] at h2
    rw [h2]
    split_ifs <;> omega

/-- The rim closes up after `2n` steps, and antipodal anchors are opposite corners. -/
theorem corner_add (hn : 0 < n) (m i : ℤ) : corner n (m + n) i = -corner n m i := by
  have hN : (0 : ℤ) < 2 * n := by omega
  rw [corner_eq hn, corner_eq hn, show m + n - i - 1 = (m - i - 1) + n by ring]
  generalize m - i - 1 = q
  have h0 := Int.emod_nonneg q hN.ne'
  have h1 := Int.emod_lt_of_pos q hN
  rw [← Int.emod_add_emod]
  rcases lt_or_ge (q % (2 * n)) n with h | h
  · rw [Int.emod_eq_of_lt (by omega) (by omega)]
    split_ifs <;> omega
  · rw [show q % (2 * n) + (n : ℤ) = (q % (2 * n) - n) + 2 * n by ring, Int.add_emod_right,
      Int.emod_eq_of_lt (by omega) (by omega)]
    split_ifs <;> omega

end PetrieCube
