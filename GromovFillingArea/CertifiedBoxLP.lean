/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.Order.AbsoluteValue.Basic

/-!
# Kernel-enumerated boxes for the Züst `ℓ∞^n` LP

Support for the generated modules `GromovFillingArea.CertifiedZustBoxes*`
(`scripts/certify_zust_boxes.py`).  Instead of trusting a Python list of LP rows, the kernel
enumerates every box (tuple of grid cells) that can meet
`E_n = {x : |x_i - x_(i+1)| ≤ 1 (i < n - 1), |x_(n-1) + x_0| ≤ 1}`
and checks the primal constraint on each.

* `allBelow`: bounded Boolean `∀`, by structural recursion (fast kernel reduction).
* `allBelow_step`: unfolding one level of a pruned depth-first enumeration.
* `cc`, `cn`: the difference-constraint tests on two cells (scaled to integer units), and
  `cc_sound`, `cn_sound`: points of `E_n` only ever lie in boxes passing them.
* `abs_sub_chain`, `abs_add_wrap`: the distance bounds `|x_i - x_j| ≤ (i - j) L` and
  `|x_i + x_j - K| ≤ (N - i + 1 + j) L` along the antiperiodic chain.
-/

@[expose] public section

namespace CertifiedBoxLP

/-- Bounded Boolean universal quantifier `∀ m < n, p m`. -/
def allBelow : ℕ → (ℕ → Bool) → Bool
  | 0, _ => true
  | n + 1, p => p n && allBelow n p

theorem allBelow_spec {n : ℕ} {p : ℕ → Bool} (h : allBelow n p = true) :
    ∀ m, m < n → p m = true := by
  induction n with
  | zero => intro m hm; omega
  | succ n ih =>
    simp only [allBelow, Bool.and_eq_true] at h
    intro m hm
    rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hm | rfl
    · exact ih h.2 m hm
    · exact h.1

/-- One level of a pruned enumeration: a child passing its stage test passes the rest. -/
theorem allBelow_step {n m : ℕ} {s q : ℕ → Bool}
    (h : allBelow n (fun m => !s m || q m) = true) (hm : m < n) (hs : s m = true) :
    q m = true := by
  have := allBelow_spec h m hm
  simpa [hs] using this

/-- Two cells `a`, `b` (unit-width, scaled coordinates) of points at distance `≤ c`. -/
def cc (c a b : ℕ) : Bool :=
  Nat.ble b (Nat.add (Nat.add a 1) c) && Nat.ble a (Nat.add (Nat.add b 1) c)

/-- Two cells `a`, `b` of points whose sum lies in `[lo - 2, hi]` (scaled coordinates). -/
def cn (lo hi a b : ℕ) : Bool :=
  Nat.ble lo (Nat.add (Nat.add a b) 2) && Nat.ble (Nat.add a b) hi

theorem cc_sound {X Y : ℝ} {a b c : ℕ} (hX : (a : ℝ) ≤ X ∧ X ≤ a + 1)
    (hY : (b : ℝ) ≤ Y ∧ Y ≤ b + 1) (h : |X - Y| ≤ c) : cc c a b = true := by
  have h1 := (abs_le.mp h).1
  have h2 := (abs_le.mp h).2
  have e1 : (b : ℝ) ≤ a + 1 + c := by linarith
  have e2 : (a : ℝ) ≤ b + 1 + c := by linarith
  have f1 : b ≤ a + 1 + c := by exact_mod_cast e1
  have f2 : a ≤ b + 1 + c := by exact_mod_cast e2
  simp only [cc, Bool.and_eq_true, Nat.ble_eq, Nat.add_eq]
  exact ⟨f1, f2⟩

theorem cn_sound {X Y K : ℝ} {a b c lo hi : ℕ} (hX : (a : ℝ) ≤ X ∧ X ≤ a + 1)
    (hY : (b : ℝ) ≤ Y ∧ Y ≤ b + 1) (h : |X + Y - K| ≤ c)
    (hlo : (lo : ℝ) + c ≤ K) (hhi : K + c ≤ hi) : cn lo hi a b = true := by
  have h1 := (abs_le.mp h).1
  have h2 := (abs_le.mp h).2
  have e1 : (lo : ℝ) ≤ a + b + 2 := by linarith
  have e2 : (a : ℝ) + b ≤ hi := by linarith
  have f1 : lo ≤ a + b + 2 := by exact_mod_cast e1
  have f2 : a + b ≤ hi := by exact_mod_cast e2
  simp only [cn, Bool.and_eq_true, Nat.ble_eq, Nat.add_eq]
  exact ⟨f1, f2⟩

/-- Distance bound along a chain with steps `≤ L`. -/
theorem abs_sub_chain {X : ℕ → ℝ} {L : ℝ} {N : ℕ}
    (hc : ∀ m, m < N → |X m - X (m + 1)| ≤ L) :
    ∀ i j, j ≤ i → i ≤ N → |X i - X j| ≤ ((i - j : ℕ) : ℝ) * L := by
  intro i j hji hiN
  induction i with
  | zero =>
    have : j = 0 := by omega
    subst this; simp
  | succ i ih =>
    rcases Nat.lt_or_ge i j with hij | hij
    · have : j = i + 1 := by omega
      subst this; simp
    · have h1 := ih hij (by omega)
      have h2 := hc i (by omega)
      have e : ((i + 1 - j : ℕ) : ℝ) = ((i - j : ℕ) : ℝ) + 1 := by
        rw [show i + 1 - j = (i - j) + 1 by omega]; push_cast; ring
      rw [e]
      calc |X (i + 1) - X j| ≤ |X (i + 1) - X i| + |X i - X j| := abs_sub_le _ _ _
        _ = |X i - X (i + 1)| + |X i - X j| := by rw [abs_sub_comm (X (i + 1))]
        _ ≤ L + ((i - j : ℕ) : ℝ) * L := by linarith
        _ = (((i - j : ℕ) : ℝ) + 1) * L := by ring

/-- Distance bound through the antiperiodic wrap `|X N + X 0 - K| ≤ L`. -/
theorem abs_add_wrap {X : ℕ → ℝ} {L K : ℝ} {N : ℕ}
    (hc : ∀ m, m < N → |X m - X (m + 1)| ≤ L) (hw : |X N + X 0 - K| ≤ L) :
    ∀ i j, j ≤ i → i ≤ N → |X i + X j - K| ≤ ((N - i + 1 + j : ℕ) : ℝ) * L := by
  intro i j hji hiN
  have h1 := abs_sub_chain hc N i hiN le_rfl
  have h2 := abs_sub_chain hc j 0 (Nat.zero_le _) (by omega)
  have e : ((N - i + 1 + j : ℕ) : ℝ) = ((N - i : ℕ) : ℝ) + 1 + ((j - 0 : ℕ) : ℝ) := by
    rw [Nat.sub_zero]; push_cast; ring
  rw [e]
  calc |X i + X j - K| = |(X N + X 0 - K) - (X N - X i) - (X 0 - X j)| := by ring_nf
    _ ≤ |X N + X 0 - K| + |X N - X i| + |X 0 - X j| := by
        have := abs_sub (X N + X 0 - K - (X N - X i)) (X 0 - X j)
        have := abs_sub (X N + X 0 - K) (X N - X i)
        linarith
    _ = |X N + X 0 - K| + |X N - X i| + |X j - X 0| := by rw [abs_sub_comm (X 0)]
    _ ≤ L + ((N - i : ℕ) : ℝ) * L + ((j - 0 : ℕ) : ℝ) * L := by linarith
    _ = (((N - i : ℕ) : ℝ) + 1 + ((j - 0 : ℕ) : ℝ)) * L := by ring

/-! ### Scaled coordinates `X m = u x_m + C` and the per-pair facts used by generated files -/

theorem scale_chain {x : ℕ → ℝ} {N : ℕ} (u C : ℕ)
    (hc : ∀ m, m < N → |x m - x (m + 1)| ≤ 1) :
    ∀ m, m < N → |((u : ℝ) * x m + C) - ((u : ℝ) * x (m + 1) + C)| ≤ (u : ℝ) := by
  intro m hm
  have hu : (0 : ℝ) ≤ u := Nat.cast_nonneg u
  rw [show ((u : ℝ) * x m + C) - ((u : ℝ) * x (m + 1) + C) = u * (x m - x (m + 1)) by ring,
    abs_mul, abs_of_nonneg hu]
  exact mul_le_of_le_one_right hu (hc m hm)

theorem scale_wrap {x : ℕ → ℝ} {N : ℕ} (u C : ℕ) (hw : |x N + x 0| ≤ 1) :
    |((u : ℝ) * x N + C) + ((u : ℝ) * x 0 + C) - ((2 * C : ℕ) : ℝ)| ≤ (u : ℝ) := by
  have hu : (0 : ℝ) ≤ u := Nat.cast_nonneg u
  rw [show ((u : ℝ) * x N + C) + ((u : ℝ) * x 0 + C) - ((2 * C : ℕ) : ℝ)
      = u * (x N + x 0) by push_cast; ring, abs_mul, abs_of_nonneg hu]
  exact mul_le_of_le_one_right hu hw

theorem cc_chain {X : ℕ → ℝ} {N u : ℕ} {a : ℕ → ℕ}
    (hc : ∀ m, m < N → |X m - X (m + 1)| ≤ (u : ℝ))
    (hX : ∀ i, i ≤ N → (a i : ℝ) ≤ X i ∧ X i ≤ a i + 1) {i j c : ℕ}
    (hji : j ≤ i) (hiN : i ≤ N) (hcu : (i - j) * u = c) : cc c (a i) (a j) = true := by
  refine cc_sound (hX i hiN) (hX j (by omega)) ?_
  have := abs_sub_chain hc i j hji hiN
  rw [← hcu, Nat.cast_mul]
  exact this

theorem cn_chain {X : ℕ → ℝ} {N u K : ℕ} {a : ℕ → ℕ}
    (hc : ∀ m, m < N → |X m - X (m + 1)| ≤ (u : ℝ)) (hw : |X N + X 0 - (K : ℝ)| ≤ (u : ℝ))
    (hX : ∀ i, i ≤ N → (a i : ℝ) ≤ X i ∧ X i ≤ a i + 1) {i j c lo hi : ℕ}
    (hji : j ≤ i) (hiN : i ≤ N) (hcu : (N - i + 1 + j) * u = c) (hlo : lo + c ≤ K)
    (hhi : K + c ≤ hi) : cn lo hi (a i) (a j) = true := by
  refine cn_sound (hX i hiN) (hX j (by omega)) (K := K) (c := c) ?_ (by exact_mod_cast hlo)
    (by exact_mod_cast hhi)
  have := abs_add_wrap hc hw i j hji hiN
  rw [← hcu, Nat.cast_mul]
  exact this

/-- Unit-width scaled cells from the cells `[a/u - C/u, (a+1)/u - C/u]` of the real line. -/
theorem scaled_cell {x : ℝ} {a u C : ℕ} (hu : 0 < u)
    (h : (a : ℝ) / u - (C : ℝ) / u ≤ x ∧ x ≤ ((a : ℝ) + 1) / u - (C : ℝ) / u) :
    (a : ℝ) ≤ (u : ℝ) * x + C ∧ (u : ℝ) * x + C ≤ a + 1 := by
  have hu' : (0 : ℝ) < u := by exact_mod_cast hu
  obtain ⟨h1, h2⟩ := h
  rw [← sub_div, div_le_iff₀ hu'] at h1
  rw [← sub_div, le_div_iff₀ hu'] at h2
  constructor <;> linarith

/-! ### Open cells

With open cells `a < X < a + 1` the tests sharpen by one unit; for the pair `(x_i, x_j)`
(`k = j - i`) they say exactly that the open square `cell a × cell b` meets `R_k`, so
zero-area cell pairs never occur.  Grid points have measure zero, so constraints on open
cells are what an `L¹` calibration needs. -/

/-- Open-cell distance test. -/
def ccw (c a b : ℕ) : Bool :=
  Nat.ble b (Nat.add a c) && Nat.ble a (Nat.add b c)

/-- Open-cell sum test. -/
def cnw (lo hi a b : ℕ) : Bool :=
  Nat.ble lo (Nat.add (Nat.add a b) 1) && Nat.ble (Nat.add (Nat.add a b) 1) hi

theorem ccw_sound {X Y : ℝ} {a b c : ℕ} (hX : (a : ℝ) < X ∧ X < a + 1)
    (hY : (b : ℝ) < Y ∧ Y < b + 1) (h : |X - Y| ≤ c) : ccw c a b = true := by
  have h1 := (abs_le.mp h).1
  have h2 := (abs_le.mp h).2
  have e1 : (b : ℝ) < a + c + 1 := by linarith
  have e2 : (a : ℝ) < b + c + 1 := by linarith
  have f1 : b < a + c + 1 := by exact_mod_cast e1
  have f2 : a < b + c + 1 := by exact_mod_cast e2
  simp only [ccw, Bool.and_eq_true, Nat.ble_eq, Nat.add_eq]
  omega

theorem cnw_sound {X Y K : ℝ} {a b c lo hi : ℕ} (hX : (a : ℝ) < X ∧ X < a + 1)
    (hY : (b : ℝ) < Y ∧ Y < b + 1) (h : |X + Y - K| ≤ c)
    (hlo : (lo : ℝ) + c ≤ K) (hhi : K + c ≤ hi) : cnw lo hi a b = true := by
  have h1 := (abs_le.mp h).1
  have h2 := (abs_le.mp h).2
  have e1 : (lo : ℝ) < a + b + 2 := by linarith
  have e2 : (a : ℝ) + b < hi := by linarith
  have f1 : lo < a + b + 2 := by exact_mod_cast e1
  have f2 : a + b < hi := by exact_mod_cast e2
  simp only [cnw, Bool.and_eq_true, Nat.ble_eq, Nat.add_eq]
  omega

theorem ccw_chain {X : ℕ → ℝ} {N u : ℕ} {a : ℕ → ℕ}
    (hc : ∀ m, m < N → |X m - X (m + 1)| ≤ (u : ℝ))
    (hX : ∀ i, i ≤ N → (a i : ℝ) < X i ∧ X i < a i + 1) {i j c : ℕ}
    (hji : j ≤ i) (hiN : i ≤ N) (hcu : (i - j) * u = c) : ccw c (a i) (a j) = true := by
  refine ccw_sound (hX i hiN) (hX j (by omega)) ?_
  have := abs_sub_chain hc i j hji hiN
  rw [← hcu, Nat.cast_mul]
  exact this

theorem cnw_chain {X : ℕ → ℝ} {N u K : ℕ} {a : ℕ → ℕ}
    (hc : ∀ m, m < N → |X m - X (m + 1)| ≤ (u : ℝ)) (hw : |X N + X 0 - (K : ℝ)| ≤ (u : ℝ))
    (hX : ∀ i, i ≤ N → (a i : ℝ) < X i ∧ X i < a i + 1) {i j c lo hi : ℕ}
    (hji : j ≤ i) (hiN : i ≤ N) (hcu : (N - i + 1 + j) * u = c) (hlo : lo + c ≤ K)
    (hhi : K + c ≤ hi) : cnw lo hi (a i) (a j) = true := by
  refine cnw_sound (hX i hiN) (hX j (by omega)) (K := K) (c := c) ?_ (by exact_mod_cast hlo)
    (by exact_mod_cast hhi)
  have := abs_add_wrap hc hw i j hji hiN
  rw [← hcu, Nat.cast_mul]
  exact this

/-- Open scaled cells from the open cells `(a/u - C/u, (a+1)/u - C/u)` of the real line. -/
theorem scaled_cell_open {x : ℝ} {a u C : ℕ} (hu : 0 < u)
    (h : (a : ℝ) / u - (C : ℝ) / u < x ∧ x < ((a : ℝ) + 1) / u - (C : ℝ) / u) :
    (a : ℝ) < (u : ℝ) * x + C ∧ (u : ℝ) * x + C < a + 1 := by
  have hu' : (0 : ℝ) < u := by exact_mod_cast hu
  obtain ⟨h1, h2⟩ := h
  rw [← sub_div, div_lt_iff₀ hu'] at h1
  rw [← sub_div, lt_div_iff₀ hu'] at h2
  constructor <;> linarith

end CertifiedBoxLP
