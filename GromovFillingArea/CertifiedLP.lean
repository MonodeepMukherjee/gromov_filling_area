/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith

/-!
# Generic kernel-checkable certificates for sparse linear programs

Used by the generated modules `GromovFillingArea.Certified*` (see `scripts/certify_exact.py`).
An LP `maximize (∑ W_o f_o) / Dw  s.t.  f ≥ 0, ∑_(o ∈ r) c f_o ≤ 1 (r ∈ rows)` is given by
sparse rows `List (ℕ × ℕ)` of `(column, coefficient)` pairs with natural coefficients.

* `feasible_natVec`: a primal point `f = g / D` with natural numerators is feasible as soon as
  the Boolean check `rows.all (Nat.ble (natEval · g) D)` holds (by `decide +kernel`).
* Data encoding for large instances: rows are lists of packed chunks (`decodeRow`), primal
  numerators are packed digits (`unpack`, `nth`); all with raw `Nat` primitives.
* `dual_bound`: weak duality.  If `y ≥ 0` on a subset `sub ⊆ rows` and the aggregated
  column sums dominate the objective (`coef obj j * Dy ≤ coef (combine sub y) j * Dw`),
  then every feasible `f` has objective `≤ (∑ y) / Dy`.

Both reduce real-valued statements to Boolean computations on natural numbers.
-/

@[expose] public section

namespace CertifiedLP

/-- A sparse row: `(column, coefficient)` pairs. -/
abbrev Row := List (ℕ × ℕ)

/-- Real evaluation `∑ c · f j` of a sparse row. -/
noncomputable def eval (r : Row) (f : ℕ → ℝ) : ℝ := (r.map fun x => (x.2 : ℝ) * f x.1).sum

/-! The computational definitions below use raw `Nat.add`/`Nat.mul`/`Nat.beq` and structural
recursion instead of `List.sum` and typeclass arithmetic: kernel reduction then avoids
unfolding Mathlib's algebraic instance chains, which made `decide +kernel` ~100x slower. -/

/-- Natural-number evaluation `∑ c · G j` of a sparse row. -/
def natEval : Row → (ℕ → ℕ) → ℕ
  | [], _ => 0
  | x :: r, G => Nat.add (Nat.mul x.2 (G x.1)) (natEval r G)

/-- Digit `j` (width `w` bits, `m = 2 ^ w`) of a packed natural number. -/
def unpack (w m x j : ℕ) : ℕ := Nat.mod (Nat.shiftRight x (Nat.mul w j)) m

/-- Element `i` of a list of naturals (`0` out of range), by raw structural recursion. -/
def nth : List ℕ → ℕ → ℕ
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: l, i + 1 => nth l i

/-- Decode one packed chunk (base-`2^24` digits `col * 256 + coeff`, all nonzero) in front of
`rest`; `fuel` bounds the number of digits. -/
def decodeChunk : ℕ → ℕ → Row → Row
  | 0, _, rest => rest
  | fuel + 1, x, rest =>
    match Nat.beq x 0 with
    | true => rest
    | false => (Nat.shiftRight (Nat.mod x 16777216) 8, Nat.mod x 256) ::
        decodeChunk fuel (Nat.shiftRight x 24) rest

/-- Decode a row stored as a list of packed chunks (append-free, for fast kernel reduction). -/
def decodeRow : List ℕ → Row
  | [] => []
  | c :: cs => decodeChunk 16 c (decodeRow cs)

/-- Aggregated coefficient of column `j` in a sparse row. -/
def coef : Row → ℕ → ℕ
  | [], _ => 0
  | x :: r, j => Nat.add (cond (Nat.beq x.1 j) x.2 0) (coef r j)

/-- Row scaled by a natural number. -/
def scale (c : ℕ) (r : Row) : Row := r.map fun x => (x.1, Nat.mul c x.2)

/-- `c • r` prepended to `acc` (append-free). -/
def scaleOnto (c : ℕ) : Row → Row → Row
  | [], acc => acc
  | x :: r, acc => (x.1, Nat.mul c x.2) :: scaleOnto c r acc

/-- Append-free nonnegative combination `∑ y_r · r` (rows and weights zipped). -/
def combineR : List Row → List ℕ → Row
  | r :: rs, c :: cs => scaleOnto c r (combineR rs cs)
  | _, _ => []

/-- Total dual weight `∑ y_r` over the zipped rows. -/
def ysum : List Row → List ℕ → ℕ
  | _ :: rs, c :: cs => Nat.add c (ysum rs cs)
  | _, _ => 0

/-- Nonnegative combination `∑ y_r · r` as one (unaggregated) sparse row. -/
def combine (rows : List Row) (y : List ℕ) : Row :=
  (rows.zip y).flatMap fun ry => scale ry.2 ry.1

/-- The real vector `j ↦ G j / D`. -/
noncomputable def natVec (G : ℕ → ℕ) (D : ℕ) : ℕ → ℝ := fun j => (G j : ℝ) / D

/-- Feasibility for the LP with rows `rows`. -/
def Feasible (rows : List Row) (f : ℕ → ℝ) : Prop :=
  (∀ j, 0 ≤ f j) ∧ ∀ r ∈ rows, eval r f ≤ 1

@[simp] theorem eval_nil (f : ℕ → ℝ) : eval [] f = 0 := by simp [eval]

@[simp] theorem eval_cons (x : ℕ × ℕ) (r : Row) (f : ℕ → ℝ) :
    eval (x :: r) f = (x.2 : ℝ) * f x.1 + eval r f := by simp [eval]

theorem eval_append (r s : Row) (f : ℕ → ℝ) : eval (r ++ s) f = eval r f + eval s f := by
  simp [eval, List.map_append, List.sum_append]

theorem eval_scale (c : ℕ) (r : Row) (f : ℕ → ℝ) : eval (scale c r) f = c * eval r f := by
  induction r with
  | nil => simp [scale]
  | cons x r ih =>
    simp only [scale, List.map_cons, eval_cons] at ih ⊢
    rw [ih, Nat.mul_eq]; push_cast; ring

theorem natEval_cons (x : ℕ × ℕ) (r : Row) (G : ℕ → ℕ) :
    natEval (x :: r) G = x.2 * G x.1 + natEval r G := rfl

theorem eval_natVec (r : Row) (g : ℕ → ℕ) (D : ℕ) :
    eval r (natVec g D) = (natEval r g : ℝ) / D := by
  induction r with
  | nil => simp [natEval]
  | cons x r ih =>
    rw [eval_cons, ih, natEval_cons, natVec]
    push_cast; ring

/-- A primal point with natural numerators passing the Boolean row check is feasible. -/
theorem feasible_natVec {rows : List Row} {g : ℕ → ℕ} {D : ℕ} (hD : 0 < D)
    (h : rows.all (fun r => Nat.ble (natEval r g) D) = true) : Feasible rows (natVec g D) := by
  refine ⟨fun j => by unfold natVec; positivity, fun r hr => ?_⟩
  have h1 : natEval r g ≤ D := Nat.le_of_ble_eq_true (List.all_eq_true.mp h r hr)
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  rw [eval_natVec, div_le_one hD']
  exact_mod_cast h1

theorem coef_cons (x : ℕ × ℕ) (r : Row) (j : ℕ) :
    coef (x :: r) j = (if x.1 = j then x.2 else 0) + coef r j := by
  change Nat.add (cond (Nat.beq x.1 j) x.2 0) (coef r j) = _
  cases hb : Nat.beq x.1 j
  · simp [Nat.ne_of_beq_eq_false hb]
  · simp [Nat.eq_of_beq_eq_true hb]

/-- A sparse row with all columns `< p` evaluates as a dense sum over `range p`. -/
theorem eval_eq_sum_coef (r : Row) (p : ℕ) (hr : r.all (fun x => Nat.blt x.1 p) = true)
    (f : ℕ → ℝ) : eval r f = ∑ j ∈ Finset.range p, (coef r j : ℝ) * f j := by
  induction r with
  | nil => simp [coef]
  | cons x r ih =>
    simp only [List.all_cons, Bool.and_eq_true, Nat.blt_eq] at hr
    rw [eval_cons, ih hr.2]
    simp only [coef_cons, Nat.cast_add, add_mul, Finset.sum_add_distrib]
    congr 1
    simp only [Nat.cast_ite, Nat.cast_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_range, hr.1, ite_true]

theorem eval_combine (ps : List (Row × ℕ)) (f : ℕ → ℝ) :
    eval (ps.flatMap fun ry => scale ry.2 ry.1) f
      = (ps.map fun ry => (ry.2 : ℝ) * eval ry.1 f).sum := by
  induction ps with
  | nil => simp [eval]
  | cons q ps ih => rw [List.flatMap_cons, eval_append, eval_scale, ih]; simp

theorem sum_scaled_le (ps : List (Row × ℕ)) (f : ℕ → ℝ) (h : ∀ q ∈ ps, eval q.1 f ≤ 1) :
    (ps.map fun ry => (ry.2 : ℝ) * eval ry.1 f).sum ≤ ((ps.map Prod.snd).sum : ℝ) := by
  induction ps with
  | nil => simp
  | cons q ps ih =>
    simp only [List.map_cons, List.sum_cons, Nat.cast_add]
    have h1 : (q.2 : ℝ) * eval q.1 f ≤ q.2 :=
      mul_le_of_le_one_right (Nat.cast_nonneg _) (h q (by simp))
    have h2 := ih (fun q' hq' => h q' (by simp [hq']))
    linarith

/-- Rows selected by in-range indices are rows. -/
theorem sub_of_idx {rows : List Row} {idx : List ℕ}
    (h : idx.all (fun i => Nat.blt i rows.length) = true) :
    ∀ r ∈ idx.map (fun i => rows.getD i []), r ∈ rows := by
  intro r hr
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr
  have hi' : i < rows.length := by simpa using List.all_eq_true.mp h i hi
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some]
  exact List.getElem_mem hi'

/-- Weak duality with a natural-number dual certificate supported on `sub ⊆ rows`. -/
theorem dual_bound {rows sub : List Row} {obj : Row} {y : List ℕ} {p Dy Dw : ℕ}
    (hDy : 0 < Dy) (hDw : 0 < Dw)
    (hsub : ∀ r ∈ sub, r ∈ rows)
    (hobj : obj.all (fun x => Nat.blt x.1 p) = true)
    (hcomb : (combine sub y).all (fun x => Nat.blt x.1 p) = true)
    (hcol : (List.range p).all
      (fun j => Nat.ble (Nat.mul (coef obj j) Dy) (Nat.mul (coef (combine sub y) j) Dw)) = true)
    (f : ℕ → ℝ) (hf : Feasible rows f) :
    eval obj f / Dw ≤ (((sub.zip y).map Prod.snd).sum : ℝ) / Dy := by
  have hDy' : (0 : ℝ) < Dy := by exact_mod_cast hDy
  have hDw' : (0 : ℝ) < Dw := by exact_mod_cast hDw
  -- termwise domination of the objective by the dual combination
  have key : eval obj f * Dy ≤ eval (combine sub y) f * Dw := by
    rw [eval_eq_sum_coef obj p hobj, eval_eq_sum_coef _ p hcomb, Finset.sum_mul,
      Finset.sum_mul]
    refine Finset.sum_le_sum fun j hj => ?_
    have hc : coef obj j * Dy ≤ coef (combine sub y) j * Dw :=
      Nat.le_of_ble_eq_true (List.all_eq_true.mp hcol j (by simpa using hj))
    have hc' : (coef obj j : ℝ) * Dy ≤ (coef (combine sub y) j : ℝ) * Dw := by
      exact_mod_cast hc
    have hfj := hf.1 j
    nlinarith
  -- the dual combination is at most `∑ y` on feasible points
  have hrow : ∀ q ∈ sub.zip y, eval q.1 f ≤ 1 := by
    intro q hq
    have hq1 : q.1 ∈ sub := (List.of_mem_zip hq).1
    exact hf.2 _ (hsub _ hq1)
  have hcy : eval (combine sub y) f ≤ (((sub.zip y).map Prod.snd).sum : ℝ) := by
    unfold combine
    rw [eval_combine]
    exact sum_scaled_le _ f hrow
  rw [div_le_div_iff₀ hDw' hDy']
  nlinarith

theorem eval_scaleOnto (c : ℕ) (r acc : Row) (f : ℕ → ℝ) :
    eval (scaleOnto c r acc) f = c * eval r f + eval acc f := by
  induction r with
  | nil => simp [scaleOnto]
  | cons x r ih =>
    simp only [scaleOnto, eval_cons, ih, Nat.mul_eq]
    push_cast; ring

theorem eval_combineR_le {rows : List Row} (f : ℕ → ℝ) :
    ∀ (sub : List Row) (y : List ℕ), (∀ r ∈ sub, r ∈ rows) → (∀ r ∈ rows, eval r f ≤ 1) →
      eval (combineR sub y) f ≤ (ysum sub y : ℝ)
  | [], y, _, _ => by cases y <;> simp [combineR, ysum]
  | _ :: _, [], _, _ => by simp [combineR, ysum]
  | r :: rs, c :: cs, hs, hr => by
    have h1 : eval r f ≤ 1 := hr r (hs r (by simp))
    have h2 := eval_combineR_le f rs cs (fun r' h' => hs r' (by simp [h'])) hr
    have h3 : (c : ℝ) * eval r f ≤ c := mul_le_of_le_one_right (Nat.cast_nonneg _) h1
    simp only [combineR, ysum, eval_scaleOnto, Nat.add_eq, Nat.cast_add]
    linarith

/-- Weak duality, append-free version: `comb` is the explicit combination `combineR sub y`
(checked once by `hcomb_eq`), so the per-column check does not recompute it. -/
theorem dual_bound' {rows sub : List Row} {obj comb : Row} {y : List ℕ} {p Dy Dw : ℕ}
    (hDy : 0 < Dy) (hDw : 0 < Dw)
    (hsub : ∀ r ∈ sub, r ∈ rows)
    (hcomb_eq : combineR sub y = comb)
    (hobj : obj.all (fun x => Nat.blt x.1 p) = true)
    (hcomb : comb.all (fun x => Nat.blt x.1 p) = true)
    (hcol : (List.range p).all
      (fun j => Nat.ble (Nat.mul (coef obj j) Dy) (Nat.mul (coef comb j) Dw)) = true)
    (f : ℕ → ℝ) (hf : Feasible rows f) :
    eval obj f / Dw ≤ (ysum sub y : ℝ) / Dy := by
  have hDy' : (0 : ℝ) < Dy := by exact_mod_cast hDy
  have hDw' : (0 : ℝ) < Dw := by exact_mod_cast hDw
  have key : eval obj f * Dy ≤ eval comb f * Dw := by
    rw [eval_eq_sum_coef obj p hobj, eval_eq_sum_coef _ p hcomb, Finset.sum_mul,
      Finset.sum_mul]
    refine Finset.sum_le_sum fun j hj => ?_
    have hc : coef obj j * Dy ≤ coef comb j * Dw :=
      Nat.le_of_ble_eq_true (List.all_eq_true.mp hcol j (by simpa using hj))
    have hc' : (coef obj j : ℝ) * Dy ≤ (coef comb j : ℝ) * Dw := by exact_mod_cast hc
    have hfj := hf.1 j
    nlinarith
  have hcy : eval comb f ≤ (ysum sub y : ℝ) := by
    rw [← hcomb_eq]; exact eval_combineR_le f sub y hsub hf.2
  rw [div_le_div_iff₀ hDw' hDy']
  nlinarith

end CertifiedLP
