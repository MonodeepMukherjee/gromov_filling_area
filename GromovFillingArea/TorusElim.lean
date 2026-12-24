/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Cast.Order.Field
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr

/-!
# A kernel-checkable positivity test for Hermitian forms

The torus calibration of `GromovFillingArea.TorusFilling` needs, for 5,659 boxes, the inequality
`2 ∑_{i<j} w_ij det (z_i, z_j) ≤ ∑ D_i |z_i|²` for twelve plane vectors. The difference is a
Hermitian form in `z ∈ ℂ¹²`, and this file provides a test for `≥ 0` that the Lean kernel can run
quickly: Gaussian elimination in natural numbers with rounding.

* `Row`, `Mat`: the strict upper triangle and the diagonal. An off-diagonal entry is a pair of
  integers `(a, b)`, each stored as a difference of two naturals (`ap - am`, `bp - bm`), and stands
  for `2 (a Re (conj z_i z_j) + b Im (conj z_i z_j))`.
* `elim`: eliminates the first variable. Quotients are rounded down; every rounding error is at
  most one unit and is paid for by subtracting `err` from the diagonal.
* `psd`: repeats this and checks that all pivots are positive.
* `psd_sound`: if `psd k M = true` then `matForm M z ≥ 0` for all `z`.

The functions are written with raw recursors and `Nat` operations, which the kernel evaluates
with GMP arithmetic.
-/

@[expose] public section

namespace TorusCalibration

/-- A row of off-diagonal entries `(ap - am, bp - bm)`. -/
inductive Row
  | nil
  | cons (ap am bp bm : ℕ) (r : Row)

/-- Diagonal entries together with the entries to their right. -/
inductive Mat
  | nil
  | cons (d : ℕ) (r : Row) (m : Mat)

/-- Cancel common parts, so that one of `ap, am` and one of `bp, bm` vanishes. -/
noncomputable def cancel (r : Row) : Row :=
  Row.rec Row.nil (fun ap am bp bm _ ih =>
    Row.cons (Nat.sub ap am) (Nat.sub am ap) (Nat.sub bp bm) (Nat.sub bm bp) ih) r

/-- Update of a row when the pivot row `(cp - cm, sp - sm) :: p` with pivot `d` is eliminated. -/
noncomputable def upd (d cp cm sp sm : ℕ) (p : Row) : Row → Row :=
  Row.rec (motive := fun _ => Row → Row) (fun _ => Row.nil)
    (fun Cp Cm Sp Sm _ ih r =>
      Row.rec (motive := fun _ => Row) Row.nil (fun ap am bp bm r' _ =>
        Row.cons
          (Nat.add ap (Nat.div (Nat.add (Nat.add (Nat.mul cp Cm) (Nat.mul cm Cp))
            (Nat.add (Nat.mul sp Sm) (Nat.mul sm Sp))) d))
          (Nat.add am (Nat.div (Nat.add (Nat.add (Nat.mul cp Cp) (Nat.mul cm Cm))
            (Nat.add (Nat.mul sp Sp) (Nat.mul sm Sm))) d))
          (Nat.add bp (Nat.div (Nat.add (Nat.add (Nat.mul cp Sm) (Nat.mul cm Sp))
            (Nat.add (Nat.mul sp Cp) (Nat.mul sm Cm))) d))
          (Nat.add bm (Nat.div (Nat.add (Nat.add (Nat.mul cp Sp) (Nat.mul cm Sm))
            (Nat.add (Nat.mul sp Cm) (Nat.mul sm Cp))) d))
          (ih r')) r) p

/-- Eliminate the first variable, with pivot `d`, pivot row `p` and error allowance `err`. -/
noncomputable def elim (d err : ℕ) (p : Row) : Mat → Mat :=
  Row.rec (motive := fun _ => Mat → Mat) (fun _ => Mat.nil)
    (fun cp cm sp sm p' ih m =>
      Mat.rec (motive := fun _ => Mat) Mat.nil (fun e r m' _ =>
        Mat.cons (Nat.sub e (Nat.add (Nat.div (Nat.add (Nat.mul (Nat.add cp cm) (Nat.add cp cm))
            (Nat.mul (Nat.add sp sm) (Nat.add sp sm))) d) err))
          (upd d cp cm sp sm p' r) (ih m')) m) p

/-- Eliminate `k` variables and check that all pivots are positive. -/
noncomputable def psd (k : ℕ) : Mat → Bool :=
  Nat.rec (motive := fun _ => Mat → Bool) (fun _ => true)
    (fun k' ih m => Mat.rec (motive := fun _ => Bool) true
      (fun d r m' _ => cond (Nat.ble 1 d)
        (ih (elim d (Nat.add (Nat.mul 2 k') 1) (cancel r) m')) false) m) k

/-! ### The real quadratic forms -/

/-- Number of entries of a row. -/
def Row.len : Row → ℕ
  | .nil => 0
  | .cons _ _ _ _ r => r.len + 1

/-- `M` is a `k × k` matrix. -/
def Shape : ℕ → Mat → Prop
  | 0, .nil => True
  | k + 1, .cons _ r m => r.len = k ∧ Shape k m
  | _, _ => False

/-- All diagonal entries are positive. -/
def AllPos : Mat → Prop
  | .nil => True
  | .cons d _ m => 1 ≤ d ∧ AllPos m

/-- The pairing of `z = (x, y)` with the later vectors, given by one row. -/
def rowForm (x y : ℝ) : Row → List (ℝ × ℝ) → ℝ
  | .cons ap am bp bm r, z :: zs =>
    ((ap : ℝ) - am) * (x * z.1 + y * z.2) + ((bp : ℝ) - bm) * (x * z.2 - y * z.1) +
      rowForm x y r zs
  | _, _ => 0

/-- The quadratic form of a matrix. -/
def matForm : Mat → List (ℝ × ℝ) → ℝ
  | .cons d r m, z :: zs =>
    (d : ℝ) * (z.1 ^ 2 + z.2 ^ 2) + 2 * rowForm z.1 z.2 r zs + matForm m zs
  | _, _ => 0

/-- First component of the linear form `∑ (a_j - i b_j) z_j` of a row. -/
def linP : Row → List (ℝ × ℝ) → ℝ
  | .cons ap am bp bm r, z :: zs =>
    ((ap : ℝ) - am) * z.1 + ((bp : ℝ) - bm) * z.2 + linP r zs
  | _, _ => 0

/-- Second component of the linear form `∑ (a_j - i b_j) z_j` of a row. -/
def linR : Row → List (ℝ × ℝ) → ℝ
  | .cons ap am bp bm r, z :: zs =>
    ((ap : ℝ) - am) * z.2 - ((bp : ℝ) - bm) * z.1 + linR r zs
  | _, _ => 0

/-- `∑ |z_j|²`. -/
def sqSum : List (ℝ × ℝ) → ℝ
  | [] => 0
  | z :: zs => z.1 ^ 2 + z.2 ^ 2 + sqSum zs

theorem sqSum_nonneg : ∀ zs : List (ℝ × ℝ), 0 ≤ sqSum zs
  | [] => le_rfl
  | z :: zs => by
    have := sqSum_nonneg zs
    simp only [sqSum]
    positivity

theorem rowForm_eq (x y : ℝ) : ∀ (r : Row) (zs : List (ℝ × ℝ)),
    rowForm x y r zs = x * linP r zs + y * linR r zs
  | .nil, _ => by simp [rowForm, linP, linR]
  | .cons _ _ _ _ _, [] => by simp [rowForm, linP, linR]
  | .cons ap am bp bm r, z :: zs => by
    simp only [rowForm, linP, linR, rowForm_eq x y r zs]
    ring

theorem cast_sub_sub (a b : ℕ) : ((a - b : ℕ) : ℝ) - ((b - a : ℕ) : ℝ) = (a : ℝ) - b := by
  rcases le_total a b with h | h
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_sub h]
    push_cast
    ring
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_sub h]
    push_cast
    ring

theorem cancel_cons (ap am bp bm : ℕ) (r : Row) : cancel (.cons ap am bp bm r) =
    .cons (ap - am) (am - ap) (bp - bm) (bm - bp) (cancel r) := rfl

theorem linP_cancel : ∀ (r : Row) (zs : List (ℝ × ℝ)), linP (cancel r) zs = linP r zs
  | .nil, _ => rfl
  | .cons _ _ _ _ _, [] => rfl
  | .cons ap am bp bm r, z :: zs => by
    rw [cancel_cons]
    simp only [linP, linP_cancel r zs, cast_sub_sub]

theorem linR_cancel : ∀ (r : Row) (zs : List (ℝ × ℝ)), linR (cancel r) zs = linR r zs
  | .nil, _ => rfl
  | .cons _ _ _ _ _, [] => rfl
  | .cons ap am bp bm r, z :: zs => by
    rw [cancel_cons]
    simp only [linR, linR_cancel r zs, cast_sub_sub]

theorem len_cancel : ∀ r : Row, (cancel r).len = r.len
  | .nil => rfl
  | .cons ap am bp bm r => by
    rw [cancel_cons]
    simp only [Row.len, len_cancel r]

/-- Rows in which one of `ap, am` and one of `bp, bm` vanishes. -/
def Cancelled : Row → Prop
  | .nil => True
  | .cons ap am bp bm r => (ap = 0 ∨ am = 0) ∧ (bp = 0 ∨ bm = 0) ∧ Cancelled r

theorem cancelled_cancel : ∀ r : Row, Cancelled (cancel r)
  | .nil => trivial
  | .cons ap am bp bm r => by
    rw [cancel_cons]
    refine ⟨?_, ?_, cancelled_cancel r⟩ <;> omega

/-! ### Rounding -/

/-- Rounding down a quotient changes it by at most one unit. -/
theorem cast_div_bounds (n d : ℕ) (hd : 0 < d) :
    ((n / d : ℕ) : ℝ) ≤ (n : ℝ) / d ∧ (n : ℝ) / d ≤ ((n / d : ℕ) : ℝ) + 1 := by
  refine ⟨Nat.cast_div_le, ?_⟩
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  rw [div_le_iff₀ hd']
  have h : n ≤ (n / d + 1) * d := by
    have h1 := Nat.div_add_mod n d
    have h2 := Nat.mod_lt n hd
    nlinarith
  exact_mod_cast h

/-- The difference of two rounded quotients is the exact quotient up to one unit. -/
theorem round_diff (m n d : ℕ) (hd : 0 < d) :
    |(((m / d : ℕ) : ℝ) - ((n / d : ℕ) : ℝ)) - ((m : ℝ) - n) / d| ≤ 1 := by
  obtain ⟨h1, h2⟩ := cast_div_bounds m d hd
  obtain ⟨h3, h4⟩ := cast_div_bounds n d hd
  rw [sub_div, abs_le]
  constructor <;> linarith

/-- An error `(e, f)` with `|e|, |f| ≤ 1` costs at most `|z|² + |z'|²`. -/
theorem error_le {e f : ℝ} (he : |e| ≤ 1) (hf : |f| ≤ 1) (x y u v : ℝ) :
    e * (x * u + y * v) + f * (x * v - y * u) ≤ (x ^ 2 + y ^ 2) + (u ^ 2 + v ^ 2) := by
  have h1 : e * (x * u + y * v) ≤ (x ^ 2 + y ^ 2 + (u ^ 2 + v ^ 2)) / 2 := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) he).trans ?_
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (x + u), sq_nonneg (y + v), sq_nonneg (x - u),
      sq_nonneg (y - v)]
  have h2 : f * (x * v - y * u) ≤ (x ^ 2 + y ^ 2 + (u ^ 2 + v ^ 2)) / 2 := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) hf).trans ?_
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (x + v), sq_nonneg (y + u), sq_nonneg (x - v),
      sq_nonneg (y - u)]
  linarith

/-! ### One elimination step -/

theorem upd_cons (d cp cm sp sm Cp Cm Sp Sm ap am bp bm : ℕ) (p r : Row) :
    upd d cp cm sp sm (.cons Cp Cm Sp Sm p) (.cons ap am bp bm r) =
      .cons (ap + ((cp * Cm + cm * Cp) + (sp * Sm + sm * Sp)) / d)
        (am + ((cp * Cp + cm * Cm) + (sp * Sp + sm * Sm)) / d)
        (bp + ((cp * Sm + cm * Sp) + (sp * Cp + sm * Cm)) / d)
        (bm + ((cp * Sp + cm * Sm) + (sp * Cm + sm * Cp)) / d) (upd d cp cm sp sm p r) := rfl

theorem len_upd (d cp cm sp sm : ℕ) : ∀ p r : Row, p.len = r.len →
    (upd d cp cm sp sm p r).len = p.len
  | .nil, _, _ => rfl
  | .cons _ _ _ _ _, .nil, h => by simp [Row.len] at h
  | .cons Cp Cm Sp Sm p, .cons ap am bp bm r, h => by
    rw [upd_cons]
    simp only [Row.len] at h ⊢
    rw [len_upd d cp cm sp sm p r (by omega)]

/-- The effect of the rounded update on one row. -/
theorem rowForm_upd (d cp cm sp sm : ℕ) (hd : 0 < d) (x y : ℝ) :
    ∀ (p r : Row) (zs : List (ℝ × ℝ)), p.len = r.len → zs.length = p.len →
      2 * rowForm x y (upd d cp cm sp sm p r) zs ≤ 2 * rowForm x y r zs -
        2 * ((((cp : ℝ) - cm) * x + ((sp : ℝ) - sm) * y) * linP p zs +
          (((cp : ℝ) - cm) * y - ((sp : ℝ) - sm) * x) * linR p zs) / d +
        2 * p.len * (x ^ 2 + y ^ 2) + 2 * sqSum zs
  | .nil, .nil, [], _, _ => by simp [upd, rowForm, linP, linR, Row.len, sqSum]
  | .nil, .cons _ _ _ _ _, _, h, _ => by simp [Row.len] at h
  | .nil, .nil, _ :: _, _, h => by simp [Row.len] at h
  | .cons _ _ _ _ _, .nil, _, h, _ => by simp [Row.len] at h
  | .cons _ _ _ _ _, .cons _ _ _ _ _, [], _, h => by simp [Row.len] at h
  | .cons Cp Cm Sp Sm p, .cons ap am bp bm r, z :: zs, h, h' => by
    have ih := rowForm_upd d cp cm sp sm hd x y p r zs (by simpa [Row.len] using h)
      (by simpa [Row.len] using h')
    rw [upd_cons]
    have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
    have ea := round_diff ((cp * Cm + cm * Cp) + (sp * Sm + sm * Sp))
      ((cp * Cp + cm * Cm) + (sp * Sp + sm * Sm)) d hd
    have eb := round_diff ((cp * Sm + cm * Sp) + (sp * Cp + sm * Cm))
      ((cp * Sp + cm * Sm) + (sp * Cm + sm * Cp)) d hd
    have key := error_le ea eb x y z.1 z.2
    simp only [rowForm, linP, linR, sqSum, Row.len]
    push_cast at key ⊢
    have expand : ∀ A B P R X Y : ℝ, (A * (X + P) + B * (Y + R)) / d =
        (A * X + B * Y) / d + (A * P + B * R) / d := fun A B P R X Y => by
      field_simp
      ring
    have e1 : 2 * ((((cp : ℝ) - cm) * x + ((sp : ℝ) - sm) * y) *
          (((Cp : ℝ) - Cm) * z.1 + ((Sp : ℝ) - Sm) * z.2 + linP p zs) +
        (((cp : ℝ) - cm) * y - ((sp : ℝ) - sm) * x) *
          (((Cp : ℝ) - Cm) * z.2 - ((Sp : ℝ) - Sm) * z.1 + linR p zs)) / d =
        2 * ((((cp : ℝ) - cm) * x + ((sp : ℝ) - sm) * y) *
            (((Cp : ℝ) - Cm) * z.1 + ((Sp : ℝ) - Sm) * z.2) +
          (((cp : ℝ) - cm) * y - ((sp : ℝ) - sm) * x) *
            (((Cp : ℝ) - Cm) * z.2 - ((Sp : ℝ) - Sm) * z.1)) / d +
        2 * ((((cp : ℝ) - cm) * x + ((sp : ℝ) - sm) * y) * linP p zs +
          (((cp : ℝ) - cm) * y - ((sp : ℝ) - sm) * x) * linR p zs) / d := by
      field_simp
      ring
    rw [e1]
    have e2 : 2 * ((((cp : ℝ) - cm) * x + ((sp : ℝ) - sm) * y) *
            (((Cp : ℝ) - Cm) * z.1 + ((Sp : ℝ) - Sm) * z.2) +
          (((cp : ℝ) - cm) * y - ((sp : ℝ) - sm) * x) *
            (((Cp : ℝ) - Cm) * z.2 - ((Sp : ℝ) - Sm) * z.1)) / d =
        -2 * ((((cp : ℝ) * Cm + cm * Cp + (sp * Sm + sm * Sp) -
            (cp * Cp + cm * Cm + (sp * Sp + sm * Sm))) / d) * (x * z.1 + y * z.2) +
          (((cp : ℝ) * Sm + cm * Sp + (sp * Cp + sm * Cm) -
            (cp * Sp + cm * Sm + (sp * Cm + sm * Cp))) / d) * (x * z.2 - y * z.1)) := by
      field_simp
      ring
    rw [e2]
    linarith

theorem elim_cons (d err cp cm sp sm e : ℕ) (p r : Row) (m : Mat) :
    elim d err (.cons cp cm sp sm p) (.cons e r m) =
      .cons (e - (((cp + cm) * (cp + cm) + (sp + sm) * (sp + sm)) / d + err))
        (upd d cp cm sp sm p r) (elim d err p m) := rfl

theorem shape_elim (d err : ℕ) : ∀ (p : Row) (m : Mat), Shape p.len m →
    Shape p.len (elim d err p m)
  | .nil, _, _ => trivial
  | .cons _ _ _ _ _, .nil, h => h
  | .cons cp cm sp sm p, .cons e r m, h => by
    rw [elim_cons]
    exact ⟨by rw [len_upd _ _ _ _ _ _ _ h.1.symm], shape_elim d err p m h.2⟩

theorem allPos_of_elim (d err : ℕ) : ∀ (p : Row) (m : Mat), Shape p.len m →
    AllPos (elim d err p m) → AllPos m
  | .nil, .nil, _, _ => trivial
  | .nil, .cons _ _ _, h, _ => h.elim
  | .cons _ _ _ _ _, .nil, _, _ => trivial
  | .cons cp cm sp sm p, .cons e r m, h, h' => by
    rw [elim_cons] at h'
    exact ⟨h'.1.trans (Nat.sub_le _ _), allPos_of_elim d err p m h.2 h'.2⟩

/-- The new diagonal entry, provided no truncation took place. -/
theorem cast_diag_le (e cp cm sp sm d err : ℕ) (hd : 0 < d) (hc : cp = 0 ∨ cm = 0)
    (hs : sp = 0 ∨ sm = 0)
    (h : 1 ≤ e - (((cp + cm) * (cp + cm) + (sp + sm) * (sp + sm)) / d + err)) :
    ((e - (((cp + cm) * (cp + cm) + (sp + sm) * (sp + sm)) / d + err) : ℕ) : ℝ) ≤
      e - (((cp : ℝ) - cm) ^ 2 + ((sp : ℝ) - sm) ^ 2) / d + 1 - err := by
  rw [Nat.cast_sub (by omega)]
  obtain ⟨-, h2⟩ := cast_div_bounds ((cp + cm) * (cp + cm) + (sp + sm) * (sp + sm)) d hd
  have e1 : (((cp + cm) * (cp + cm) + (sp + sm) * (sp + sm) : ℕ) : ℝ) =
      ((cp : ℝ) - cm) ^ 2 + ((sp : ℝ) - sm) ^ 2 := by
    rcases hc with rfl | rfl <;> rcases hs with rfl | rfl <;> push_cast <;> ring
  rw [e1] at h2
  push_cast at h2 ⊢
  linarith

/-- **Elimination step.** With the rounding allowance `err`, the eliminated matrix is below the
Schur complement. -/
theorem matForm_elim (d err : ℕ) (hd : 0 < d) :
    ∀ (p : Row) (m : Mat) (zs : List (ℝ × ℝ)), Shape p.len m → zs.length = p.len →
      Cancelled p → AllPos (elim d err p m) →
      matForm (elim d err p m) zs ≤ matForm m zs - (linP p zs ^ 2 + linR p zs ^ 2) / d +
        (2 * p.len + 1 - err) * sqSum zs
  | .nil, .nil, [], _, _, _, _ => by simp [elim, matForm, linP, linR, sqSum]
  | .nil, .nil, _ :: _, _, h, _, _ => by simp [Row.len] at h
  | .nil, .cons _ _ _, _, h, _, _, _ => h.elim
  | .cons _ _ _ _ _, .nil, _, h, _, _, _ => h.elim
  | .cons _ _ _ _ _, .cons _ _ _, [], _, h, _, _ => by simp [Row.len] at h
  | .cons cp cm sp sm p, .cons e r m, z :: zs, h, h', hp, hpos => by
    rw [elim_cons] at hpos ⊢
    have ih := matForm_elim d err hd p m zs h.2 (by simpa [Row.len] using h') hp.2.2 hpos.2
    have h1 := cast_diag_le e cp cm sp sm d err hd hp.1 hp.2.1 hpos.1
    have h2 := rowForm_upd d cp cm sp sm hd z.1 z.2 p r zs h.1.symm
      (by simpa [Row.len] using h')
    have hz : 0 ≤ z.1 ^ 2 + z.2 ^ 2 := by positivity
    have h3 := mul_le_mul_of_nonneg_right h1 hz
    have hS := sqSum_nonneg zs
    have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
    simp only [matForm, linP, linR, sqSum, Row.len]
    push_cast
    have e1 : ((((cp : ℝ) - cm) * z.1 + ((sp : ℝ) - sm) * z.2 + linP p zs) ^ 2 +
          (((cp : ℝ) - cm) * z.2 - ((sp : ℝ) - sm) * z.1 + linR p zs) ^ 2) / d =
        (((cp : ℝ) - cm) ^ 2 + ((sp : ℝ) - sm) ^ 2) / d * (z.1 ^ 2 + z.2 ^ 2) +
        2 * ((((cp : ℝ) - cm) * z.1 + ((sp : ℝ) - sm) * z.2) * linP p zs +
          (((cp : ℝ) - cm) * z.2 - ((sp : ℝ) - sm) * z.1) * linR p zs) / d +
        (linP p zs ^ 2 + linR p zs ^ 2) / d := by
      field_simp
      ring
    rw [e1]
    nlinarith

/-! ### Soundness -/

theorem psd_succ (k d : ℕ) (r : Row) (m : Mat) : psd (k + 1) (.cons d r m) =
    cond (Nat.ble 1 d) (psd k (elim d (2 * k + 1) (cancel r) m)) false := rfl

theorem psd_succ_iff {k d : ℕ} {r : Row} {m : Mat} (h : psd (k + 1) (.cons d r m) = true) :
    1 ≤ d ∧ psd k (elim d (2 * k + 1) (cancel r) m) = true := by
  rw [psd_succ] at h
  cases hd : Nat.ble 1 d with
  | false => rw [hd] at h; exact absurd h (by simp)
  | true => rw [hd] at h; exact ⟨Nat.le_of_ble_eq_true hd, h⟩

theorem allPos_of_psd : ∀ (k : ℕ) (M : Mat), Shape k M → psd k M = true → AllPos M
  | 0, .nil, _, _ => trivial
  | 0, .cons _ _ _, h, _ => h.elim
  | _ + 1, .nil, h, _ => h.elim
  | k + 1, .cons d r m, h, h' => by
    obtain ⟨hd, h2⟩ := psd_succ_iff h'
    have hl : (cancel r).len = k := (len_cancel r).trans h.1
    have hs : Shape (cancel r).len m := by rw [hl]; exact h.2
    refine ⟨hd, allPos_of_elim d (2 * k + 1) (cancel r) m hs ?_⟩
    refine allPos_of_psd k _ ?_ h2
    have := shape_elim d (2 * k + 1) (cancel r) m hs
    rwa [hl] at this

/-- **Soundness of the kernel test**: `psd k M = true` implies `matForm M z ≥ 0`. -/
theorem psd_sound : ∀ (k : ℕ) (M : Mat), Shape k M → psd k M = true →
    ∀ zs : List (ℝ × ℝ), zs.length = k → 0 ≤ matForm M zs
  | 0, .nil, _, _, _, _ => by simp [matForm]
  | 0, .cons _ _ _, h, _, _, _ => h.elim
  | _ + 1, .nil, h, _, _, _ => h.elim
  | _ + 1, .cons _ _ _, _, _, [], h => by simp at h
  | k + 1, .cons d r m, h, h', z :: zs, hz => by
    obtain ⟨hd, h2⟩ := psd_succ_iff h'
    have hl : (cancel r).len = k := (len_cancel r).trans h.1
    have hs : Shape (cancel r).len m := by rw [hl]; exact h.2
    have hs' : Shape k (elim d (2 * k + 1) (cancel r) m) := by
      have := shape_elim d (2 * k + 1) (cancel r) m hs
      rwa [hl] at this
    have hzs : zs.length = k := by simpa using hz
    have ih := psd_sound k _ hs' h2 zs hzs
    have h3 := matForm_elim d (2 * k + 1) hd (cancel r) m zs hs (hzs.trans hl.symm)
      (cancelled_cancel r) (allPos_of_psd k _ hs' h2)
    rw [linP_cancel, linR_cancel, hl] at h3
    simp only [matForm, rowForm_eq]
    have hd' : (0 : ℝ) < d := by exact_mod_cast hd
    have h4 : (d : ℝ) * (z.1 ^ 2 + z.2 ^ 2) + 2 * (z.1 * linP r zs + z.2 * linR r zs) +
        (linP r zs ^ 2 + linR r zs ^ 2) / d =
        ((d * z.1 + linP r zs) ^ 2 + (d * z.2 + linR r zs) ^ 2) / d := by
      field_simp
      ring
    have h5 : 0 ≤ ((d * z.1 + linP r zs) ^ 2 + (d * z.2 + linR r zs) ^ 2) / d := by positivity
    push_cast at h3
    nlinarith

end TorusCalibration
