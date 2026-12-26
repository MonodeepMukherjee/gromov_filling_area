/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.Petrie21Psd
public import GromovFillingArea.Petrie21Table

/-!
# The kernel test of one word

A word is a list `l = [l_0, …, l_20]` of cells `0 ≤ l_i ≤ 16`. The calibration needs (`Bound`)

  `∑_{i<j} W_{j-i}(l_i, l_j) det (z_i, z_j) ≤ 1048731`  for plane vectors with `|z_i| ≤ 1`.

* `matL l`: the packed antisymmetric matrix of `l`; `leaf l D`: the test of
  `GromovFillingArea.Petrie21Psd` with the packed diagonal `D`;
* `bound_of_leaf`: a successful test proves `Bound l`;
* `bound_of_rotL`, `bound_of_reverse`: the shift `l ↦ [l_1, …, l_20, 16 - l_0]` and the reversal
  do not change the truth of `Bound`.
-/

@[expose] public section

namespace Petrie21Calibration

open Petrie21Psd PetrieDigits Finset

/-! ### The matrix of a word -/

/-- The packed row `∑_j (W_{k+j}(a, l_j) + 2¹⁹) X^j`. -/
noncomputable def rowp (a : ℕ) (l : List ℕ) : ℕ → ℕ :=
  List.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
    (fun b _ ih k => Nat.add (wt k a b) (Nat.mul cX (ih (Nat.succ k)))) l

/-- The packed column `∑_j (2¹⁹ - W_{k+j}(a, l_j)) X^(21 j)`. -/
noncomputable def colp (a : ℕ) (l : List ℕ) : ℕ → ℕ :=
  List.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
    (fun b _ ih k => Nat.add (Nat.sub 1048576 (wt k a b)) (Nat.mul cXN (ih (Nat.succ k)))) l

/-- The packed antisymmetric matrix of a word, with offset `2¹⁹`. -/
noncomputable def matL (l : List ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun a t ih =>
    Nat.add (Nat.add (Nat.add 524288 (Nat.mul cX (rowp a t 1))) (Nat.mul cXN (colp a t 1)))
      (Nat.mul (Nat.pow 2 2816) ih)) l

/-- The test of the word `l` with the packed diagonal `D`. -/
noncomputable def leaf (l : List ℕ) (D : ℕ) : Bool := test (matL l) D

/-- The entries of the antisymmetric matrix of a word. -/
noncomputable def ent (l : List ℕ) (i j : ℕ) : ℤ :=
  if i < j then wz (j - i) (l.getD i 0) (l.getD j 0)
  else if j < i then -wz (i - j) (l.getD j 0) (l.getD i 0) else 0

theorem ent_cons_succ (a : ℕ) (l : List ℕ) (i j : ℕ) :
    ent (a :: l) (i + 1) (j + 1) = ent l i j := by
  simp [ent]

theorem ent_zero_succ (a : ℕ) (l : List ℕ) (j : ℕ) :
    ent (a :: l) 0 (j + 1) = wz (1 + j) a (l.getD j 0) := by
  simp [ent, add_comm]

theorem ent_succ_zero (a : ℕ) (l : List ℕ) (j : ℕ) :
    ent (a :: l) (j + 1) 0 = -wz (1 + j) a (l.getD j 0) := by
  simp [ent, add_comm]

theorem ent_zero_zero (l : List ℕ) : ent l 0 0 = 0 := by simp [ent]

theorem ent_antisymm (l : List ℕ) (i j : ℕ) : ent l i j = -ent l j i := by
  unfold ent
  rcases lt_trichotomy i j with h | h | h
  · simp [h, h.not_gt]
  · simp [h]
  · simp [h, h.not_gt]

theorem abs_wz_le (k a b : ℕ) : |wz k a b| ≤ 2 ^ 19 := by
  have := wt_lt k a b
  unfold wz
  rw [abs_le]
  omega

theorem abs_ent_le (l : List ℕ) (i j : ℕ) : |ent l i j| ≤ 2 ^ 19 := by
  unfold ent
  split_ifs
  · exact abs_wz_le _ _ _
  · rw [abs_neg]
    exact abs_wz_le _ _ _
  · norm_num

theorem rowp_cast (a : ℕ) : ∀ (l : List ℕ) (k : ℕ), ((rowp a l k : ℕ) : ℤ) =
    ∑ j ∈ range l.length, (2 ^ 19 + wz (k + j) a (l.getD j 0)) * 2 ^ (128 * j)
  | [], _ => by simp [rowp]
  | b :: l, k => by
    have h : rowp a (b :: l) k = wt k a b + 2 ^ 128 * rowp a l (k + 1) := rfl
    rw [h, List.length_cons, sum_range_succ']
    push_cast
    rw [rowp_cast a l (k + 1), mul_sum, add_comm]
    congr 1
    · refine sum_congr rfl fun j _ => ?_
      rw [List.getD_cons_succ, show k + 1 + j = k + (j + 1) by ring, Nat.mul_succ, pow_add]
      ring
    · simp [wz]

set_option exponentiation.threshold 3000 in
theorem colp_cast (a : ℕ) : ∀ (l : List ℕ) (k : ℕ), ((colp a l k : ℕ) : ℤ) =
    ∑ j ∈ range l.length, (2 ^ 19 - wz (k + j) a (l.getD j 0)) * 2 ^ (128 * (21 * j))
  | [], _ => by simp [colp]
  | b :: l, k => by
    have h : colp a (b :: l) k = (1048576 - wt k a b) + cXN * colp a l (k + 1) := rfl
    have hw := wt_lt k a b
    rw [h, cXN_eq, List.length_cons, sum_range_succ']
    rw [Nat.cast_add, Nat.cast_sub hw.le, Nat.cast_mul, colp_cast a l (k + 1), mul_sum, add_comm]
    congr 1
    · refine sum_congr rfl fun j _ => ?_
      rw [List.getD_cons_succ, show k + 1 + j = k + (j + 1) by ring, Nat.mul_succ 21 j,
        Nat.mul_add, pow_add]
      push_cast
      ring
    · simp only [mul_zero, pow_zero, mul_one, add_zero, List.getD_cons_zero, wz]
      push_cast
      ring

set_option exponentiation.threshold 3000 in
theorem matL_cast : ∀ l : List ℕ, ((matL l : ℕ) : ℤ) =
    ∑ i ∈ range l.length, ∑ j ∈ range l.length, (2 ^ 19 + ent l i j) * 2 ^ (128 * (21 * i + j))
  | [] => by simp [matL]
  | a :: l => by
    have h : matL (a :: l) = 524288 + 2 ^ 128 * rowp a l 1 + cXN * colp a l 1 +
      2 ^ 2816 * matL l := rfl
    rw [h, cXN_eq, List.length_cons, sum_range_succ']
    simp only [sum_range_succ' _ l.length, sum_add_distrib]
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
      rowp_cast, colp_cast, matL_cast l, mul_sum, mul_sum, mul_sum]
    have e1 : ∀ i ∈ range l.length, ((2 ^ 2816 : ℕ) : ℤ) * ∑ j ∈ range l.length,
        (2 ^ 19 + ent l i j) * 2 ^ (128 * (21 * i + j)) = ∑ j ∈ range l.length,
        (2 ^ 19 + ent (a :: l) (i + 1) (j + 1)) * 2 ^ (128 * (21 * (i + 1) + (j + 1))) := by
      intro i _
      rw [mul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [ent_cons_succ, show 128 * (21 * (i + 1) + (j + 1)) = 2816 + 128 * (21 * i + j) by ring,
        pow_add]
      push_cast
      ring
    have e2 : ∀ j ∈ range l.length, ((2 ^ 128 : ℕ) : ℤ) *
        ((2 ^ 19 + wz (1 + j) a (l.getD j 0)) * 2 ^ (128 * j)) =
        (2 ^ 19 + ent (a :: l) 0 (j + 1)) * 2 ^ (128 * (21 * 0 + (j + 1))) := by
      intro j _
      rw [ent_zero_succ, show 128 * (21 * 0 + (j + 1)) = 128 + 128 * j by ring, pow_add]
      push_cast
      ring
    have e3 : ∀ j ∈ range l.length, ((2 ^ (128 * 21) : ℕ) : ℤ) *
        ((2 ^ 19 - wz (1 + j) a (l.getD j 0)) * 2 ^ (128 * (21 * j))) =
        (2 ^ 19 + ent (a :: l) (j + 1) 0) * 2 ^ (128 * (21 * (j + 1) + 0)) := by
      intro j _
      rw [ent_succ_zero, show 128 * (21 * (j + 1) + 0) = 128 * 21 + 128 * (21 * j) by ring,
        pow_add]
      push_cast
      ring
    rw [sum_congr rfl e1, sum_congr rfl e2, sum_congr rfl e3, ent_zero_zero]
    simp only [mul_zero, add_zero, pow_zero, mul_one]
    push_cast
    ring

/-! ### The inequality of a word -/

/-- `∑_j W_{k+j}(a, l_j) det (z, z_j)` with `z = (x, y)`. -/
noncomputable def rowW (a : ℕ) (x y : ℝ) : List ℕ → List (ℝ × ℝ) → ℕ → ℝ
  | b :: l, z :: zs, k => W k a b * (x * z.2 - y * z.1) + rowW a x y l zs (k + 1)
  | _, _, _ => 0

/-- `∑_{i<j} W_{j-i}(l_i, l_j) det (z_i, z_j)`. -/
noncomputable def formW : List ℕ → List (ℝ × ℝ) → ℝ
  | a :: l, z :: zs => rowW a z.1 z.2 l zs 1 + formW l zs
  | _, _ => 0

/-- The inequality wanted for the word `l`. -/
def Bound (l : List ℕ) : Prop :=
  ∀ zs : List (ℝ × ℝ), zs.length = 21 → (∀ z ∈ zs, z.1 ^ 2 + z.2 ^ 2 ≤ 1) →
    formW l zs ≤ 1048731

theorem rowW_eq_sum (a : ℕ) (x y : ℝ) : ∀ (l : List ℕ) (zs : List (ℝ × ℝ)) (k : ℕ),
    l.length = zs.length → rowW a x y l zs k = ∑ j ∈ range l.length,
      W (k + j) a (l.getD j 0) * (x * (zs.getD j 0).2 - y * (zs.getD j 0).1)
  | [], [], _, _ => by simp [rowW]
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | b :: l, z :: zs, k, h => by
    rw [rowW, rowW_eq_sum a x y l zs (k + 1) (by simpa using h), List.length_cons,
      sum_range_succ', add_comm]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    rw [List.getD_cons_succ, List.getD_cons_succ, show k + 1 + j = k + (j + 1) by ring]

/-- The form of a word, as a bilinear form of its antisymmetric matrix. -/
theorem formW_eq_sum : ∀ (l : List ℕ) (zs : List (ℝ × ℝ)), l.length = zs.length →
    formW l zs = ∑ i ∈ range l.length, ∑ j ∈ range l.length,
      (ent l i j : ℝ) * (zs.getD i 0).1 * (zs.getD j 0).2
  | [], [], _ => by simp [formW]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | a :: l, z :: zs, h => by
    have h' : l.length = zs.length := by simpa using h
    rw [formW, formW_eq_sum l zs h', rowW_eq_sum a z.1 z.2 l zs 1 h', List.length_cons,
      sum_range_succ']
    simp only [sum_range_succ' _ l.length, sum_add_distrib, ent_cons_succ, ent_zero_succ,
      ent_succ_zero, ent_zero_zero, List.getD_cons_succ, List.getD_cons_zero, W, mul_sub,
      sum_sub_distrib]
    have e1 : ∑ j ∈ range l.length, ((-wz (1 + j) a (l.getD j 0) : ℤ) : ℝ) *
        (zs.getD j 0).1 * z.2 = -∑ j ∈ range l.length, (wz (1 + j) a (l.getD j 0) : ℝ) *
          (z.2 * (zs.getD j 0).1) := by
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun j _ => ?_
      push_cast
      ring
    have e2 : ∑ j ∈ range l.length, (wz (1 + j) a (l.getD j 0) : ℝ) * z.1 * (zs.getD j 0).2 =
        ∑ j ∈ range l.length, (wz (1 + j) a (l.getD j 0) : ℝ) * (z.1 * (zs.getD j 0).2) :=
      sum_congr rfl fun j _ => by ring
    rw [e1, e2]
    push_cast
    ring

/-- **Soundness of the word test.** -/
theorem bound_of_leaf {l : List ℕ} {D : ℕ} (hl : l.length = 21) (h : leaf l D = true) :
    Bound l := by
  intro zs hzs hz
  have hb : ∀ i j, 0 ≤ 2 ^ 19 + ent l i j := fun i j => by
    have := abs_le.1 (abs_ent_le l i j)
    omega
  have hm : matL l = enc 128 (fun P => (2 ^ 19 + ent l (P / 21) (P % 21)).toNat) 441 :=
    eq_enc_of_ez (F := fun i j => 2 ^ 19 + ent l i j) (fun i _ j _ => hb i j) (by
      rw [matL_cast, hl]
      rfl)
  have hdig : ∀ i j, j < 21 → (((2 ^ 19 + ent l ((21 * i + j) / 21)
      ((21 * i + j) % 21)).toNat : ℕ) : ℤ) - 2 ^ 19 = ent l i j := fun i j hj => by
    rw [show (21 * i + j) / 21 = i by omega, show (21 * i + j) % 21 = j by omega,
      Int.toNat_of_nonneg (hb i j)]
    ring
  unfold leaf at h
  rw [hm] at h
  have key := test_sound (fun P _ => ?_) (fun i hi j hj => ?_) h
    (x := fun i => (zs.getD i 0).1) (y := fun i => (zs.getD i 0).2) fun i hi => ?_
  · rw [formW_eq_sum l zs (hl.trans hzs.symm), hl]
    refine le_trans (le_of_eq ?_) key
    refine sum_congr rfl fun i _ => sum_congr rfl fun j hj => ?_
    rw [← hdig i j (mem_range.1 hj)]
    push_cast
    ring
  · rw [Int.toNat_of_nonneg (hb _ _), add_sub_cancel_left]
    exact abs_ent_le l _ _
  · rw [hdig i j hj, hdig j i hi, ent_antisymm]
  · have hi' : i < zs.length := by omega
    have h1 : zs.getD i 0 = zs[i] := by simp [List.getD, hi']
    simp only [h1]
    exact hz _ (List.getElem_mem hi')

/-! ### Symmetries of the form -/

/-- `∑_i W_{j + (n - 1 - i)}(l_i, b) det (z_i, z)`, for a list `l` of length `n`. -/
noncomputable def colW (b : ℕ) (z : ℝ × ℝ) : List ℕ → List (ℝ × ℝ) → ℕ → ℝ
  | a :: l, y :: ys, j => W (j + l.length) a b * (y.1 * z.2 - y.2 * z.1) + colW b z l ys j
  | _, _, _ => 0

theorem rowW_append (a b : ℕ) (x y : ℝ) (z : ℝ × ℝ) : ∀ (l : List ℕ) (zs : List (ℝ × ℝ)) (k : ℕ),
    l.length = zs.length → rowW a x y (l ++ [b]) (zs ++ [z]) k =
      rowW a x y l zs k + W (k + l.length) a b * (x * z.2 - y * z.1)
  | [], [], _, _ => by simp [rowW]
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | c :: l, w :: zs, k, h => by
    simp only [List.cons_append, rowW, List.length_cons]
    rw [rowW_append a b x y z l zs (k + 1) (by simpa using h),
      show k + 1 + l.length = k + (l.length + 1) by ring]
    ring

theorem formW_append (b : ℕ) (z : ℝ × ℝ) : ∀ (l : List ℕ) (zs : List (ℝ × ℝ)),
    l.length = zs.length → formW (l ++ [b]) (zs ++ [z]) = formW l zs + colW b z l zs 1
  | [], [], _ => by simp [formW, rowW, colW]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | c :: l, w :: zs, h => by
    have h' : l.length = zs.length := by simpa using h
    simp only [List.cons_append, formW, colW]
    rw [rowW_append c b w.1 w.2 z l zs 1 h', formW_append b z l zs h']
    ring

theorem colW_append (b c : ℕ) (z w : ℝ × ℝ) : ∀ (l : List ℕ) (zs : List (ℝ × ℝ)) (j : ℕ),
    l.length = zs.length → colW b z (l ++ [c]) (zs ++ [w]) j =
      colW b z l zs (j + 1) + W j c b * (w.1 * z.2 - w.2 * z.1)
  | [], [], _, _ => by simp [colW]
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | a :: l, y :: ys, j, h => by
    simp only [List.cons_append, colW, List.length_append, List.length_cons, List.length_nil]
    rw [colW_append b c z w l ys j (by simpa using h),
      show j + (l.length + (0 + 1)) = j + 1 + l.length by ring]
    ring

/-- The row of the first entry equals the column of the entry twenty-one places later. -/
theorem rowW_eq_colW (a : ℕ) (ha : a ≤ 16) (x y : ℝ) : ∀ (l : List ℕ) (zs : List (ℝ × ℝ)) (k : ℕ),
    l.length = zs.length → k + l.length = 21 → 1 ≤ k → (∀ b ∈ l, b ≤ 16) →
    rowW a x y l zs k = colW (16 - a) (-x, -y) l zs 1
  | [], [], _, _, _, _, _ => by simp [rowW, colW]
  | [], _ :: _, _, h, _, _, _ => by simp at h
  | _ :: _, [], _, h, _, _, _ => by simp at h
  | b :: l, z :: zs, k, h, hk, hk1, hl => by
    simp only [rowW, colW]
    simp only [List.length_cons] at hk
    rw [rowW_eq_colW a ha x y l zs (k + 1) (by simpa using h) (by omega) (by omega)
      fun c hc => hl c (List.mem_cons_of_mem _ hc)]
    have hb := hl b List.mem_cons_self
    have h1 := wt_rot k (by omega) (by omega) a (by omega) b (by omega)
    rw [show 21 - k = 1 + l.length by omega] at h1
    simp only [W, wz, h1]
    ring

/-- Mirror image of a vector. -/
def refl (z : ℝ × ℝ) : ℝ × ℝ := (z.1, -z.2)

theorem rowW_eq_colW_reverse (a : ℕ) (ha : a ≤ 16) (x y : ℝ) :
    ∀ (l : List ℕ) (zs : List (ℝ × ℝ)) (k : ℕ),
    l.length = zs.length → k + l.length ≤ 21 → (∀ b ∈ l, b ≤ 16) →
    colW a (x, -y) l.reverse (zs.map refl).reverse k = rowW a x y l zs k
  | [], [], _, _, _, _ => by simp [rowW, colW]
  | [], _ :: _, _, h, _, _ => by simp at h
  | _ :: _, [], _, h, _, _ => by simp at h
  | b :: l, z :: zs, k, h, hk, hl => by
    simp only [List.length_cons] at hk
    simp only [List.reverse_cons, List.map_cons]
    rw [colW_append _ _ _ _ _ _ _ (by simpa using h),
      rowW_eq_colW_reverse a ha x y l zs (k + 1) (by simpa using h) (by omega)
      fun c hc => hl c (List.mem_cons_of_mem _ hc)]
    have hb := hl b List.mem_cons_self
    have h1 := wt_symm k (by omega) a (by omega) b (by omega)
    simp only [rowW, refl, W, wz, h1]
    ring

theorem formW_reverse : ∀ (l : List ℕ) (zs : List (ℝ × ℝ)), l.length = zs.length →
    l.length ≤ 21 → (∀ b ∈ l, b ≤ 16) →
    formW l.reverse (zs.map refl).reverse = formW l zs
  | [], [], _, _, _ => by simp [formW]
  | [], _ :: _, h, _, _ => by simp at h
  | _ :: _, [], h, _, _ => by simp at h
  | b :: l, z :: zs, h, hk, hl => by
    simp only [List.length_cons] at hk
    simp only [List.reverse_cons, List.map_cons]
    have hl' : ∀ c ∈ l, c ≤ 16 := fun c hc => hl c (List.mem_cons_of_mem _ hc)
    rw [formW_append _ _ _ _ (by simpa using h), formW_reverse l zs (by simpa using h)
      (by omega) hl']
    simp only [formW]
    rw [show refl z = (z.1, -z.2) from rfl,
      rowW_eq_colW_reverse b (hl b List.mem_cons_self) z.1 z.2 l zs 1 (by simpa using h)
      (by omega) hl']
    ring

/-- The shift `[l_0, …, l_20] ↦ [l_1, …, l_20, 16 - l_0]`. -/
def rotL : List ℕ → List ℕ
  | [] => []
  | a :: t => t ++ [16 - a]

theorem bound_of_rotL {l : List ℕ} (hl : l.length = 21) (hd : ∀ a ∈ l, a ≤ 16)
    (h : Bound (rotL l)) : Bound l := by
  intro zs hzs hz
  match l, zs, hl, hzs with
  | a :: t, z :: ys, hl, hzs =>
    have hl' : t.length = 20 := by simpa using hl
    have hy' : ys.length = 20 := by simpa using hzs
    have ht : ∀ b ∈ t, b ≤ 16 := fun b hb => hd b (List.mem_cons_of_mem _ hb)
    have h1 := h (ys ++ [(-z.1, -z.2)]) (by simp [hy']) (by
      intro w hw
      rcases List.mem_append.1 hw with hw | hw
      · exact hz w (List.mem_cons_of_mem _ hw)
      · rw [List.mem_singleton.1 hw]
        have := hz z List.mem_cons_self
        simpa using this)
    simp only [rotL] at h1
    rw [formW_append _ _ _ _ (hl'.trans hy'.symm)] at h1
    simp only [formW]
    rw [rowW_eq_colW a (hd a List.mem_cons_self) z.1 z.2 t ys 1 (hl'.trans hy'.symm)
      (by omega) le_rfl ht]
    linarith

theorem bound_of_reverse {l : List ℕ} (hl : l.length = 21) (hd : ∀ a ∈ l, a ≤ 16)
    (h : Bound l.reverse) : Bound l := by
  intro zs hzs hz
  rw [← formW_reverse l zs (hl.trans hzs.symm) hl.le hd]
  refine h _ (by simpa using hzs) fun w hw => ?_
  obtain ⟨z, hz', rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hw)
  simpa [refl] using hz z hz'

end Petrie21Calibration
