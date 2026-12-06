/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.FourierJordanBound

/-!
# The orthogonal mixing matrices `U_N` (Chen–Li–Zhong, Lemmas 3.1–3.2)

Index modes from `0`: mode `k` has frequency `2k + 1` and weight `wt k = 1 / (2k + 1)`.
With `cc k = 1/√(1 + 4 wt k²)` and `ss k = 2 wt k · cc k`, the matrix `U_N = R₂ ⋯ R_N` of
Givens rotations has first column `gv n` and `k`-th column `colv n k`. We prove

* `orthogonalMatrix_mem`: the matrix is orthogonal,
* `exists_mixing_matrix`: every row `j` satisfies the domination inequality
  `∑_{k ≥ 1} |U j k| / (2k + 1) < |U j 0|`, which makes each boundary trace a Jordan curve.
-/

@[expose] public section

noncomputable section

namespace FourierJordan

/-- Weight `1 / (2k + 1)` of mode `k` (0-indexed). -/
def wt (k : ℕ) : ℝ := 1 / (2 * (k : ℝ) + 1)

theorem wt_pos (k : ℕ) : 0 < wt k := by unfold wt; positivity

theorem wt_le_third {k : ℕ} (hk : 1 ≤ k) : wt k ≤ 1 / 3 := by
  unfold wt
  have : (1 : ℝ) ≤ k := by exact_mod_cast hk
  exact one_div_le_one_div_of_le (by norm_num) (by linarith)

/-- Rotation cosine `1 / √(1 + 4 wt²)`. -/
def cc (k : ℕ) : ℝ := 1 / Real.sqrt (1 + 4 * wt k ^ 2)

/-- Rotation sine `2 wt · cc`. -/
def ss (k : ℕ) : ℝ := 2 * wt k * cc k

theorem cc_pos (k : ℕ) : 0 < cc k := by
  unfold cc
  have := wt_pos k
  positivity

theorem cc_sq_mul (k : ℕ) : cc k ^ 2 * (1 + 4 * wt k ^ 2) = 1 := by
  unfold cc
  have h : 0 < 1 + 4 * wt k ^ 2 := by positivity
  rw [div_pow, Real.sq_sqrt h.le]
  field_simp

theorem cc_sq_add_ss_sq (k : ℕ) : cc k ^ 2 + ss k ^ 2 = 1 := by
  unfold ss
  linear_combination cc_sq_mul k

theorem cc_le_one (k : ℕ) : cc k ≤ 1 := by
  by_contra h
  rw [not_le] at h
  nlinarith [cc_sq_mul k, mul_nonneg (sq_nonneg (cc k)) (sq_nonneg (wt k))]

theorem ss_nonneg (k : ℕ) : 0 ≤ ss k := by
  unfold ss
  have := wt_pos k
  have := cc_pos k
  positivity

theorem ss_le_two_wt (k : ℕ) : ss k ≤ 2 * wt k := by
  have := mul_le_mul_of_nonneg_left (cc_le_one k) (wt_pos k).le
  unfold ss
  linarith

/-- `cc ≥ 1 - 2 wt²` (for `k ≥ 1`, i.e. `wt ≤ 1/3`). -/
theorem one_sub_le_cc {k : ℕ} (hk : 1 ≤ k) : 1 - 2 * wt k ^ 2 ≤ cc k := by
  by_contra h
  rw [not_le] at h
  have hw := wt_le_third hk
  have hw0 := wt_pos k
  set u := wt k ^ 2 with hu
  have hu1 : u ≤ 1 / 9 := by nlinarith
  have hr : 0 < 1 - 2 * u := by linarith
  have h1 : cc k ^ 2 < (1 - 2 * u) ^ 2 := by nlinarith [cc_pos k]
  have h2 : (1 - 2 * u) ^ 2 * (1 + 4 * u) ≤ 1 := by
    nlinarith [mul_nonneg (sq_nonneg u) (by linarith : (0 : ℝ) ≤ 12 - 16 * u)]
  have h3 := cc_sq_mul k
  rw [← hu] at h3
  nlinarith

/-- Columns of the first Givens products: `gv k` is the first column of `R₁ ⋯ R_k`. -/
def gv : ℕ → ℕ → ℝ
  | 0, i => if i = 0 then 1 else 0
  | k + 1, i => cc (k + 1) * gv k i + ss (k + 1) * (if i = k + 1 then 1 else 0)

theorem gv_eq_zero {k i : ℕ} (h : k < i) : gv k i = 0 := by
  induction k generalizing i with
  | zero => simp only [gv]; rw [ite_eq_right (by omega)]
  | succ k ih =>
    have h1 : gv k i = 0 := ih (by omega)
    simp only [gv, h1, mul_zero, zero_add]
    rw [ite_eq_right (by omega), mul_zero]

theorem sum_mix (N m : ℕ) (hm : m < N) (g : ℕ → ℝ) (a b a' b' : ℝ) :
    ∑ i ∈ Finset.range N, (a * g i + b * (if i = m then 1 else 0)) *
        (a' * g i + b' * (if i = m then 1 else 0)) =
      a * a' * ∑ i ∈ Finset.range N, g i ^ 2 + (a * b' + a' * b) * g m + b * b' := by
  have h : ∀ i, (a * g i + b * (if i = m then 1 else 0)) *
      (a' * g i + b' * (if i = m then 1 else 0)) =
      a * a' * g i ^ 2 + ((a * b' + a' * b) * g m + b * b') * (if i = m then 1 else 0) := by
    intro i
    by_cases hi : i = m
    · subst hi; simp; ring
    · simp [hi]; ring
  simp_rw [h]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hs : ∑ i ∈ Finset.range N, (if i = m then (1 : ℝ) else 0) = 1 := by
    simp [Finset.sum_ite_eq', hm]
  rw [hs]
  ring

theorem sum_sq_gv {N : ℕ} : ∀ k, k < N → ∑ i ∈ Finset.range N, gv k i ^ 2 = 1
  | 0, hk => by
    have : ∀ i, gv 0 i ^ 2 = if i = 0 then (1 : ℝ) else 0 := by
      intro i; by_cases hi : i = 0 <;> simp [gv, hi]
    simp [this, Finset.sum_ite_eq', hk]
  | k + 1, hk => by
    have ih := sum_sq_gv (N := N) k (by omega)
    have h := sum_mix N (k + 1) hk (gv k) (cc (k + 1)) (ss (k + 1)) (cc (k + 1)) (ss (k + 1))
    have e : ∀ i, gv (k + 1) i ^ 2 =
        (cc (k + 1) * gv k i + ss (k + 1) * (if i = k + 1 then 1 else 0)) *
        (cc (k + 1) * gv k i + ss (k + 1) * (if i = k + 1 then 1 else 0)) := fun i => by
      rw [sq]; rfl
    simp_rw [e]
    rw [h, ih, gv_eq_zero (Nat.lt_succ_self k)]
    linear_combination cc_sq_add_ss_sq (k + 1)

/-- Products of cosines: `gv n = P • gv j` on the first `j + 1` coordinates, `P ∈ [0, 1]`,
`P ≥ 1 - 2 ∑ wt²`. -/
theorem gv_factor {j : ℕ} (n : ℕ) (hn : j ≤ n) :
    ∃ P : ℝ, 1 - 2 * ∑ k ∈ Finset.Ico j n, wt (k + 1) ^ 2 ≤ P ∧ P ≤ 1 ∧ 0 ≤ P ∧
      ∀ i ≤ j, gv n i = P * gv j i := by
  induction n, hn using Nat.le_induction with
  | base => exact ⟨1, by simp, le_refl _, zero_le_one, fun i _ => by simp⟩
  | succ n hn ih =>
    obtain ⟨P, h1, h2, h3, h4⟩ := ih
    refine ⟨cc (n + 1) * P, ?_, ?_, ?_, ?_⟩
    · rw [Finset.sum_Ico_succ_top hn]
      have hc := one_sub_le_cc (k := n + 1) (by omega)
      nlinarith [mul_le_mul_of_nonneg_right hc h3,
        mul_nonneg (sq_nonneg (wt (n + 1))) (sub_nonneg.2 h2)]
    · have := mul_le_mul_of_nonneg_left h2 (cc_pos (n + 1)).le
      linarith [cc_le_one (n + 1)]
    · exact mul_nonneg (cc_pos _).le h3
    · intro i hi
      have hne : i ≠ n + 1 := by omega
      simp only [gv, ite_eq_right hne, h4 i hi]
      ring

/-- Columns of `U_N` (`N = n + 1`): column `0` is `gv n`, column `k + 1` is
`-ss · gv k + cc · e_{k+1}`. -/
def colv (n : ℕ) : ℕ → ℕ → ℝ
  | 0, i => gv n i
  | k + 1, i => -ss (k + 1) * gv k i + cc (k + 1) * (if i = k + 1 then 1 else 0)

theorem colv_gv_orth {n k m : ℕ} (hkm : k + 1 ≤ m) (hmn : m ≤ n) :
    ∑ i ∈ Finset.range (n + 1), colv n (k + 1) i * gv m i = 0 := by
  obtain ⟨P, -, -, -, hP⟩ := gv_factor (j := k + 1) m hkm
  have hterm : ∀ i, colv n (k + 1) i * gv m i = P * (colv n (k + 1) i * gv (k + 1) i) := by
    intro i
    by_cases hi : i ≤ k + 1
    · rw [hP i hi]; ring
    · have : colv n (k + 1) i = 0 := by
        simp only [colv]
        rw [gv_eq_zero (by omega), ite_eq_right (by omega)]
        ring
      rw [this]; ring
  simp_rw [hterm]
  rw [← Finset.mul_sum]
  have h := sum_mix (n + 1) (k + 1) (by omega) (gv k) (-ss (k + 1)) (cc (k + 1))
    (cc (k + 1)) (ss (k + 1))
  have e : ∀ i, colv n (k + 1) i * gv (k + 1) i =
      (-ss (k + 1) * gv k i + cc (k + 1) * (if i = k + 1 then 1 else 0)) *
      (cc (k + 1) * gv k i + ss (k + 1) * (if i = k + 1 then 1 else 0)) := fun i => rfl
  simp_rw [e]
  rw [h, sum_sq_gv k (by omega), gv_eq_zero (Nat.lt_succ_self k)]
  ring

theorem colv_orth_lt {n k l : ℕ} (hkl : k < l) (hl : l + 1 ≤ n) :
    ∑ i ∈ Finset.range (n + 1), colv n (k + 1) i * colv n (l + 1) i = 0 := by
  have hX : colv n (k + 1) (l + 1) = 0 := by
    simp only [colv]
    rw [gv_eq_zero (by omega), ite_eq_right (by omega)]
    ring
  have e : ∀ i, colv n (k + 1) i * colv n (l + 1) i =
      (-ss (l + 1)) * (colv n (k + 1) i * gv l i) +
        cc (l + 1) * (colv n (k + 1) (l + 1) * (if i = l + 1 then 1 else 0)) := by
    intro i
    by_cases hi : i = l + 1
    · subst hi
      simp only [colv, ite_true]
      ring
    · simp only [colv, ite_eq_right hi]
      ring
  simp_rw [e]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    colv_gv_orth (k := k) (m := l) (by omega) (by omega), hX]
  simp

theorem colv_orth (n : ℕ) {k l : ℕ} (hk : k ≤ n) (hl : l ≤ n) :
    ∑ i ∈ Finset.range (n + 1), colv n k i * colv n l i = if k = l then 1 else 0 := by
  rcases k with _ | k <;> rcases l with _ | l
  · rw [ite_eq_left rfl]
    simpa [sq, colv] using sum_sq_gv (N := n + 1) n (Nat.lt_succ_self n)
  · rw [ite_eq_right (by omega)]
    calc ∑ i ∈ Finset.range (n + 1), colv n 0 i * colv n (l + 1) i
        = ∑ i ∈ Finset.range (n + 1), colv n (l + 1) i * gv n i :=
          Finset.sum_congr rfl fun i _ => by rw [mul_comm]; rfl
      _ = 0 := colv_gv_orth (k := l) (m := n) (by omega) le_rfl
  · rw [ite_eq_right (by omega)]
    exact colv_gv_orth (k := k) (m := n) (by omega) le_rfl
  · rcases lt_trichotomy k l with h | h | h
    · rw [ite_eq_right (by omega)]
      exact colv_orth_lt h hl
    · subst h
      rw [ite_eq_left rfl]
      have hm := sum_mix (n + 1) (k + 1) (by omega) (gv k) (-ss (k + 1)) (cc (k + 1))
        (-ss (k + 1)) (cc (k + 1))
      have e : ∀ i, colv n (k + 1) i * colv n (k + 1) i =
          (-ss (k + 1) * gv k i + cc (k + 1) * (if i = k + 1 then 1 else 0)) *
          (-ss (k + 1) * gv k i + cc (k + 1) * (if i = k + 1 then 1 else 0)) :=
        fun i => rfl
      simp_rw [e]
      rw [hm, sum_sq_gv k (by omega), gv_eq_zero (Nat.lt_succ_self k)]
      linear_combination cc_sq_add_ss_sq (k + 1)
    · rw [ite_eq_right (by omega)]
      calc ∑ i ∈ Finset.range (n + 1), colv n (k + 1) i * colv n (l + 1) i
          = ∑ i ∈ Finset.range (n + 1), colv n (l + 1) i * colv n (k + 1) i :=
            Finset.sum_congr rfl fun i _ => mul_comm _ _
        _ = 0 := colv_orth_lt h hk

/-- The mixing matrix `U_N` (`N = n + 1`) is orthogonal. -/
theorem orthogonalMatrix_mem (n : ℕ) :
    (Matrix.of fun (j k : Fin (n + 1)) => colv n k j) ∈
      Matrix.orthogonalGroup (Fin (n + 1)) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff' (Fin (n + 1)) ℝ]
  ext k l
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.transpose_apply, Matrix.of_apply]
  rw [Fin.sum_univ_eq_sum_range (fun i => colv n k i * colv n l i) (n + 1),
    colv_orth n (by have := k.isLt; omega) (by have := l.isLt; omega)]
  simp [Fin.ext_iff]

theorem colv_row_lt {n k j : ℕ} (h : k + 1 < j) : colv n (k + 1) j = 0 := by
  simp only [colv]
  rw [gv_eq_zero (by omega), ite_eq_right (by omega)]
  ring

theorem colv_row_diag {n j : ℕ} : colv n (j + 1) (j + 1) = cc (j + 1) := by
  simp only [colv, ite_true]
  rw [gv_eq_zero (Nat.lt_succ_self j)]
  ring

theorem abs_colv_row_tail {n k j : ℕ} (h : j ≤ k) :
    |colv n (k + 1) j| = ss (k + 1) * |gv k j| := by
  simp only [colv]
  rw [ite_eq_right (by omega), mul_zero, add_zero, neg_mul, abs_neg, abs_mul,
    abs_of_nonneg (ss_nonneg _)]

theorem wt_sq_le_telescope (n : ℕ) :
    wt (n + 1) ^ 2 ≤ 1 / (4 * ((n : ℝ) + 1)) - 1 / (4 * (((n + 1 : ℕ) : ℝ) + 1)) := by
  have hw : wt (n + 1) ^ 2 = 1 / (2 * ((n : ℝ) + 1) + 1) ^ 2 := by
    unfold wt; push_cast; rw [div_pow, one_pow]
  have hq : (1 : ℝ) / (4 * ((n : ℝ) + 1)) - 1 / (4 * (((n + 1 : ℕ) : ℝ) + 1)) =
      1 / (4 * ((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
    push_cast; field_simp; ring
  rw [hw, hq]
  exact one_div_le_one_div_of_le (by positivity) (by nlinarith)

theorem tail_sum_le {j : ℕ} (n : ℕ) (hn : j ≤ n) :
    ∑ k ∈ Finset.Ico j n, wt (k + 1) ^ 2 ≤
      1 / (4 * ((j : ℝ) + 1)) - 1 / (4 * ((n : ℝ) + 1)) := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [Finset.sum_Ico_succ_top hn]
    have := wt_sq_le_telescope n
    push_cast at this ⊢
    linarith

/-- **Lemma 3.2 (domination).** Row `j` of `U_N`: first column dominates the weighted rest. -/
theorem dominated (n j : ℕ) (hj : j ≤ n) :
    ∑ k ∈ Finset.range n, wt (k + 1) * |colv n (k + 1) j| < |gv n j| := by
  have htail : ∑ k ∈ Finset.Ico j n, wt (k + 1) * |colv n (k + 1) j| ≤
      2 * |gv j j| * ∑ k ∈ Finset.Ico j n, wt (k + 1) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk => ?_
    rw [Finset.mem_Ico] at hk
    obtain ⟨P, -, hP1, hP0, hP⟩ := gv_factor (j := j) k hk.1
    have hg : |gv k j| ≤ |gv j j| := by
      rw [hP j le_rfl, abs_mul, abs_of_nonneg hP0]
      exact mul_le_of_le_one_left (abs_nonneg _) hP1
    rw [abs_colv_row_tail hk.1]
    have h1 : ss (k + 1) * |gv k j| ≤ 2 * wt (k + 1) * |gv j j| :=
      mul_le_mul (ss_le_two_wt _) hg (abs_nonneg _) (by have := wt_pos (k + 1); positivity)
    calc wt (k + 1) * (ss (k + 1) * |gv k j|)
        ≤ wt (k + 1) * (2 * wt (k + 1) * |gv j j|) :=
          mul_le_mul_of_nonneg_left h1 (wt_pos _).le
      _ = 2 * |gv j j| * wt (k + 1) ^ 2 := by ring
  have hsplit : ∑ k ∈ Finset.range n, wt (k + 1) * |colv n (k + 1) j| =
      ∑ k ∈ Finset.range j, wt (k + 1) * |colv n (k + 1) j| +
        ∑ k ∈ Finset.Ico j n, wt (k + 1) * |colv n (k + 1) j| :=
    (Finset.sum_range_add_sum_Ico _ hj).symm
  obtain ⟨P, hPlow, hP1, hP0, hP⟩ := gv_factor (j := j) n hj
  have hS := tail_sum_le (j := j) n hj
  have hnpos : (0 : ℝ) < 1 / (4 * ((n : ℝ) + 1)) := by positivity
  rw [hsplit, hP j le_rfl]
  rcases j with _ | j
  · have h0 : gv 0 0 = 1 := by simp [gv]
    rw [Finset.sum_range_zero, zero_add, abs_mul, abs_of_nonneg hP0, h0, abs_one, mul_one]
    rw [h0, abs_one, mul_one] at htail
    have hS' : ∑ k ∈ Finset.Ico 0 n, wt (k + 1) ^ 2 < 1 / 4 := by
      have : (1 : ℝ) / (4 * (((0 : ℕ) : ℝ) + 1)) = 1 / 4 := by simp
      linarith
    linarith
  · have hd : gv (j + 1) (j + 1) = ss (j + 1) := by
      simp only [gv, ite_true]
      rw [gv_eq_zero (Nat.lt_succ_self j)]
      ring
    have hz : ∑ k ∈ Finset.range j, wt (k + 1) * |colv n (k + 1) (j + 1)| = 0 :=
      Finset.sum_eq_zero fun k hk => by
        rw [Finset.mem_range] at hk
        rw [colv_row_lt (by omega), abs_zero, mul_zero]
    rw [Finset.sum_range_succ, hz, zero_add, colv_row_diag, abs_of_pos (cc_pos _), hd,
      abs_mul, abs_of_nonneg hP0, abs_of_nonneg (ss_nonneg _)]
    rw [hd, abs_of_nonneg (ss_nonneg _)] at htail
    have hx : 0 < wt (j + 1) * cc (j + 1) := mul_pos (wt_pos _) (cc_pos _)
    have hS8 : ∑ k ∈ Finset.Ico (j + 1) n, wt (k + 1) ^ 2 < 1 / 8 := by
      have : (1 : ℝ) / (4 * (((j + 1 : ℕ) : ℝ) + 1)) ≤ 1 / 8 := by
        apply one_div_le_one_div_of_le (by norm_num)
        push_cast
        have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
        linarith
      linarith
    have hssx : ss (j + 1) = 2 * (wt (j + 1) * cc (j + 1)) := by unfold ss; ring
    rw [hssx] at htail ⊢
    set S := ∑ k ∈ Finset.Ico (j + 1) n, wt (k + 1) ^ 2
    set x := wt (j + 1) * cc (j + 1)
    nlinarith [mul_le_mul_of_nonneg_right hPlow hx.le,
      mul_pos hx (by linarith : (0 : ℝ) < 1 / 8 - S)]

/-- **Lemmas 3.1–3.2 packaged.** There is an orthogonal `U` of size `n + 1` whose rows satisfy
`∑_{k ≥ 1} |U j k| / (2k + 1) < |U j 0|`. -/
theorem exists_mixing_matrix (n : ℕ) :
    ∃ U ∈ Matrix.orthogonalGroup (Fin (n + 1)) ℝ, ∀ j : Fin (n + 1),
      ∑ k : Fin n, |U j k.succ| / (2 * ((k : ℝ) + 1) + 1) < |U j 0| := by
  refine ⟨Matrix.of fun (j k : Fin (n + 1)) => colv n k j, orthogonalMatrix_mem n,
    fun j => ?_⟩
  have h := dominated n j (by have := j.isLt; omega)
  rw [← Fin.sum_univ_eq_sum_range (fun k => wt (k + 1) * |colv n (k + 1) j|) n] at h
  have e : ∀ k : Fin n, |(Matrix.of fun (j k : Fin (n + 1)) => colv n k j) j k.succ| /
      (2 * ((k : ℝ) + 1) + 1) = wt ((k : ℕ) + 1) * |colv n ((k : ℕ) + 1) j| := by
    intro k
    simp only [Matrix.of_apply, Fin.val_succ, wt]
    push_cast
    rw [div_eq_mul_one_div, mul_comm]
  simp_rw [e]
  simpa [Matrix.of_apply, colv] using h

end FourierJordan

end

end
