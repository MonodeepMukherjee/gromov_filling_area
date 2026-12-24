/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.TorusCover
public import GromovFillingArea.TorusCell
public import GromovFillingArea.TorusObjective
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The calibration form at a point

Twelve functions `F_i` on the plane with values in `[-6, 6]`, `|F_i - F_{i+1}| ≤ 1` and
`|F_0 + F_11| ≤ 1` have cells `cellN (F_i x)` that form an admissible box (`adm_cells`). At a point
where the functions and their unit ramps are differentiable, the calibration form

  `calForm F x = ∑_{i<j} ∑_{a,b} W_{j-i}(a, b) · jac (ramp_a ∘ F_i, ramp_b ∘ F_j) x`

only sees the active cells (`calForm_eq`), so the certified inequality `bound_of_adm` applies:
`|calForm F x| ≤ 1048578` once the gradients have length at most one (`abs_form_le`).
-/

@[expose] public section

namespace TorusForm

open TorusCalibration TorusCell TorusBoundary TorusObjective Finset Filter Topology

/-! ### The certified inequality as a sum -/

/-- The determinant of two plane vectors. -/
def det2 (v w : ℝ × ℝ) : ℝ := v.1 * w.2 - v.2 * w.1

/-- The certified form for the cells `c` and the vectors `v`. -/
noncomputable def boxForm (c : ℕ → ℕ) (v : ℕ → ℝ × ℝ) : ℝ :=
  ∑ i ∈ range 12, ∑ j ∈ range 12, if i < j then W (j - i) (c i) (c j) * det2 (v i) (v j) else 0

theorem boxForm_eq (c : ℕ → ℕ) (v : ℕ → ℝ × ℝ) :
    boxForm c v = formW ((List.range 12).map c) ((List.range 12).map v) := by
  simp only [boxForm, sum_range_succ, sum_range_zero, det2, List.range, List.range.loop,
    List.map, formW, rowW]
  norm_num
  ring

/-- The certified inequality, in absolute value. -/
theorem abs_form_le {c : ℕ → ℕ} (hc : Adm ((List.range 12).map c)) {v : ℕ → ℝ × ℝ}
    (hv : ∀ i < 12, (v i).1 ^ 2 + (v i).2 ^ 2 ≤ 1) : |boxForm c v| ≤ 1048578 := by
  have key : ∀ w : ℕ → ℝ × ℝ, (∀ i < 12, (w i).1 ^ 2 + (w i).2 ^ 2 ≤ 1) →
      boxForm c w ≤ 1048578 := by
    intro w hw
    rw [boxForm_eq]
    refine bound_of_adm hc _ (by simp) fun z hz => ?_
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hz
    exact hw i (List.mem_range.1 hi)
  have hneg : boxForm c (fun i => ((v i).1, -(v i).2)) = -boxForm c v := by
    simp only [boxForm, ← sum_neg_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    split_ifs
    · simp only [det2]
      ring
    · simp
  have h1 := key v hv
  have h2 := key (fun i => ((v i).1, -(v i).2)) fun i hi => by simpa using hv i hi
  rw [hneg] at h2
  exact abs_le.2 ⟨by linarith, h1⟩

/-! ### Cells of neighbouring values -/

theorem cellOf_le_add_one {x y : ℝ} (h : x - y ≤ 1) : cellOf x ≤ cellOf y + 1 := by
  have a1 := Int.ceil_lt_add_one x
  have a2 := Int.le_ceil y
  have a3 := Int.floor_le x
  have a4 := Int.lt_floor_add_one y
  unfold cellOf
  split_ifs with hx hy hy
  · have : (⌈x⌉ : ℝ) < ⌈y⌉ + 2 := by linarith
    have : ⌈x⌉ < ⌈y⌉ + 2 := by exact_mod_cast this
    omega
  · have h1 : ⌈x⌉ ≤ 1 := Int.ceil_le.2 (by push_cast; linarith)
    have h2 : -1 ≤ ⌊y⌋ := Int.le_floor.2 (by push_cast; linarith)
    omega
  · have h1 : ⌊x⌋ < 1 := Int.floor_lt.2 (by push_cast; linarith)
    have h2 : 0 < ⌈y⌉ := Int.ceil_pos.2 hy
    omega
  · have : (⌊x⌋ : ℝ) < ⌊y⌋ + 2 := by linarith
    have : ⌊x⌋ < ⌊y⌋ + 2 := by exact_mod_cast this
    omega

theorem cellOf_range {x : ℝ} (h : |x| ≤ 6) : -6 ≤ cellOf x ∧ cellOf x ≤ 5 := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  unfold cellOf
  split_ifs with hx
  · have a1 : 0 < ⌈x⌉ := Int.ceil_pos.2 hx
    have a2 : ⌈x⌉ ≤ 6 := Int.ceil_le.2 (by push_cast; linarith)
    omega
  · have a1 : -6 ≤ ⌊x⌋ := Int.le_floor.2 (by push_cast; linarith)
    have a2 : ⌊x⌋ < 1 := Int.floor_lt.2 (by push_cast; linarith)
    omega

theorem cellOf_add {x y : ℝ} (h : |x + y| ≤ 1) :
    -2 ≤ cellOf x + cellOf y ∧ cellOf x + cellOf y ≤ 0 := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  have a1 := Int.ceil_lt_add_one x
  have a2 := Int.le_ceil x
  have a3 := Int.floor_le x
  have a4 := Int.lt_floor_add_one x
  have b1 := Int.ceil_lt_add_one y
  have b2 := Int.le_ceil y
  have b3 := Int.floor_le y
  have b4 := Int.lt_floor_add_one y
  unfold cellOf
  split_ifs with hx hy hy
  · have c1 : 0 < ⌈x⌉ := Int.ceil_pos.2 hx
    have c2 : 0 < ⌈y⌉ := Int.ceil_pos.2 hy
    have : (⌈x⌉ : ℝ) + ⌈y⌉ < 3 := by linarith
    have : ⌈x⌉ + ⌈y⌉ < 3 := by exact_mod_cast this
    omega
  · have c1 : (⌈x⌉ : ℝ) + ⌊y⌋ < 2 := by linarith
    have c2 : ⌈x⌉ + ⌊y⌋ < 2 := by exact_mod_cast c1
    have c3 : (-2 : ℝ) < ⌈x⌉ + ⌊y⌋ := by linarith
    have c4 : -2 < ⌈x⌉ + ⌊y⌋ := by exact_mod_cast c3
    omega
  · have c1 : (⌊x⌋ : ℝ) + ⌈y⌉ < 2 := by linarith
    have c2 : ⌊x⌋ + ⌈y⌉ < 2 := by exact_mod_cast c1
    have c3 : (-2 : ℝ) < ⌊x⌋ + ⌈y⌉ := by linarith
    have c4 : -2 < ⌊x⌋ + ⌈y⌉ := by exact_mod_cast c3
    omega
  · have c1 : ⌊x⌋ < 1 := Int.floor_lt.2 (by push_cast; linarith)
    have c2 : ⌊y⌋ < 1 := Int.floor_lt.2 (by push_cast; linarith)
    have c3 : (-3 : ℝ) < ⌊x⌋ + ⌊y⌋ := by linarith
    have c4 : -3 < ⌊x⌋ + ⌊y⌋ := by exact_mod_cast c3
    omega

/-- The active cell, as an index in `{0, …, 11}`. -/
noncomputable def cellN (x : ℝ) : ℕ := (cellOf x + 6).toNat

theorem cellN_cast {x : ℝ} (h : |x| ≤ 6) : (cellN x : ℤ) = cellOf x + 6 :=
  Int.toNat_of_nonneg (by have := cellOf_range h; omega)

/-- **The cells form an admissible box.** -/
theorem adm_cells {u : ℕ → ℝ} (hr : ∀ i < 12, |u i| ≤ 6) (hs : ∀ i < 11, |u i - u (i + 1)| ≤ 1)
    (hc : |u 0 + u 11| ≤ 1) : Adm ((List.range 12).map fun i => cellN (u i)) := by
  have hc' : ∀ i < 12, (cellN (u i) : ℤ) = cellOf (u i) + 6 := fun i hi => cellN_cast (hr i hi)
  have hR : ∀ i < 12, cellN (u i) ≤ 11 := fun i hi => by
    have h1 := hc' i hi
    have h2 := cellOf_range (hr i hi)
    omega
  have hN : ∀ i < 11, Near (cellN (u i)) (cellN (u (i + 1))) := fun i hi => by
    have h1 := hc' i (by omega)
    have h2 := hc' (i + 1) (by omega)
    obtain ⟨h3, h4⟩ := abs_le.1 (hs i hi)
    have h5 := cellOf_le_add_one h4
    have h6 := cellOf_le_add_one (x := u (i + 1)) (y := u i) (by linarith)
    unfold Near
    omega
  have hC : Near (cellN (u 11)) (11 - cellN (u 0)) := by
    have h1 := hc' 0 (by norm_num)
    have h2 := hc' 11 (by norm_num)
    have h3 := cellOf_add hc
    have h4 := hR 0 (by norm_num)
    unfold Near
    omega
  refine ⟨by simp, fun a ha => ?_, ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ha
    exact hR i (List.mem_range.1 hi)
  · simp only [List.range, List.range.loop, List.map, List.headD_cons, List.cons_append,
      List.nil_append, List.isChain_cons_cons, List.isChain_singleton, and_true]
    exact ⟨hN 0 (by norm_num), hN 1 (by norm_num), hN 2 (by norm_num), hN 3 (by norm_num),
      hN 4 (by norm_num), hN 5 (by norm_num), hN 6 (by norm_num), hN 7 (by norm_num),
      hN 8 (by norm_num), hN 9 (by norm_num), hN 10 (by norm_num), hC⟩

/-! ### Derivatives of the unit ramps -/

theorem clampc_nonneg (a : ℤ) (x : ℝ) : 0 ≤ clampc a x := le_max_left _ _

theorem clampc_le_one (a : ℤ) (x : ℝ) : clampc a x ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

theorem clampc_int (a m : ℤ) : clampc a m = 0 ∨ clampc a m = 1 := by
  rw [clampc_cast]
  unfold clampZ
  rcases (show max 0 (min 1 (m - a)) = 0 ∨ max 0 (min 1 (m - a)) = 1 by omega) with h | h <;>
    simp [h]

/-- The twelve ramps add up to `x + 6` on `[-6, 6]`. -/
theorem sum_clampc {x : ℝ} (h : |x| ≤ 6) :
    ∑ a ∈ range 12, clampc ((a : ℤ) - 6) x = x + 6 := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  have key : ∀ n : ℕ, ∑ a ∈ range n, clampc ((a : ℤ) - 6) x = max 0 (min (n : ℝ) (x + 6)) := by
    intro n
    induction n with
    | zero => simp [min_eq_left (by linarith : (0 : ℝ) ≤ x + 6)]
    | succ n ih =>
      rw [sum_range_succ, ih]
      unfold clampc
      push_cast
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      rcases le_total (x + 6) n with h3 | h3
      · rw [min_eq_right h3, min_eq_right (by linarith : x + 6 ≤ (n : ℝ) + 1),
          min_eq_right (by linarith : x - ((n : ℝ) - 6) ≤ 1),
          max_eq_left (by linarith : x - ((n : ℝ) - 6) ≤ 0), add_zero]
      · rw [min_eq_left h3, max_eq_right hn]
        rcases le_total (x + 6) (n + 1) with h4 | h4
        · rw [min_eq_right h4, min_eq_right (by linarith : x - ((n : ℝ) - 6) ≤ 1),
            max_eq_right (by linarith : 0 ≤ x - ((n : ℝ) - 6)), max_eq_right (by linarith)]
          ring
        · rw [min_eq_left h4, min_eq_left (by linarith : 1 ≤ x - ((n : ℝ) - 6)),
            max_eq_right zero_le_one, max_eq_right (by linarith)]
  rw [key 12, min_eq_right (by push_cast; linarith), max_eq_right (by linarith)]

section Fderiv

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- At an integer value all ramps have zero derivative: they are at a minimum or a maximum. -/
theorem fderiv_clampc_int (a m : ℤ) {F : V → ℝ} {x : V} (hx : F x = m) :
    fderiv ℝ (fun y => clampc a (F y)) x = 0 := by
  rcases clampc_int a m with h | h
  · exact IsLocalMin.fderiv_eq_zero (Eventually.of_forall fun y => by
      simp only [hx, h]
      exact clampc_nonneg _ _)
  · exact IsLocalMax.fderiv_eq_zero (Eventually.of_forall fun y => by
      simp only [hx, h]
      exact clampc_le_one _ _)

/-- **The cell rule at every point of differentiability**, integer values included. -/
theorem fderiv_clampc {F : V → ℝ} {x : V} (hF : DifferentiableAt ℝ F x)
    (hr : ∀ y, |F y| ≤ 6)
    (hcl : ∀ a : ℕ, a < 12 → DifferentiableAt ℝ (fun y => clampc ((a : ℤ) - 6) (F y)) x)
    (a : ℕ) :
    fderiv ℝ (fun y => clampc ((a : ℤ) - 6) (F y)) x =
      if a = cellN (F x) then fderiv ℝ F x else 0 := by
  by_cases hint : F x ∈ Set.range (Int.cast : ℤ → ℝ)
  · obtain ⟨m, hm⟩ := hint
    have hz : fderiv ℝ F x = 0 := by
      have h1 : F = fun y => (∑ a ∈ range 12, clampc ((a : ℤ) - 6) (F y)) - 6 := by
        funext y
        rw [sum_clampc (hr y)]
        ring
      rw [h1, fderiv_sub_const, fderiv_fun_sum fun a ha => hcl a (mem_range.1 ha)]
      exact sum_eq_zero fun a _ => fderiv_clampc_int _ m hm.symm
    rw [fderiv_clampc_int _ m hm.symm, hz, ite_self]
  · have h := (clampc_hasDerivAt ((a : ℤ) - 6) hint).comp_hasFDerivAt x hF.hasFDerivAt
    have h' : fderiv ℝ (fun y => clampc ((a : ℤ) - 6) (F y)) x = _ := h.fderiv
    rw [h']
    have hc := cellN_cast (hr x)
    by_cases hac : a = cellN (F x)
    · have : cellOf (F x) = (a : ℤ) - 6 := by omega
      simp [hac, this]
    · have : cellOf (F x) ≠ (a : ℤ) - 6 := by omega
      simp [hac, this]

end Fderiv

/-! ### The calibration form -/

/-- The gradient of a function on the plane, as a pair. -/
noncomputable def grad (F : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    ℝ × ℝ :=
  (fderiv ℝ F x (EuclideanSpace.single 0 1), fderiv ℝ F x (EuclideanSpace.single 1 1))

/-- The calibration form of twelve functions. -/
noncomputable def calForm (F : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    ℝ :=
  ∑ i ∈ range 12, ∑ j ∈ range 12, if i < j then ∑ a ∈ range 12, ∑ b ∈ range 12,
    (wtZ (j - i) a b : ℝ) * det2 (grad (fun y => clampc ((a : ℤ) - 6) (F i y)) x)
      (grad (fun y => clampc ((b : ℤ) - 6) (F j y)) x) else 0

/-- Only the active cells contribute to the calibration form. -/
theorem calForm_eq {F : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hr : ∀ i < 12, ∀ y, |F i y| ≤ 6) (hF : ∀ i < 12, DifferentiableAt ℝ (F i) x)
    (hcl : ∀ i < 12, ∀ a : ℕ, a < 12 →
      DifferentiableAt ℝ (fun y => clampc ((a : ℤ) - 6) (F i y)) x) :
    calForm F x = boxForm (fun i => cellN (F i x)) (fun i => grad (F i) x) := by
  have hg : ∀ i < 12, ∀ a : ℕ, grad (fun y => clampc ((a : ℤ) - 6) (F i y)) x =
      if a = cellN (F i x) then grad (F i) x else 0 := by
    intro i hi a
    unfold grad
    rw [fderiv_clampc (hF i hi) (hr i hi) (hcl i hi) a]
    split_ifs <;> rfl
  have hcell : ∀ i < 12, cellN (F i x) ∈ range 12 := fun i hi => by
    have h1 := cellN_cast (hr i hi x)
    have h2 := cellOf_range (hr i hi x)
    rw [mem_range]
    omega
  refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
  rw [mem_range] at hi hj
  split_ifs with hij
  · rw [sum_eq_single_of_mem _ (hcell i hi), sum_eq_single_of_mem _ (hcell j hj)]
    · rw [hg i hi, hg j hj]
      simp only [↓reduceIte, wtZ, W, Int.cast_sub, Int.cast_natCast, Int.cast_ofNat]
    · intro b _ hbj
      rw [hg j hj b]
      simp only [hbj, ↓reduceIte, det2, Prod.fst_zero, Prod.snd_zero, mul_zero, sub_zero]
    · intro a _ hai
      refine sum_eq_zero fun b _ => ?_
      rw [hg i hi a]
      simp only [hai, ↓reduceIte, det2, Prod.fst_zero, Prod.snd_zero, zero_mul, sub_zero,
        mul_zero]
  · rfl

end TorusForm
