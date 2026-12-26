/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.Petrie21Cover
public import GromovFillingArea.TorusForm

/-!
# The Petrie-cube calibration form

Twenty-one functions `F_0, …, F_20` with values in `[-11, 11]`, `|F_i - F_{i+1}| ≤ 1` and
`|F_0 + F_20| ≤ 1` have cells `cellN (F_i x) ∈ {0, …, 21}` that form an admissible list
(`adm_cells`). At a point where the functions and their unit ramps are differentiable, the form

  `calForm F x = ∑_{i<j} ∑_{a,b} W_{j-i}(mrg a, mrg b) · jac (ramp_a ∘ F_i, ramp_b ∘ F_j) x`

only sees the active cells (`calForm_eq`), so `bound_of_adm` gives `|calForm F x| ≤ 1048731`
once the gradients have length at most one (`abs_form_le`).
-/

@[expose] public section

namespace Petrie21Form

open Petrie21Calibration TorusForm TorusCell TorusBoundary Finset Filter Topology

/-- The certified form for the cells `c` and the vectors `v`. -/
noncomputable def boxForm (c : ℕ → ℕ) (v : ℕ → ℝ × ℝ) : ℝ :=
  ∑ i ∈ range 21, ∑ j ∈ range 21,
    if i < j then W (j - i) (mrg (c i)) (mrg (c j)) * det2 (v i) (v j) else 0

theorem getD_map_range {α : Type*} (f : ℕ → α) (d : α) {i : ℕ} (hi : i < 21) :
    ((List.range 21).map f).getD i d = f i := by
  simp [List.getD, hi]

theorem boxForm_eq (c : ℕ → ℕ) (v : ℕ → ℝ × ℝ) :
    boxForm c v = formW (((List.range 21).map c).map mrg) ((List.range 21).map v) := by
  rw [formW_eq_sum _ _ (by simp), List.map_map]
  simp only [List.length_map, List.length_range]
  have h1 : ∀ i ∈ range 21, ∀ j ∈ range 21,
      (ent ((List.range 21).map (mrg ∘ c)) i j : ℝ) *
        (((List.range 21).map v).getD i 0).1 * (((List.range 21).map v).getD j 0).2 =
      (if i < j then W (j - i) (mrg (c i)) (mrg (c j)) * ((v i).1 * (v j).2) else 0) -
        (if j < i then W (i - j) (mrg (c j)) (mrg (c i)) * ((v i).1 * (v j).2) else 0) := by
    intro i hi j hj
    rw [mem_range] at hi hj
    unfold ent W
    rw [getD_map_range v 0 hi, getD_map_range v 0 hj, getD_map_range (mrg ∘ c) 0 hi,
      getD_map_range (mrg ∘ c) 0 hj]
    simp only [Function.comp]
    split_ifs
    · omega
    · ring
    · push_cast
      ring
    · simp
  rw [sum_congr rfl fun i hi => sum_congr rfl (h1 i hi)]
  simp only [sum_sub_distrib]
  rw [sum_comm (f := fun i j => if j < i then _ else _), ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  split_ifs
  · simp only [det2]
    ring
  · simp

/-- The certified inequality, in absolute value. -/
theorem abs_form_le {c : ℕ → ℕ} (hc : Adm ((List.range 21).map c)) {v : ℕ → ℝ × ℝ}
    (hv : ∀ i < 21, (v i).1 ^ 2 + (v i).2 ^ 2 ≤ 1) : |boxForm c v| ≤ 1048731 := by
  have key : ∀ w : ℕ → ℝ × ℝ, (∀ i < 21, (w i).1 ^ 2 + (w i).2 ^ 2 ≤ 1) →
      boxForm c w ≤ 1048731 := by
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

theorem cellOf_range {x : ℝ} (h : |x| ≤ 11) : -11 ≤ cellOf x ∧ cellOf x ≤ 10 := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  unfold cellOf
  split_ifs with hx
  · have a1 : 0 < ⌈x⌉ := Int.ceil_pos.2 hx
    have a2 : ⌈x⌉ ≤ 11 := Int.ceil_le.2 (by push_cast; linarith)
    omega
  · have a1 : -11 ≤ ⌊x⌋ := Int.le_floor.2 (by push_cast; linarith)
    have a2 : ⌊x⌋ < 1 := Int.floor_lt.2 (by push_cast; linarith)
    omega

/-- The active cell, as an index in `{0, …, 21}`. -/
noncomputable def cellN (x : ℝ) : ℕ := (cellOf x + 11).toNat

theorem cellN_cast {x : ℝ} (h : |x| ≤ 11) : (cellN x : ℤ) = cellOf x + 11 :=
  Int.toNat_of_nonneg (by have := cellOf_range h; omega)

/-- **The cells form an admissible list.** -/
theorem adm_cells {u : ℕ → ℝ} (hr : ∀ i < 21, |u i| ≤ 11) (hs : ∀ i < 20, |u i - u (i + 1)| ≤ 1)
    (hc : |u 0 + u 20| ≤ 1) : Adm ((List.range 21).map fun i => cellN (u i)) := by
  have hc' : ∀ i < 21, (cellN (u i) : ℤ) = cellOf (u i) + 11 := fun i hi => cellN_cast (hr i hi)
  have hR : ∀ i < 21, cellN (u i) ≤ 21 := fun i hi => by
    have h1 := hc' i hi
    have h2 := cellOf_range (hr i hi)
    omega
  have hN : ∀ i < 20, Near (cellN (u i)) (cellN (u (i + 1))) := fun i hi => by
    have h1 := hc' i (by omega)
    have h2 := hc' (i + 1) (by omega)
    obtain ⟨h3, h4⟩ := abs_le.1 (hs i hi)
    have h5 := cellOf_le_add_one h4
    have h6 := cellOf_le_add_one (x := u (i + 1)) (y := u i) (by linarith)
    unfold Near
    omega
  have hC : Near (cellN (u 20)) (21 - cellN (u 0)) := by
    have h1 := hc' 0 (by norm_num)
    have h2 := hc' 20 (by norm_num)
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
      hN 8 (by norm_num), hN 9 (by norm_num), hN 10 (by norm_num), hN 11 (by norm_num),
      hN 12 (by norm_num), hN 13 (by norm_num), hN 14 (by norm_num), hN 15 (by norm_num),
      hN 16 (by norm_num), hN 17 (by norm_num), hN 18 (by norm_num), hN 19 (by norm_num),
      hC⟩

/-! ### Derivatives of the unit ramps -/

/-- The twenty-two ramps add up to `x + 11` on `[-11, 11]`. -/
theorem sum_clampc {x : ℝ} (h : |x| ≤ 11) :
    ∑ a ∈ range 22, clampc ((a : ℤ) - 11) x = x + 11 := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  have key : ∀ n : ℕ, ∑ a ∈ range n, clampc ((a : ℤ) - 11) x = max 0 (min (n : ℝ) (x + 11)) := by
    intro n
    induction n with
    | zero => simp [min_eq_left (by linarith : (0 : ℝ) ≤ x + 11)]
    | succ n ih =>
      rw [sum_range_succ, ih]
      unfold clampc
      push_cast
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      rcases le_total (x + 11) n with h3 | h3
      · rw [min_eq_right h3, min_eq_right (by linarith : x + 11 ≤ (n : ℝ) + 1),
          min_eq_right (by linarith : x - ((n : ℝ) - 11) ≤ 1),
          max_eq_left (by linarith : x - ((n : ℝ) - 11) ≤ 0), add_zero]
      · rw [min_eq_left h3, max_eq_right hn]
        rcases le_total (x + 11) (n + 1) with h4 | h4
        · rw [min_eq_right h4, min_eq_right (by linarith : x - ((n : ℝ) - 11) ≤ 1),
            max_eq_right (by linarith : 0 ≤ x - ((n : ℝ) - 11)), max_eq_right (by linarith)]
          ring
        · rw [min_eq_left h4, min_eq_left (by linarith : 1 ≤ x - ((n : ℝ) - 11)),
            max_eq_right zero_le_one, max_eq_right (by linarith)]
  rw [key 22, min_eq_right (by push_cast; linarith), max_eq_right (by linarith)]

section Fderiv

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **The cell rule at every point of differentiability**, integer values included. -/
theorem fderiv_clampc {F : V → ℝ} {x : V} (hF : DifferentiableAt ℝ F x)
    (hr : ∀ y, |F y| ≤ 11)
    (hcl : ∀ a : ℕ, a < 22 → DifferentiableAt ℝ (fun y => clampc ((a : ℤ) - 11) (F y)) x)
    (a : ℕ) :
    fderiv ℝ (fun y => clampc ((a : ℤ) - 11) (F y)) x =
      if a = cellN (F x) then fderiv ℝ F x else 0 := by
  by_cases hint : F x ∈ Set.range (Int.cast : ℤ → ℝ)
  · obtain ⟨m, hm⟩ := hint
    have hz : fderiv ℝ F x = 0 := by
      have h1 : F = fun y => (∑ a ∈ range 22, clampc ((a : ℤ) - 11) (F y)) - 11 := by
        funext y
        rw [sum_clampc (hr y)]
        ring
      rw [h1, fderiv_sub_const, fderiv_fun_sum fun a ha => hcl a (mem_range.1 ha)]
      exact sum_eq_zero fun a _ => fderiv_clampc_int _ m hm.symm
    rw [fderiv_clampc_int _ m hm.symm, hz, ite_self]
  · have h := (clampc_hasDerivAt ((a : ℤ) - 11) hint).comp_hasFDerivAt x hF.hasFDerivAt
    have h' : fderiv ℝ (fun y => clampc ((a : ℤ) - 11) (F y)) x = _ := h.fderiv
    rw [h']
    have hc := cellN_cast (hr x)
    by_cases hac : a = cellN (F x)
    · have : cellOf (F x) = (a : ℤ) - 11 := by omega
      simp [hac, this]
    · have : cellOf (F x) ≠ (a : ℤ) - 11 := by omega
      simp [hac, this]

end Fderiv

/-! ### The calibration form -/

/-- The calibration form of twenty-one functions. -/
noncomputable def calForm (F : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    ℝ :=
  ∑ i ∈ range 21, ∑ j ∈ range 21, if i < j then ∑ a ∈ range 22, ∑ b ∈ range 22,
    (wz (j - i) (mrg a) (mrg b) : ℝ) * det2 (grad (fun y => clampc ((a : ℤ) - 11) (F i y)) x)
      (grad (fun y => clampc ((b : ℤ) - 11) (F j y)) x) else 0

/-- Only the active cells contribute to the calibration form. -/
theorem calForm_eq {F : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hr : ∀ i < 21, ∀ y, |F i y| ≤ 11) (hF : ∀ i < 21, DifferentiableAt ℝ (F i) x)
    (hcl : ∀ i < 21, ∀ a : ℕ, a < 22 →
      DifferentiableAt ℝ (fun y => clampc ((a : ℤ) - 11) (F i y)) x) :
    calForm F x = boxForm (fun i => cellN (F i x)) (fun i => grad (F i) x) := by
  have hg : ∀ i < 21, ∀ a : ℕ, grad (fun y => clampc ((a : ℤ) - 11) (F i y)) x =
      if a = cellN (F i x) then grad (F i) x else 0 := by
    intro i hi a
    unfold grad
    rw [fderiv_clampc (hF i hi) (hr i hi) (hcl i hi) a]
    split_ifs <;> rfl
  have hcell : ∀ i < 21, cellN (F i x) ∈ range 22 := fun i hi => by
    have h1 := cellN_cast (hr i hi x)
    have h2 := cellOf_range (hr i hi x)
    rw [mem_range]
    omega
  refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
  rw [mem_range] at hi hj
  split_ifs with hij
  · rw [sum_eq_single_of_mem _ (hcell i hi), sum_eq_single_of_mem _ (hcell j hj)]
    · rw [hg i hi, hg j hj]
      simp only [↓reduceIte, W]
    · intro b _ hbj
      rw [hg j hj b]
      simp only [hbj, ↓reduceIte, det2, Prod.fst_zero, Prod.snd_zero, mul_zero, sub_zero]
    · intro a _ hai
      refine sum_eq_zero fun b _ => ?_
      rw [hg i hi a]
      simp only [hai, ↓reduceIte, det2, Prod.fst_zero, Prod.snd_zero, zero_mul, sub_zero,
        mul_zero]
  · rfl

end Petrie21Form
