/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.MengerEdgeDisjoint
public import Mathlib.Data.Int.Interval
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic

/-!
# A discrete coarea formula

The continuous coarea (Eilenberg) inequality `∫ length(f⁻¹ t) dt ≲ area` is not in Mathlib and
enters `SliceCoareaBound` as a hypothesis. This file proves its finite, integer-level analogue.

* `sum_mul_osc_eq_sum_levels` (**layer cake**): cells `c` with masses `w c` and integer
  ranges `[lo c, hi c)` inside `[A, B)` satisfy
  `Σ_c w c · (hi c - lo c) = Σ_{t ∈ [A, B)} fibreMass t`, where `fibreMass t` is the mass of the
  cells whose range contains `t` (the discrete fibre over the level `t + ½`).
* `sum_fibreMass_le`: if each cell spans at most `K` levels, `Σ_t fibreMass t ≤ K · Σ_c w c`
  (**discrete Eilenberg inequality**: area `≥ (1/K) ∫ fibre length`).
* `sum_pos_part_eq_sum_outCut` (**coarea on a graph**): for an integer potential `φ` on the
  vertices of a directed multigraph,
  `Σ_e (φ (tgt e) - φ (src e))⁺ = Σ_{t ∈ [A, B)} outCut {v | φ v ≤ t}`, linking level sets to
  `MengerEdgeDisjoint.outCut`.
* `mul_le_sum_pos_part_of_cuts`: if every cut separating `A` from `B` has at least `k` edges and
  `φ ≤ a` on `A`, `b ≤ φ` on `B`, then `k (b - a) ≤ Σ_e (Δφ)⁺`. Each level set between `a` and
  `b` is a fibre separating the two arcs.
-/

open Finset

@[expose] public section

noncomputable section

namespace DiscreteCoarea

variable {C : Type*} [Fintype C]

/-- Mass of the cells whose integer range `[lo c, hi c)` contains the level `t`. -/
def fibreMass (w : C → ℝ) (lo hi : C → ℤ) (t : ℤ) : ℝ :=
  ∑ c ∈ univ.filter (fun c => lo c ≤ t ∧ t < hi c), w c

/-- Inside `[A, B)`, the levels in `[lo, hi)` are exactly `Ico lo hi`. -/
theorem filter_Ico_eq {A B lo hi : ℤ} (hA : A ≤ lo) (hB : hi ≤ B) :
    (Ico A B).filter (fun t => lo ≤ t ∧ t < hi) = Ico lo hi := by
  ext t
  simp only [mem_filter, mem_Ico]
  omega

/-- **Layer cake / discrete coarea.** -/
theorem sum_mul_osc_eq_sum_levels (w : C → ℝ) (lo hi : C → ℤ) {A B : ℤ}
    (hlo : ∀ c, A ≤ lo c) (hhi : ∀ c, hi c ≤ B) (hle : ∀ c, lo c ≤ hi c) :
    ∑ c, w c * ((hi c - lo c : ℤ) : ℝ) = ∑ t ∈ Ico A B, fibreMass w lo hi t := by
  simp only [fibreMass, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun c _ => ?_
  rw [← sum_filter, sum_const, filter_Ico_eq (hlo c) (hhi c), Int.card_Ico, nsmul_eq_mul,
    mul_comm]
  congr 1
  exact_mod_cast (Int.toNat_of_nonneg (sub_nonneg.2 (hle c))).symm

/-- **Discrete Eilenberg inequality.** If every cell spans at most `K` levels and has
nonnegative mass, the total fibre mass is at most `K` times the total mass. -/
theorem sum_fibreMass_le (w : C → ℝ) (lo hi : C → ℤ) {A B : ℤ} {K : ℝ}
    (hw : ∀ c, 0 ≤ w c) (hlo : ∀ c, A ≤ lo c) (hhi : ∀ c, hi c ≤ B)
    (hle : ∀ c, lo c ≤ hi c) (hK : ∀ c, ((hi c - lo c : ℤ) : ℝ) ≤ K) :
    ∑ t ∈ Ico A B, fibreMass w lo hi t ≤ K * ∑ c, w c := by
  rw [← sum_mul_osc_eq_sum_levels w lo hi hlo hhi hle, mul_sum]
  exact sum_le_sum fun c _ => by rw [mul_comm K]; exact mul_le_mul_of_nonneg_left (hK c) (hw c)

/-- Area from fibre lower bounds: if `ℓ t ≤ fibreMass t` on `[A, B)`, then
`Σ ℓ ≤ K · area`. -/
theorem sum_le_mul_area (w : C → ℝ) (lo hi : C → ℤ) {A B : ℤ} {K : ℝ} (ℓ : ℤ → ℝ)
    (hw : ∀ c, 0 ≤ w c) (hlo : ∀ c, A ≤ lo c) (hhi : ∀ c, hi c ≤ B)
    (hle : ∀ c, lo c ≤ hi c) (hK : ∀ c, ((hi c - lo c : ℤ) : ℝ) ≤ K)
    (hℓ : ∀ t ∈ Ico A B, ℓ t ≤ fibreMass w lo hi t) :
    ∑ t ∈ Ico A B, ℓ t ≤ K * ∑ c, w c :=
  (sum_le_sum hℓ).trans (sum_fibreMass_le w lo hi hw hlo hhi hle hK)

/-! ### Coarea on a directed multigraph -/

section Graph

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] (src tgt : E → V)

/-- The sublevel set `{v | φ v ≤ t}`. -/
def sublevel (φ : V → ℤ) (t : ℤ) : Finset V := univ.filter (fun v => φ v ≤ t)

omit [DecidableEq V] [Fintype E] in
/-- A dart crosses level `t` upwards iff it leaves the sublevel set `{φ ≤ t}`. -/
theorem crosses_iff (φ : V → ℤ) (t : ℤ) (e : E) :
    (φ (src e) ≤ t ∧ t < max (φ (src e)) (φ (tgt e))) ↔
      (src e ∈ sublevel φ t ∧ tgt e ∉ sublevel φ t) := by
  simp only [sublevel, mem_filter, mem_univ, true_and, not_le]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, by rcases max_cases (φ (src e)) (φ (tgt e)) with ⟨h, -⟩ | ⟨h, -⟩ <;> omega⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, lt_max_of_lt_right h2⟩

/-- `outCut` of a sublevel set is the fibre mass of the darts with unit weights. -/
theorem outCut_sublevel_eq (φ : V → ℤ) (t : ℤ) :
    (MengerEdgeDisjoint.outCut src tgt (sublevel φ t) : ℝ) =
      fibreMass (fun _ => (1 : ℝ)) (fun e => φ (src e))
        (fun e => max (φ (src e)) (φ (tgt e))) t := by
  simp only [MengerEdgeDisjoint.outCut, fibreMass, sum_const, nsmul_eq_mul, mul_one]
  congr 2
  ext e
  simp only [mem_filter, mem_univ, true_and]
  exact (crosses_iff src tgt φ t e).symm

/-- **Coarea on a graph.** The total upward variation of `φ` over all darts equals the sum
over levels of the number of darts leaving the sublevel set. -/
theorem sum_pos_part_eq_sum_outCut (φ : V → ℤ) {A B : ℤ} (hA : ∀ v, A ≤ φ v)
    (hB : ∀ v, φ v ≤ B) :
    ∑ e, ((max (φ (src e)) (φ (tgt e)) - φ (src e) : ℤ) : ℝ) =
      ∑ t ∈ Ico A B, (MengerEdgeDisjoint.outCut src tgt (sublevel φ t) : ℝ) := by
  have h := sum_mul_osc_eq_sum_levels (fun _ : E => (1 : ℝ)) (fun e => φ (src e))
    (fun e => max (φ (src e)) (φ (tgt e))) (fun e => hA _)
    (fun e => max_le (hB _) (hB _)) (fun e => le_max_left _ _)
  simp only [one_mul] at h
  rw [h]
  exact sum_congr rfl fun t _ => (outCut_sublevel_eq src tgt φ t).symm

omit [Fintype V] in
/-- **Cuts × levels ≤ variation.** If every cut separating `S` from `T` has at least `k`
darts, `φ ≤ a` on `S` and `b ≤ φ` on `T`, then `k (b - a) ≤ Σ_e (Δφ)⁺`. -/
theorem mul_le_sum_pos_part_of_cuts [Finite V] (φ : V → ℤ) {S T : Finset V} {a b : ℤ} (hab : a ≤ b)
    {k : ℕ}
    (hcut : ∀ X : Finset V, S ⊆ X → Disjoint X T → k ≤ MengerEdgeDisjoint.outCut src tgt X)
    (hS : ∀ v ∈ S, φ v ≤ a) (hT : ∀ v ∈ T, b ≤ φ v) :
    (k : ℝ) * ((b - a : ℤ) : ℝ) ≤ ∑ e, ((max (φ (src e)) (φ (tgt e)) - φ (src e) : ℤ) : ℝ) := by
  have := Fintype.ofFinite V
  -- clamp `φ` to `[a, b]`; clamping does not increase any dart's upward variation
  set ψ : V → ℤ := fun v => max a (min b (φ v)) with hψ
  have hψA : ∀ v, a ≤ ψ v := fun v => le_max_left _ _
  have hψB : ∀ v, ψ v ≤ b := fun v => max_le hab (min_le_left _ _)
  have hmono : ∑ e, ((max (ψ (src e)) (ψ (tgt e)) - ψ (src e) : ℤ) : ℝ) ≤
      ∑ e, ((max (φ (src e)) (φ (tgt e)) - φ (src e) : ℤ) : ℝ) := by
    refine sum_le_sum fun e _ => ?_
    have : max (ψ (src e)) (ψ (tgt e)) - ψ (src e) ≤
        max (φ (src e)) (φ (tgt e)) - φ (src e) := by simp only [hψ]; omega
    exact_mod_cast this
  refine le_trans ?_ hmono
  rw [sum_pos_part_eq_sum_outCut src tgt ψ hψA hψB]
  have hcard : ((Ico a b).card : ℝ) = ((b - a : ℤ) : ℝ) := by
    rw [Int.card_Ico]
    exact_mod_cast Int.toNat_of_nonneg (sub_nonneg.2 hab)
  rw [← hcard, mul_comm, ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun t ht => ?_
  rw [mem_Ico] at ht
  have hX : k ≤ MengerEdgeDisjoint.outCut src tgt (sublevel ψ t) := by
    refine hcut _ (fun v hv => ?_) (disjoint_left.2 fun v hv hvT => ?_)
    · simp only [sublevel, mem_filter, mem_univ, true_and, hψ]
      have := hS v hv
      omega
    · simp only [sublevel, mem_filter, mem_univ, true_and, hψ] at hv
      have := hT v hvT
      omega
  exact_mod_cast hX

end Graph

end DiscreteCoarea

end

end
