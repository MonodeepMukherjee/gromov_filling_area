/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.UrysohnStar
public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# The `N`-pod as a star target

`Pod N ⊆ ℝ^N` is the set of nonnegative vectors with at most one nonzero coordinate: `N`
half-open segments `[0, ∞) eᵢ` glued at `0`. This is (homeomorphic to) the geometric star tree
with `N` edges. It satisfies the star hypotheses of `UrysohnStar`: centre `0`, radius
`r v = Σ vᵢ`, and leg `v ↦ i` for the nonzero coordinate.

## Results

* `two_pi_div_three_le_fibreWidth_pod`: every continuous map from an isometric filling to the
  `N`-pod has a fibre of diameter `≥ 2π/3`.
* `two_pi_div_three_le_widthInto_pod`: `2π/3 ≤ widthInto M (Pod N)` for every `N`.

For `N = 3` the hemisphere tripod map has width `2π/3` (numerics), so the bound is sharp.
-/

open Set Metric UrysohnWidth UrysohnStar
open scoped ENNReal

@[expose] public section

noncomputable section

namespace UrysohnStarPod

/-- The `N`-pod: nonnegative vectors in `ℝ^N` with at most one nonzero coordinate. -/
def Pod (N : ℕ) : Set (Fin N → ℝ) :=
  {v | (∀ i, 0 ≤ v i) ∧ ∀ i j, v i ≠ 0 → v j ≠ 0 → i = j}

variable {N : ℕ}

/-- The centre of the pod. -/
def centre (N : ℕ) : Pod N := ⟨0, fun _ => le_rfl, fun _ _ h => absurd rfl h⟩

/-- The radius `Σ vᵢ`. -/
def rad (v : Pod N) : ℝ := ∑ i, v.1 i

/-- The leg of `v`: the index of its nonzero coordinate (`0` at the centre). -/
def leg (v : Pod N) : ℕ := if h : ∃ i, v.1 i ≠ 0 then (h.choose : ℕ) else 0

theorem exists_ne_zero_of_ne_centre {v : Pod N} (hv : v ≠ centre N) : ∃ i, v.1 i ≠ 0 := by
  by_contra h
  push Not at h
  exact hv (Subtype.ext (funext h))

theorem leg_eq {v : Pod N} {i : Fin N} (hi : v.1 i ≠ 0) : leg v = i := by
  have h : ∃ i, v.1 i ≠ 0 := ⟨i, hi⟩
  unfold leg
  rw [dite_eq_left_of_eq_true (eq_true h)]
  exact congrArg _ (v.2.2 _ _ h.choose_spec hi)

theorem coord_eq_zero {v : Pod N} {i j : Fin N} (hi : v.1 i ≠ 0) (hj : j ≠ i) : v.1 j = 0 := by
  by_contra h
  exact hj (v.2.2 _ _ h hi)

theorem rad_eq {v : Pod N} {i : Fin N} (hi : v.1 i ≠ 0) : rad v = v.1 i := by
  rw [rad, Finset.sum_eq_single i (fun j _ hj => coord_eq_zero hi hj) (by simp)]

theorem continuous_rad : Continuous (rad : Pod N → ℝ) :=
  continuous_finsetSum _ fun i _ => (continuous_apply i).comp continuous_subtype_val

theorem rad_eq_zero_iff (v : Pod N) : rad v = 0 ↔ v = centre N := by
  constructor
  · intro h
    by_contra hv
    obtain ⟨i, hi⟩ := exists_ne_zero_of_ne_centre hv
    rw [rad_eq hi] at h
    exact hi h
  · rintro rfl
    simp [rad, centre]

theorem continuousOn_leg : ContinuousOn (leg : Pod N → ℕ) {centre N}ᶜ := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine continuous_discrete_rng.2 fun n => ?_
  by_cases hn : n < N
  · have : ({centre N}ᶜ : Set (Pod N)).domRestrict leg ⁻¹' {n} =
        {w | (w.1.1 ⟨n, hn⟩ : ℝ) ≠ 0} := by
      ext w
      simp only [mem_preimage, domRestrict_apply, mem_singleton_iff, mem_ofPred_eq]
      obtain ⟨i, hi⟩ := exists_ne_zero_of_ne_centre w.2
      rw [leg_eq hi]
      constructor
      · rintro rfl; exact hi
      · intro h
        have := w.1.2.2 _ _ hi h
        rw [this]
    rw [this]
    exact isOpen_ne_fun ((continuous_apply _).comp (continuous_subtype_val.comp
      continuous_subtype_val)) continuous_const
  · have : ({centre N}ᶜ : Set (Pod N)).domRestrict leg ⁻¹' {n} = ∅ := by
      ext w
      simp only [mem_preimage, domRestrict_apply, mem_singleton_iff, mem_empty_iff_false,
        iff_false]
      obtain ⟨i, hi⟩ := exists_ne_zero_of_ne_centre w.2
      rw [leg_eq hi]
      intro h
      exact hn (h ▸ i.2)
    rw [this]
    exact isOpen_empty

theorem pod_inj (v v' : Pod N) (hv : v ≠ centre N) (hv' : v' ≠ centre N) (hl : leg v = leg v')
    (hr : rad v = rad v') : v = v' := by
  obtain ⟨i, hi⟩ := exists_ne_zero_of_ne_centre hv
  obtain ⟨i', hi'⟩ := exists_ne_zero_of_ne_centre hv'
  have hii : i = i' := Fin.ext (by rw [← leg_eq hi, ← leg_eq hi', hl])
  subst hii
  refine Subtype.ext (funext fun j => ?_)
  by_cases hj : j = i
  · subst hj
    rw [← rad_eq hi, ← rad_eq hi', hr]
  · rw [coord_eq_zero hi hj, coord_eq_zero hi' hj]

variable {M : Type*} [MetricSpace M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]

/-- **`N`-pod width of a filling.** -/
theorem two_pi_div_three_le_fibreWidth_pod (F : IsometricFilling M) {f : M → Pod N}
    (hf : Continuous f) : ENNReal.ofReal (2 * Real.pi / 3) ≤ fibreWidth f :=
  two_pi_div_three_le_fibreWidth_star F continuous_rad rad_eq_zero_iff continuousOn_leg
    pod_inj hf

theorem two_pi_div_three_le_widthInto_pod (F : IsometricFilling M) (N : ℕ) :
    ENNReal.ofReal (2 * Real.pi / 3) ≤ widthInto M (Pod N) :=
  two_pi_div_three_le_widthInto_star F continuous_rad rad_eq_zero_iff continuousOn_leg pod_inj

end UrysohnStarPod

end

end
