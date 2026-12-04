/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.NearlyLinearPieceBound
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.MeasureTheory.Measure.Hausdorff

/-!
# Nearly linear pieces of a Lipschitz map `ℝ² → ℓ^∞_3`

This is step (c) of `plans/sixteen_pi_sq_27.md`. It does not build a decomposition by hand.
Instead it feeds Mathlib's `exists_partition_approximatesLinearOn_of_hasFDerivWithinAt` (the
partition behind the change-of-variables formula) a scale function `r(A)` that is good in the
sense of `NearlyLinear.GoodScale`, and handles the non-differentiability set with Rademacher's
theorem.

* `exists_goodScale`: every `A` has a good scale `δ > 0`. Area expansion comes from
  `addHaar_image_le_mul_of_det_lt`; the lower bound `δ ‖u‖ ≤ η ‖A u‖` comes from
  anti-Lipschitz continuity of an injective `A`, and a nonzero minor forces injectivity.
* `exists_pieces`: a Lipschitz `g` and a compact `K` give disjoint measurable pieces
  `P n ⊆ K`, each with a linear map `A n` and a good scale `δ n` such that
  `ApproximatesLinearOn g (A n) (P n) (δ n)`. The pieces cover `K` up to a null set.
* `volume_image_eq_zero`: Lipschitz maps `ℝ² → ℝ²` send null sets to null sets.
-/

open MeasureTheory Set Filter LinearImageProjection
open scoped NNReal Matrix Topology

@[expose] public section

noncomputable section

namespace NearlyLinear

/-- A nonzero `2 × 2` minor makes the matrix injective. -/
theorem eq_zero_of_minor_ne_zero {M : Matrix (Fin 3) (Fin 2) ℝ} {i j : Fin 3}
    (hm : minor M i j ≠ 0) {u : Fin 2 → ℝ} (hu : M *ᵥ u = 0) : u = 0 := by
  have hi : M i 0 * u 0 + M i 1 * u 1 = 0 := by
    have := congrFun hu i
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using this
  have hj : M j 0 * u 0 + M j 1 * u 1 = 0 := by
    have := congrFun hu j
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using this
  rw [minor_eq] at hm
  have h0 : u 0 = 0 := by
    have : (M i 0 * M j 1 - M i 1 * M j 0) * u 0 = 0 := by
      linear_combination M j 1 * hi - M i 1 * hj
    exact (mul_eq_zero.1 this).resolve_left hm
  have h1 : u 1 = 0 := by
    have : (M i 0 * M j 1 - M i 1 * M j 0) * u 1 = 0 := by
      linear_combination M i 0 * hj - M j 0 * hi
    exact (mul_eq_zero.1 this).resolve_left hm
  funext l
  fin_cases l
  · exact h0
  · exact h1

theorem exists_minor_ne_zero {A : (Fin 2 → ℝ) →L[ℝ] (Fin 3 → ℝ)} {η : ℝ} (hη : 0 ≤ η)
    (hS : η < minorSum A) : ∃ k : Fin 3, minor (mat A) (k + 1) (k + 2) ≠ 0 := by
  by_contra! h
  have : minorSum A = 0 := by simp [minorSum, h]
  linarith

/-- An `A` with `S(A) > η ≥ 0` is bounded below: `c ‖u‖ ≤ ‖A u‖` for some `c > 0`. -/
theorem exists_conorm {A : (Fin 2 → ℝ) →L[ℝ] (Fin 3 → ℝ)} {η : ℝ} (hη : 0 ≤ η)
    (hS : η < minorSum A) : ∃ c : ℝ, 0 < c ∧ ∀ u, c * ‖u‖ ≤ ‖A u‖ := by
  obtain ⟨k, hk⟩ := exists_minor_ne_zero hη hS
  have hker : LinearMap.ker (A : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) = ⊥ := by
    refine LinearMap.ker_eq_bot'.2 fun u hu => eq_zero_of_minor_ne_zero hk ?_
    rw [mat_mulVec]
    exact hu
  obtain ⟨K, hK0, hK⟩ := LinearMap.exists_antilipschitzWith _ hker
  refine ⟨(K : ℝ)⁻¹, inv_pos.2 hK0, fun u => ?_⟩
  have h := ContinuousLinearMap.bound_of_antilipschitz A hK u
  have hK0' : (0 : ℝ) < K := hK0
  rw [inv_mul_le_iff₀ hK0']
  exact h

theorem eventually_expands (A : (Fin 2 → ℝ) →L[ℝ] (Fin 3 → ℝ)) {η : ℝ} (hη : 0 < η)
    (k : Fin 3) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ≥0), Expands ((pairCLM (k + 1) (k + 2)).comp A)
      (|minor (mat A) (k + 1) (k + 2)| + slack η A) δ := by
  have hs := slack_pos hη A
  have hm : ENNReal.ofReal |((pairCLM (k + 1) (k + 2)).comp A).det| <
      ((|minor (mat A) (k + 1) (k + 2)| + slack η A).toNNReal : ENNReal) := by
    change ENNReal.ofReal _ < ENNReal.ofReal _
    rw [ENNReal.ofReal_lt_ofReal_iff (by positivity), det_pairCLM_comp]
    linarith
  filter_upwards [addHaar_image_le_mul_of_det_lt volume _ hm] with δ hδ s f hf
  exact hδ s f hf

theorem eventually_conorm (A : (Fin 2 → ℝ) →L[ℝ] (Fin 3 → ℝ)) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ δ : ℝ≥0 in 𝓝[>] 0, η < minorSum A → ∀ u, (δ : ℝ) * ‖u‖ ≤ η * ‖A u‖ := by
  by_cases hS : η < minorSum A
  · obtain ⟨c, hc, hcA⟩ := exists_conorm hη.le hS
    have hpos : (0 : ℝ≥0) < (η * c).toNNReal := Real.toNNReal_pos.2 (by positivity)
    have hev : ∀ᶠ δ : ℝ≥0 in 𝓝[>] 0, δ < (η * c).toNNReal :=
      nhdsWithin_le_nhds (Iio_mem_nhds hpos)
    filter_upwards [hev] with δ hδ _ u
    have hδ' : (δ : ℝ) < η * c := Real.lt_toNNReal_iff_coe_lt.1 hδ
    calc (δ : ℝ) * ‖u‖ ≤ η * c * ‖u‖ := by gcongr
      _ = η * (c * ‖u‖) := by ring
      _ ≤ η * ‖A u‖ := by gcongr; exact hcA u
  · exact Eventually.of_forall fun _ h => absurd h hS

/-- Every linear map has a good scale. -/
theorem exists_goodScale (A : (Fin 2 → ℝ) →L[ℝ] (Fin 3 → ℝ)) {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ≥0, 0 < δ ∧ GoodScale η A δ := by
  have h := ((eventually_all.2 (eventually_expands A hη)).and (eventually_conorm A hη)).and
    (self_mem_nhdsWithin : ∀ᶠ δ in 𝓝[>] (0 : ℝ≥0), δ ∈ Ioi 0)
  obtain ⟨δ, ⟨h1, h2⟩, h3⟩ := h.exists
  exact ⟨δ, h3, h1, h2⟩

/-- The chosen good scale. -/
def goodScale {η : ℝ} (hη : 0 < η) (A : (Fin 2 → ℝ) →L[ℝ] (Fin 3 → ℝ)) : ℝ≥0 :=
  (exists_goodScale A hη).choose

theorem goodScale_pos {η : ℝ} (hη : 0 < η) (A : (Fin 2 → ℝ) →L[ℝ] (Fin 3 → ℝ)) :
    0 < goodScale hη A :=
  (exists_goodScale A hη).choose_spec.1

theorem goodScale_spec {η : ℝ} (hη : 0 < η) (A : (Fin 2 → ℝ) →L[ℝ] (Fin 3 → ℝ)) :
    GoodScale η A (goodScale hη A) :=
  (exists_goodScale A hη).choose_spec.2

/-- **Nearly linear pieces.** -/
theorem exists_pieces {g : (Fin 2 → ℝ) → Fin 3 → ℝ} {C : ℝ≥0} (hg : LipschitzWith C g)
    {K : Set (Fin 2 → ℝ)} (hK : IsCompact K) {η : ℝ} (hη : 0 < η) :
    ∃ (P : ℕ → Set (Fin 2 → ℝ)) (A : ℕ → (Fin 2 → ℝ) →L[ℝ] (Fin 3 → ℝ)) (δ : ℕ → ℝ≥0),
      Pairwise (Function.onFun Disjoint P) ∧ (∀ n, MeasurableSet (P n)) ∧ (∀ n, P n ⊆ K) ∧
      volume (K \ ⋃ n, P n) = 0 ∧ (∀ n, 0 < δ n) ∧ (∀ n, GoodScale η (A n) (δ n)) ∧
      ∀ n, ApproximatesLinearOn g (A n) (P n) (δ n) := by
  set s := K ∩ {x | DifferentiableAt ℝ g x} with hs_def
  have hs : MeasurableSet s :=
    hK.isClosed.measurableSet.inter (measurableSet_of_differentiableAt ℝ g)
  have hf' : ∀ x ∈ s, HasFDerivWithinAt g (fderiv ℝ g x) s x :=
    fun x hx => hx.2.hasFDerivAt.hasFDerivWithinAt
  obtain ⟨t, A, ht_disj, ht_meas, hst, happrox, -⟩ :=
    exists_partition_approximatesLinearOn_of_hasFDerivWithinAt g s (fderiv ℝ g) hf'
      (goodScale hη) fun A => (goodScale_pos hη A).ne'
  refine ⟨fun n => s ∩ t n, A, fun n => goodScale hη (A n), ?_, fun n => hs.inter (ht_meas n),
    fun n x hx => hx.1.1, ?_, fun n => goodScale_pos hη _, fun n => goodScale_spec hη _,
    happrox⟩
  · intro m n hmn
    exact (ht_disj hmn).mono inter_subset_right inter_subset_right
  · have hnull : volume {x | ¬DifferentiableAt ℝ g x} = 0 :=
      ae_iff.1 hg.ae_differentiableAt
    refine measure_mono_null (fun x hx => ?_) hnull
    intro hd
    obtain ⟨n, hn⟩ := mem_iUnion.1 (hst ⟨hx.1, hd⟩)
    exact hx.2 (mem_iUnion.2 ⟨n, ⟨hx.1, hd⟩, hn⟩)

/-- `μH[2] = volume` on `ℝ²` with the sup norm. -/
theorem hausdorffMeasure_two_eq_volume :
    (Measure.hausdorffMeasure 2 : Measure (Fin 2 → ℝ)) = volume := by
  have h := hausdorffMeasure_pi_real (ι := Fin 2)
  simpa using h

/-- Lipschitz maps `ℝ² → ℝ²` send null sets to null sets. -/
theorem volume_image_eq_zero {f : (Fin 2 → ℝ) → Fin 2 → ℝ} {C : ℝ≥0} (hf : LipschitzWith C f)
    {N : Set (Fin 2 → ℝ)} (hN : volume N = 0) : volume (f '' N) = 0 := by
  rw [← hausdorffMeasure_two_eq_volume] at hN ⊢
  refine le_antisymm ((hf.hausdorffMeasure_image_le (by norm_num) N).trans ?_) zero_le
  rw [hN, mul_zero]

end NearlyLinear
