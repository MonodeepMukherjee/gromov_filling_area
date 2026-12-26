/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.MobiusBandArea
public import GromovFillingArea.RiemannAreaIntegral

/-!
# The area density of the flat Möbius band

The Gram matrix of the flat metric is the identity in every preferred chart (`gram_eq`), so the
area density `√(det Gram)` is `1` (`areaDens_eq_one`). By the general area formula, the density
integrals over any countable measurable partition into chart pieces add up to `π²`
(`tsum_lintegral_areaDens`).
-/

@[expose] public section

namespace MobiusBand

open Set MeasureTheory Manifold RiemannArea RiemannChart RiemannSharp Bundle
open scoped ENNReal

/-- The Gram matrix of the flat metric is the identity. -/
theorem gram_eq (y₀ : Band) {y : Band} (hy : y ∈ (chartAt (EuclideanHalfSpace 2) y₀).source) :
    gram y₀ y = one2 := by
  obtain ⟨k, hk⟩ := exists_coordChange y₀ y hy
  have hf : ∀ i, frame y₀ i y = lin k (EuclideanSpace.single i 1) := fun i => by
    rw [frame, TangentBundle.symmL_trivializationAt_eq_core hy, hk]
    rfl
  funext i j
  have h : gram y₀ y i j = inner ℝ (lin k (EuclideanSpace.single i 1))
      (lin k (EuclideanSpace.single j 1)) := by
    rw [gram, hf, hf]
    rfl
  rw [h, inner_lin]
  fin_cases i <;> fin_cases j <;>
    simp [one2, PiLp.inner_apply]

/-- **The area density of the flat Möbius band is `1`** in every preferred chart. -/
theorem areaDens_eq_one (y₀ : Band) {y : Band}
    (hy : y ∈ (chartAt (EuclideanHalfSpace 2) y₀).source) : areaDens y₀ y = 1 := by
  rw [areaDens, gram_eq y₀ hy]
  simp [one2]

/-- **The integral of the area density over the Möbius band is `π²`,** for every countable
measurable partition of the band into pieces of charts. -/
theorem tsum_lintegral_areaDens {κ : Type*} [Countable κ] (z : κ → Band) {A : κ → Set Band}
    (hA : ∀ k, MeasurableSet (A k)) (hAz : ∀ k, A k ⊆ (extChartAt (𝓡∂ 2) (z k)).source)
    (hd : Pairwise (Function.onFun Disjoint A)) (hU : ⋃ k, A k = univ) :
    ∑' k, ∫⁻ x in RiemannAreaIntegral.reading (z k) (A k),
        ENNReal.ofReal (areaDens (z k) ((extChartAt (𝓡∂ 2) (z k)).symm x)) =
      ENNReal.ofReal (Real.pi ^ 2) :=
  (RiemannAreaIntegral.tsum_lintegral_areaDens z hA hAz hd hU).trans area_eq

end MobiusBand

end
