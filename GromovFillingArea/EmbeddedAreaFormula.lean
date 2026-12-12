/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.GramLimit
public import GromovFillingArea.HausdorffNormalization
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Area formula for embedded parametrizations, step 1: projected pieces

Goal (assumed in `GramLimit.embedded_hausdorff_bound`): for `f = emb ∘ param`,
`(4/π) ∫_dom √det(DfᵀDf) ≤ μH[2](M)`. The classical proof splits `dom` into pieces on which
`Df` is nearly constant and projects each piece orthogonally onto the tangent plane. This
module proves the projection step:

* `hausdorffMeasure_two_E2`: `μH[2] s = (4/π) · λ(s)` on `E2` (transport of
  `HausdorffNormalization.hausdorffMeasure_two_apply` along `ℂ ≃ₗᵢ E2`);
* `four_div_pi_lintegral_le_hausdorff_image`: for a 1-Lipschitz `P : F → E2` such that `P ∘ f`
  is injective and differentiable on a measurable `s`,
  `(4/π) ∫⁻_s |det D(P ∘ f)| ≤ μH[2](f '' s)`;
* `hausdorff_image_embParam_le`: `μH[2]((emb ∘ param) '' s) ≤ μH[2](M)`.

Next steps: (2) pointwise, for `P` the orthogonal projection onto `range Df(x₀)`,
`|det(P ∘ Df(x))| ≥ √det G(x) - η` near `x₀`; (3) a countable partition of `dom` into such pieces
with images disjoint (injectivity of `param`), summed with `measure_biUnion`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology MeasureTheory

namespace FourierJordan

/-- The isometry `ℂ ≃ E2`. -/
abbrev cE2 : ℂ ≃ₗᵢ[ℝ] E2 := Complex.orthonormalBasisOneI.repr

/-- **Normalization on `E2`**: `μH[2] s = (4/π) · λ(s)`. -/
theorem hausdorffMeasure_two_E2 (s : Set E2) :
    μH[2] s = ENNReal.ofReal (4 / Real.pi) * volume s := by
  have himg : cE2 '' (cE2 ⁻¹' s) = s := cE2.surjective.image_preimage s
  have h1 : μH[2] s = μH[2] (cE2 ⁻¹' s) := by
    conv_lhs => rw [← himg]
    exact cE2.isometry.hausdorffMeasure_image (Or.inl (by norm_num)) _
  have hmp : MeasurePreserving (cE2.toHomeomorph.toMeasurableEquiv) volume volume :=
    Complex.orthonormalBasisOneI.measurePreserving_repr
  have h2 : volume (cE2 ⁻¹' s) = volume s := hmp.measure_preimage_equiv s
  rw [h1, HausdorffNormalization.hausdorffMeasure_two_apply, h2]

/-- **Projected area formula.** A 1-Lipschitz projection of an injective differentiable piece
bounds the Hausdorff area of the image from below. -/
theorem four_div_pi_lintegral_le_hausdorff_image {F : Type*} [MetricSpace F]
    [MeasurableSpace F] [BorelSpace F]
    {f : E2 → F} {P : F → E2} (hP : LipschitzWith 1 P) {s : Set E2} (hs : MeasurableSet s)
    {g' : E2 → E2 →L[ℝ] E2} (hg : ∀ x ∈ s, HasFDerivWithinAt (P ∘ f) (g' x) s x)
    (hinj : InjOn (P ∘ f) s) :
    ENNReal.ofReal (4 / Real.pi) * ∫⁻ x in s, ENNReal.ofReal |(g' x).det| ≤ μH[2] (f '' s) := by
  rw [lintegral_abs_det_fderiv_eq_addHaar_image volume hs hg hinj, ← hausdorffMeasure_two_E2,
    image_comp]
  calc μH[2] (P '' (f '' s)) ≤ (1 : ENNReal) ^ (2 : ℝ) * μH[2] (f '' s) := by
        simpa using hP.hausdorffMeasure_image_le (d := 2) (by norm_num) (f '' s)
    _ = μH[2] (f '' s) := by simp

/-- The embedded image has no more area than `M`. -/
theorem hausdorff_image_embParam_le {M : Type*} [MetricSpace M] [MeasurableSpace M]
    [BorelSpace M] {N : ℕ} {emb : M → EuclideanSpace ℝ (Fin N)} (he : LipschitzWith 1 emb)
    (param : E2 → M) (s : Set E2) :
    μH[2] ((emb ∘ param) '' s) ≤ μH[2] (univ : Set M) := by
  rw [image_comp]
  calc μH[2] (emb '' (param '' s)) ≤ (1 : ENNReal) ^ (2 : ℝ) * μH[2] (param '' s) := by
        simpa using he.hausdorffMeasure_image_le (d := 2) (by norm_num) (param '' s)
    _ ≤ μH[2] (univ : Set M) := by
        rw [ENNReal.one_rpow, one_mul]
        exact measure_mono (subset_univ _)

/-- Combined: a projected piece of the embedded parametrization bounds `μH[2](M)`. -/
theorem four_div_pi_lintegral_le_hausdorff_univ {M : Type*} [MetricSpace M]
    [MeasurableSpace M] [BorelSpace M] {N : ℕ} {emb : M → EuclideanSpace ℝ (Fin N)}
    (he : LipschitzWith 1 emb) {param : E2 → M} {P : EuclideanSpace ℝ (Fin N) → E2}
    (hP : LipschitzWith 1 P) {s : Set E2} (hs : MeasurableSet s) {g' : E2 → E2 →L[ℝ] E2}
    (hg : ∀ x ∈ s, HasFDerivWithinAt (P ∘ (emb ∘ param)) (g' x) s x)
    (hinj : InjOn (P ∘ (emb ∘ param)) s) :
    ENNReal.ofReal (4 / Real.pi) * ∫⁻ x in s, ENNReal.ofReal |(g' x).det| ≤
      μH[2] (univ : Set M) :=
  (four_div_pi_lintegral_le_hausdorff_image hP hs hg hinj).trans
    (hausdorff_image_embParam_le he param s)

end FourierJordan
