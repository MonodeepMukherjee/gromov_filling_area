/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.RiemannianFromEmbedding

/-!
# Gram-matrix frames for `EmbeddedRiemannianData`

For a linear map `A : E2 → F` into an inner product space and `δ > 0`, write `a = A e₀`,
`b = A e₁` and take the regularized Gram matrix `G_δ = [[p, q], [q, r]]` with
`p = ‖a‖² + δ`, `q = ⟪a, b⟫`, `r = ‖b‖² + δ`, `D = p r - q² > 0`. The Gram–Schmidt frame

    S = [[1/√p, -q/(√p √D)], [0, √p/√D]]

is `G_δ`-orthonormal, so `‖A (S v)‖² + δ ‖S v‖² = ‖v‖²` and in particular `‖A (S v)‖ ≤ ‖v‖`.
Its determinant is `1/√D`, so the density `√D` satisfies `√D · |det S| = 1`. The `δ`-shift
avoids the degenerate points of `A` (where no frame with `dens · |det S| ≥ 1` and `dens = 0`
exists); `√D → √det(AᵀA)` as `δ → 0`.

* `gramFrame_spec`: `‖A (gramFrame δ A v)‖ ≤ ‖v‖`;
* `gramDens_mul_frameDet`: `gramDens δ A * |frameDet (gramFrame δ A)| = 1`;
* `EmbeddedRiemannianData.ofGram`: builds the data from the embedding alone, plus the area
  formula for the `δ`-density.
-/

@[expose] public section

noncomputable section

open Set Filter Topology MeasureTheory

namespace FourierJordan

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The basis vectors of `E2`. -/
abbrev e₀ : E2 := EuclideanSpace.single 0 1
/-- The basis vectors of `E2`. -/
abbrev e₁ : E2 := EuclideanSpace.single 1 1

/-- Regularized Gram entries. -/
def gramP (δ : ℝ) (A : E2 →L[ℝ] F) : ℝ := ‖A e₀‖ ^ 2 + δ
/-- Regularized Gram entries. -/
def gramQ (A : E2 →L[ℝ] F) : ℝ := inner ℝ (A e₀) (A e₁)
/-- Regularized Gram entries. -/
def gramR (δ : ℝ) (A : E2 →L[ℝ] F) : ℝ := ‖A e₁‖ ^ 2 + δ
/-- The regularized Gram determinant. -/
def gramD (δ : ℝ) (A : E2 →L[ℝ] F) : ℝ := gramP δ A * gramR δ A - gramQ A ^ 2

theorem gramP_pos {δ : ℝ} (hδ : 0 < δ) (A : E2 →L[ℝ] F) : 0 < gramP δ A := by
  unfold gramP; positivity

theorem gramD_pos {δ : ℝ} (hδ : 0 < δ) (A : E2 →L[ℝ] F) : 0 < gramD δ A := by
  have hcs : gramQ A ^ 2 ≤ ‖A e₀‖ ^ 2 * ‖A e₁‖ ^ 2 := by
    have := abs_real_inner_le_norm (A e₀) (A e₁)
    rw [gramQ, ← sq_abs, ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) this 2
  unfold gramD gramP gramR
  nlinarith [sq_nonneg ‖A e₀‖, sq_nonneg ‖A e₁‖]

/-- The density `√D`. -/
def gramDens (δ : ℝ) (A : E2 →L[ℝ] F) : ℝ := Real.sqrt (gramD δ A)

/-- Frame coefficients. -/
def gramα (δ : ℝ) (A : E2 →L[ℝ] F) : ℝ := 1 / Real.sqrt (gramP δ A)
/-- Frame coefficients. -/
def gramβ (δ : ℝ) (A : E2 →L[ℝ] F) : ℝ :=
  -gramQ A / (Real.sqrt (gramP δ A) * Real.sqrt (gramD δ A))
/-- Frame coefficients. -/
def gramγ (δ : ℝ) (A : E2 →L[ℝ] F) : ℝ := Real.sqrt (gramP δ A) / Real.sqrt (gramD δ A)

/-- The Gram–Schmidt frame `v ↦ (α v₀ + β v₁) e₀ + (γ v₁) e₁`. -/
def gramFrame (δ : ℝ) (A : E2 →L[ℝ] F) : E2 →L[ℝ] E2 :=
  ContinuousLinearMap.smulRight
      (gramα δ A • (EuclideanSpace.proj (0 : Fin 2) : E2 →L[ℝ] ℝ) +
        gramβ δ A • (EuclideanSpace.proj (1 : Fin 2) : E2 →L[ℝ] ℝ)) e₀ +
    ContinuousLinearMap.smulRight
      (gramγ δ A • (EuclideanSpace.proj (1 : Fin 2) : E2 →L[ℝ] ℝ)) e₁

theorem gramFrame_apply_zero (δ : ℝ) (A : E2 →L[ℝ] F) (v : E2) :
    gramFrame δ A v 0 = gramα δ A * v 0 + gramβ δ A * v 1 := by
  simp [gramFrame]

theorem gramFrame_apply_one (δ : ℝ) (A : E2 →L[ℝ] F) (v : E2) :
    gramFrame δ A v 1 = gramγ δ A * v 1 := by
  simp [gramFrame]

theorem eq_coord (w : E2) : w = w 0 • e₀ + w 1 • e₁ := by
  ext i
  fin_cases i <;> simp

theorem norm_sq_E2 (w : E2) : ‖w‖ ^ 2 = w 0 ^ 2 + w 1 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
  simp [sq_abs]

/-- The regularized quadratic form in coordinates. -/
theorem quad_eq (δ : ℝ) (A : E2 →L[ℝ] F) (w : E2) :
    ‖A w‖ ^ 2 + δ * ‖w‖ ^ 2 =
      gramP δ A * w 0 ^ 2 + 2 * gramQ A * (w 0 * w 1) + gramR δ A * w 1 ^ 2 := by
  have hw : A w = w 0 • A e₀ + w 1 • A e₁ := by
    conv_lhs => rw [eq_coord w]
    simp only [map_add, map_smul]
  rw [hw, norm_add_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right,
    norm_sq_E2]
  simp only [Real.norm_eq_abs, mul_pow, sq_abs, gramP, gramQ, gramR, conj_trivial]
  ring

theorem gram_coeffs {δ : ℝ} (hδ : 0 < δ) (A : E2 →L[ℝ] F) :
    gramα δ A ^ 2 * gramP δ A = 1 ∧
    gramα δ A * gramβ δ A * gramP δ A + gramα δ A * gramγ δ A * gramQ A = 0 ∧
    gramβ δ A ^ 2 * gramP δ A + 2 * gramβ δ A * gramγ δ A * gramQ A +
      gramγ δ A ^ 2 * gramR δ A = 1 := by
  have hp := gramP_pos hδ A
  have hD := gramD_pos hδ A
  have sp := Real.sq_sqrt hp.le
  have sD := Real.sq_sqrt hD.le
  have sp0 := (Real.sqrt_pos.2 hp).ne'
  have sD0 := (Real.sqrt_pos.2 hD).ne'
  have hDdef : gramD δ A = gramP δ A * gramR δ A - gramQ A ^ 2 := rfl
  simp only [gramα, gramβ, gramγ]
  refine ⟨?_, ?_, ?_⟩
  · field_simp; rw [sp]
  · field_simp; rw [sp]; ring
  · field_simp
    rw [show √(gramP δ A) ^ 4 = (√(gramP δ A) ^ 2) ^ 2 by ring, sp, sD, hDdef]
    ring

/-- The frame is orthonormal for the regularized Gram form. -/
theorem quad_gramFrame {δ : ℝ} (hδ : 0 < δ) (A : E2 →L[ℝ] F) (v : E2) :
    ‖A (gramFrame δ A v)‖ ^ 2 + δ * ‖gramFrame δ A v‖ ^ 2 = ‖v‖ ^ 2 := by
  rw [quad_eq, gramFrame_apply_zero, gramFrame_apply_one, norm_sq_E2]
  obtain ⟨h1, h2, h3⟩ := gram_coeffs hδ A
  linear_combination v 0 ^ 2 * h1 + 2 * (v 0 * v 1) * h2 + v 1 ^ 2 * h3

/-- **Frame condition.** -/
theorem gramFrame_spec {δ : ℝ} (hδ : 0 < δ) (A : E2 →L[ℝ] F) (v : E2) :
    ‖A (gramFrame δ A v)‖ ≤ ‖v‖ := by
  have h := quad_gramFrame hδ A v
  have : ‖A (gramFrame δ A v)‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    nlinarith [sq_nonneg ‖gramFrame δ A v‖]
  nlinarith [norm_nonneg (A (gramFrame δ A v)), norm_nonneg v]

theorem frameDet_gramFrame {δ : ℝ} (A : E2 →L[ℝ] F) :
    frameDet (gramFrame δ A) = gramα δ A * gramγ δ A := by
  simp [frameDet, gramFrame]

/-- **Density condition** (with equality). -/
theorem gramDens_mul_frameDet {δ : ℝ} (hδ : 0 < δ) (A : E2 →L[ℝ] F) :
    gramDens δ A * |frameDet (gramFrame δ A)| = 1 := by
  rw [frameDet_gramFrame]
  have sp0 := Real.sqrt_pos.2 (gramP_pos hδ A)
  have sD0 := Real.sqrt_pos.2 (gramD_pos hδ A)
  simp only [gramDens, gramα, gramγ]
  rw [abs_of_pos (by positivity)]
  field_simp

theorem gramDens_nonneg (δ : ℝ) (A : E2 →L[ℝ] F) : 0 ≤ gramDens δ A := Real.sqrt_nonneg _

/-- `√D ≤ ‖A‖² + δ`. -/
theorem gramDens_le {δ : ℝ} (hδ : 0 < δ) (A : E2 →L[ℝ] F) : gramDens δ A ≤ ‖A‖ ^ 2 + δ := by
  have h0 : ‖A e₀‖ ≤ ‖A‖ := by
    simpa [e₀] using A.le_opNorm e₀
  have h1 : ‖A e₁‖ ≤ ‖A‖ := by
    simpa [e₁] using A.le_opNorm e₁
  have hp : gramP δ A ≤ ‖A‖ ^ 2 + δ := by
    unfold gramP; gcongr
  have hr : gramR δ A ≤ ‖A‖ ^ 2 + δ := by
    unfold gramR; gcongr
  have hD : gramD δ A ≤ (‖A‖ ^ 2 + δ) ^ 2 := by
    unfold gramD
    nlinarith [gramP_pos hδ A, sq_nonneg (gramQ A),
      show 0 < gramR δ A by unfold gramR; positivity]
  calc gramDens δ A ≤ Real.sqrt ((‖A‖ ^ 2 + δ) ^ 2) := Real.sqrt_le_sqrt hD
    _ = ‖A‖ ^ 2 + δ := Real.sqrt_sq (by positivity)

theorem continuous_gramDens (δ : ℝ) : Continuous (gramDens (F := F) δ) := by
  unfold gramDens gramD gramP gramR gramQ
  fun_prop

namespace EmbeddedRiemannianData

variable {M : Type*} [MetricSpace M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {N : ℕ}

/-- **Builder.** The frame and density are produced from the embedding by the Gram–Schmidt
construction; only the area formula for the `δ`-density is assumed. -/
def ofGram (Φ : IsometricFilling M) (dom : Set E2) (hdom : volume dom ≠ ⊤) (param : E2 → M)
    (lip : NNReal) (lipschitz_param : LipschitzWith lip param)
    (param_surj : param '' dom = Set.univ) (emb : M → EuclideanSpace ℝ (Fin N))
    (lipschitz_emb : LipschitzWith 1 emb)
    (iso : ∀ᵐ x ∂(volume : Measure E2), ∀ ε > 0, ∀ᶠ y in 𝓝 x,
      dist (param y) (param x) ≤ (1 + ε) * ‖emb (param y) - emb (param x)‖)
    {δ : ℝ} (hδ : 0 < δ)
    (area : ENNReal.ofReal
      (4 / Real.pi * ∫ x in dom, gramDens δ (fderiv ℝ (emb ∘ param) x)) ≤
        MeasureTheory.Measure.hausdorffMeasure 2 (Set.univ : Set M)) :
    EmbeddedRiemannianData M N where
  toIsometricFilling := Φ
  dom := dom
  param := param
  lip := lip
  lipschitz_param := lipschitz_param
  param_surj := param_surj
  emb := emb
  lipschitz_emb := lipschitz_emb
  infinitesimal_isometry := iso
  frame := fun x => gramFrame δ (fderiv ℝ (emb ∘ param) x)
  frame_spec := Eventually.of_forall fun x v => gramFrame_spec hδ _ v
  dens := fun x => gramDens δ (fderiv ℝ (emb ∘ param) x)
  dens_spec := fun x => ⟨gramDens_nonneg _ _, (gramDens_mul_frameDet hδ _).ge⟩
  dens_integrable := by
    refine Measure.integrableOn_of_bounded (M := (1 * lip : ℝ) ^ 2 + δ) hdom ?_ ?_
    · exact ((continuous_gramDens δ).measurable.comp
        (measurable_fderiv ℝ (emb ∘ param))).aestronglyMeasurable
    · refine Eventually.of_forall fun x => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (gramDens_nonneg _ _)]
      refine (gramDens_le hδ _).trans ?_
      have := norm_fderiv_le_of_lipschitz ℝ (lipschitz_emb.comp lipschitz_param) (x₀ := x)
      simp only [NNReal.coe_mul, NNReal.coe_one] at this
      gcongr
  area_formula := area

end EmbeddedRiemannianData

end FourierJordan
