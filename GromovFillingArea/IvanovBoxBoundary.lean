/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.GreenLimit

/-!
# Ivanov route, milestone M3b (smooth case): `∫∫ det DF` depends only on `F|∂box`

Ivanov (arXiv:0910.2257), Lemma 3.4: `I(f)` is determined by the restriction of `f` to the
boundary. Here for `C²` maps on a box `[a₁,b₁] × [a₂,b₂]`: the boundary term
`GreenBox.bdry` only uses derivatives *along* each edge (`∂₁` on horizontal edges, `∂₂` on
vertical ones), and an edge derivative is the derivative of the restriction to the edge.
So maps that agree on the four edges have the same boundary term, hence by Green's theorem
(`GreenBox.integral_jac_eq_bdry`) the same `∫∫ det DF`.

* `fderiv_horiz`, `fderiv_vert`: edge derivatives are derivatives of restrictions.
* `bdry_congr`: equal boundary values give equal boundary terms.
* `integral_jac_congr_boundary`: **Lemma 3.4** for `C²` maps on a box.

The Lipschitz case (Ivanov's setting) still needs the approximation step of
`GreenBox.integral_jac_eq_of_tendsto`: mollified Jacobians converging a.e.
-/

@[expose] public section

namespace IvanovBox

open Set Filter Topology GreenBox intervalIntegral

/-- The horizontal derivative at `(x, c)` is the derivative of `s ↦ F (s, c)`. -/
theorem fderiv_horiz {F : ℝ × ℝ → ℝ} {x c : ℝ} (hF : DifferentiableAt ℝ F (x, c)) :
    fderiv ℝ F (x, c) (1, 0) = deriv (fun s => F (s, c)) x := by
  have hp : HasDerivAt (fun s : ℝ => (s, c)) ((1 : ℝ), (0 : ℝ)) x :=
    (hasDerivAt_id x).prodMk (hasDerivAt_const x c)
  exact ((hF.hasFDerivAt.comp_hasDerivAt (x := x) hp).deriv).symm

/-- The vertical derivative at `(c, y)` is the derivative of `s ↦ F (c, s)`. -/
theorem fderiv_vert {F : ℝ × ℝ → ℝ} {c y : ℝ} (hF : DifferentiableAt ℝ F (c, y)) :
    fderiv ℝ F (c, y) (0, 1) = deriv (fun s => F (c, s)) y := by
  have hp : HasDerivAt (fun s : ℝ => (c, s)) ((0 : ℝ), (1 : ℝ)) y :=
    (hasDerivAt_const y c).prodMk (hasDerivAt_id y)
  exact ((hF.hasFDerivAt.comp_hasDerivAt (x := y) hp).deriv).symm

/-- Functions agreeing on `[a, b]` have the same derivative on `(a, b)`. -/
theorem deriv_congr_Ioo {u v : ℝ → ℝ} {a b t : ℝ} (ht : t ∈ Ioo a b)
    (h : ∀ s ∈ Icc a b, u s = v s) : deriv u t = deriv v t :=
  Filter.EventuallyEq.deriv_eq
    (Filter.eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) fun s hs => h s (Ioo_subset_Icc_self hs))

variable {F₁ F₂ G₁ G₂ : ℝ × ℝ → ℝ}

/-- Horizontal edge `y = c`: agreeing values give the same `∫ fieldQ`. -/
theorem integral_fieldQ_congr (hF : Differentiable ℝ F₂) (hG : Differentiable ℝ G₂)
    {a b c : ℝ} (hab : a ≤ b) (h₁ : ∀ x ∈ Icc a b, F₁ (x, c) = G₁ (x, c))
    (h₂ : ∀ x ∈ Icc a b, F₂ (x, c) = G₂ (x, c)) :
    ∫ x in a..b, fieldQ F₁ F₂ (x, c) = ∫ x in a..b, fieldQ G₁ G₂ (x, c) := by
  refine integral_congr_uIoo fun x hx => ?_
  rw [uIoo_of_le hab] at hx
  simp only [fieldQ, fderiv_horiz (hF _), fderiv_horiz (hG _), h₁ x (Ioo_subset_Icc_self hx),
    deriv_congr_Ioo hx h₂]

/-- Vertical edge `x = c`: agreeing values give the same `∫ fieldP`. -/
theorem integral_fieldP_congr (hF : Differentiable ℝ F₂) (hG : Differentiable ℝ G₂)
    {a b c : ℝ} (hab : a ≤ b) (h₁ : ∀ y ∈ Icc a b, F₁ (c, y) = G₁ (c, y))
    (h₂ : ∀ y ∈ Icc a b, F₂ (c, y) = G₂ (c, y)) :
    ∫ y in a..b, fieldP F₁ F₂ (c, y) = ∫ y in a..b, fieldP G₁ G₂ (c, y) := by
  refine integral_congr_uIoo fun y hy => ?_
  rw [uIoo_of_le hab] at hy
  simp only [fieldP, fderiv_vert (hF _), fderiv_vert (hG _), h₁ y (Ioo_subset_Icc_self hy),
    deriv_congr_Ioo hy h₂]

/-- The boundary of the box `[a₁,b₁] × [a₂,b₂]`. -/
def boxBoundary (a₁ a₂ b₁ b₂ : ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Icc a₁ b₁ ∧ (p.2 = a₂ ∨ p.2 = b₂)} ∪ {p | p.2 ∈ Icc a₂ b₂ ∧ (p.1 = a₁ ∨ p.1 = b₁)}

/-- Maps agreeing on the boundary of the box have the same Green boundary term. -/
theorem bdry_congr (hF : Differentiable ℝ F₂) (hG : Differentiable ℝ G₂)
    {a₁ a₂ b₁ b₂ : ℝ} (ha₁ : a₁ ≤ b₁) (ha₂ : a₂ ≤ b₂)
    (h₁ : ∀ p ∈ boxBoundary a₁ a₂ b₁ b₂, F₁ p = G₁ p)
    (h₂ : ∀ p ∈ boxBoundary a₁ a₂ b₁ b₂, F₂ p = G₂ p) :
    bdry F₁ F₂ a₁ a₂ b₁ b₂ = bdry G₁ G₂ a₁ a₂ b₁ b₂ := by
  have hh : ∀ c, (c = a₂ ∨ c = b₂) → ∀ x ∈ Icc a₁ b₁, (x, c) ∈ boxBoundary a₁ a₂ b₁ b₂ :=
    fun c hc x hx => Or.inl ⟨hx, hc⟩
  have hv : ∀ c, (c = a₁ ∨ c = b₁) → ∀ y ∈ Icc a₂ b₂, (c, y) ∈ boxBoundary a₁ a₂ b₁ b₂ :=
    fun c hc y hy => Or.inr ⟨hy, hc⟩
  unfold bdry
  rw [integral_fieldQ_congr hF hG ha₁ (fun x hx => h₁ _ (hh _ (Or.inr rfl) x hx))
      (fun x hx => h₂ _ (hh _ (Or.inr rfl) x hx)),
    integral_fieldQ_congr hF hG ha₁ (fun x hx => h₁ _ (hh _ (Or.inl rfl) x hx))
      (fun x hx => h₂ _ (hh _ (Or.inl rfl) x hx)),
    integral_fieldP_congr hF hG ha₂ (fun y hy => h₁ _ (hv _ (Or.inr rfl) y hy))
      (fun y hy => h₂ _ (hv _ (Or.inr rfl) y hy)),
    integral_fieldP_congr hF hG ha₂ (fun y hy => h₁ _ (hv _ (Or.inl rfl) y hy))
      (fun y hy => h₂ _ (hv _ (Or.inl rfl) y hy))]

/-- **Ivanov Lemma 3.4 (`C²`, box).** If `(F₁, F₂)` and `(G₁, G₂)` agree on the boundary of
the box, then `∫∫ det DF = ∫∫ det DG` over the box. -/
theorem integral_jac_congr_boundary (hF₁ : ContDiff ℝ 2 F₁) (hF₂ : ContDiff ℝ 2 F₂)
    (hG₁ : ContDiff ℝ 2 G₁) (hG₂ : ContDiff ℝ 2 G₂) {a₁ a₂ b₁ b₂ : ℝ} (ha₁ : a₁ ≤ b₁)
    (ha₂ : a₂ ≤ b₂) (h₁ : ∀ p ∈ boxBoundary a₁ a₂ b₁ b₂, F₁ p = G₁ p)
    (h₂ : ∀ p ∈ boxBoundary a₁ a₂ b₁ b₂, F₂ p = G₂ p) :
    (∫ x in a₁..b₁, ∫ y in a₂..b₂, jac F₁ F₂ (x, y)) =
      ∫ x in a₁..b₁, ∫ y in a₂..b₂, jac G₁ G₂ (x, y) := by
  rw [integral_jac_eq_bdry hF₁ hF₂, integral_jac_eq_bdry hG₁ hG₂,
    bdry_congr (hF₂.differentiable (by norm_num)) (hG₂.differentiable (by norm_num))
      ha₁ ha₂ h₁ h₂]

end IvanovBox

end
