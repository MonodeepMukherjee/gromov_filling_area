/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.GreenBox
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Green's theorem on a box: passage to the limit

`GreenBox.integral_jac_eq` is Green's theorem for `C²` maps.  Here we pass to the limit along
`C²` maps `G k` with uniformly bounded derivative, whose Jacobians converge almost everywhere
on the box and whose boundary terms converge to `B`.  The interior is dominated convergence
(the Jacobians are bounded by `2 L²`); the boundary hypothesis is kept abstract and is the part
that still has to be discharged for mollifications of a Lipschitz map (step 2 of
`plans/hypercompute_next_bound.md`).
-/

@[expose] public section

open MeasureTheory Set intervalIntegral Filter Topology

namespace GreenBox

/-- The boundary term of Green's theorem on the box `[a₁,b₁] × [a₂,b₂]`. -/
noncomputable def bdry (F₁ F₂ : ℝ × ℝ → ℝ) (a₁ a₂ b₁ b₂ : ℝ) : ℝ :=
  ((∫ x in a₁..b₁, fieldQ F₁ F₂ (x, b₂)) - ∫ x in a₁..b₁, fieldQ F₁ F₂ (x, a₂)) +
    (∫ y in a₂..b₂, fieldP F₁ F₂ (b₁, y)) - ∫ y in a₂..b₂, fieldP F₁ F₂ (a₁, y)

theorem integral_jac_eq_bdry {F₁ F₂ : ℝ × ℝ → ℝ} (h₁ : ContDiff ℝ 2 F₁) (h₂ : ContDiff ℝ 2 F₂)
    (a₁ a₂ b₁ b₂ : ℝ) :
    (∫ x in a₁..b₁, ∫ y in a₂..b₂, jac F₁ F₂ (x, y)) = bdry F₁ F₂ a₁ a₂ b₁ b₂ :=
  integral_jac_eq h₁ h₂ a₁ a₂ b₁ b₂

/-- Iterated interval integrals over a box are the integral over the box. -/
theorem iter_integral_eq {h : ℝ × ℝ → ℝ} {a₁ b₁ a₂ b₂ : ℝ} (ha₁ : a₁ ≤ b₁) (ha₂ : a₂ ≤ b₂)
    (hint : IntegrableOn h (Ioc a₁ b₁ ×ˢ Ioc a₂ b₂)) :
    (∫ x in a₁..b₁, ∫ y in a₂..b₂, h (x, y)) = ∫ p in Ioc a₁ b₁ ×ˢ Ioc a₂ b₂, h p := by
  have hi : Integrable h ((volume.restrict (Ioc a₁ b₁)).prod (volume.restrict (Ioc a₂ b₂))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]; exact hint
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod _ hi]
  simp only [intervalIntegral.integral_of_le ha₁, intervalIntegral.integral_of_le ha₂]

theorem norm_jac_le {F₁ F₂ : ℝ × ℝ → ℝ} {L : ℝ} (x : ℝ × ℝ)
    (h₁ : ‖fderiv ℝ F₁ x‖ ≤ L) (h₂ : ‖fderiv ℝ F₂ x‖ ≤ L) : |jac F₁ F₂ x| ≤ 2 * L ^ 2 := by
  have hL : 0 ≤ L := (norm_nonneg _).trans h₁
  have e : ∀ (F : ℝ × ℝ → ℝ) (v : ℝ × ℝ), ‖v‖ ≤ 1 → ‖fderiv ℝ F x‖ ≤ L →
      |fderiv ℝ F x v| ≤ L := fun F v hv hF => by
    have := (fderiv ℝ F x).le_opNorm v
    rw [Real.norm_eq_abs] at this
    nlinarith [norm_nonneg v, norm_nonneg (fderiv ℝ F x)]
  have n10 : ‖((1 : ℝ), (0 : ℝ))‖ ≤ 1 := by simp [Prod.norm_def]
  have n01 : ‖((0 : ℝ), (1 : ℝ))‖ ≤ 1 := by simp [Prod.norm_def]
  have a := e F₁ _ n10 h₁
  have b := e F₂ _ n01 h₂
  have c := e F₁ _ n01 h₁
  have d := e F₂ _ n10 h₂
  unfold jac
  have p1 : |fderiv ℝ F₁ x (1, 0) * fderiv ℝ F₂ x (0, 1)| ≤ L ^ 2 := by
    rw [abs_mul, sq]; exact mul_le_mul a b (abs_nonneg _) hL
  have p2 : |fderiv ℝ F₁ x (0, 1) * fderiv ℝ F₂ x (1, 0)| ≤ L ^ 2 := by
    rw [abs_mul, sq]; exact mul_le_mul c d (abs_nonneg _) hL
  calc _ ≤ _ := abs_sub _ _
    _ ≤ L ^ 2 + L ^ 2 := add_le_add p1 p2
    _ = _ := by ring

/-- **Green's theorem on a box, limit form.** If `G₁ k, G₂ k` are `C²` with derivatives bounded
by `L`, their Jacobians converge a.e. on the box to `jac F₁ F₂`, and their boundary terms
converge to `B`, then `∬ jac F₁ F₂ = B`. -/
theorem integral_jac_eq_of_tendsto {F₁ F₂ : ℝ × ℝ → ℝ} {G₁ G₂ : ℕ → ℝ × ℝ → ℝ}
    (hG₁ : ∀ k, ContDiff ℝ 2 (G₁ k)) (hG₂ : ∀ k, ContDiff ℝ 2 (G₂ k)) {L : ℝ}
    (hL₁ : ∀ k x, ‖fderiv ℝ (G₁ k) x‖ ≤ L) (hL₂ : ∀ k x, ‖fderiv ℝ (G₂ k) x‖ ≤ L)
    {a₁ b₁ a₂ b₂ : ℝ} (ha₁ : a₁ ≤ b₁) (ha₂ : a₂ ≤ b₂)
    (hae : ∀ᵐ p ∂(volume.restrict (Ioc a₁ b₁ ×ˢ Ioc a₂ b₂)),
      Tendsto (fun k => jac (G₁ k) (G₂ k) p) atTop (𝓝 (jac F₁ F₂ p)))
    {B : ℝ} (hB : Tendsto (fun k => bdry (G₁ k) (G₂ k) a₁ a₂ b₁ b₂) atTop (𝓝 B)) :
    (∫ x in a₁..b₁, ∫ y in a₂..b₂, jac F₁ F₂ (x, y)) = B := by
  set R : Set (ℝ × ℝ) := Ioc a₁ b₁ ×ˢ Ioc a₂ b₂ with hR
  have hRfin : volume.restrict R univ < ⊤ := by
    rw [Measure.restrict_apply_univ, hR, Measure.volume_eq_prod, Measure.prod_prod]
    simp [ENNReal.mul_lt_top]
  have : IsFiniteMeasure (volume.restrict R) := ⟨hRfin⟩
  have meas : ∀ (A B : ℝ × ℝ → ℝ), Measurable (jac A B) := fun A B => by
    unfold jac
    have m : ∀ (C : ℝ × ℝ → ℝ) (v : ℝ × ℝ), Measurable fun x => fderiv ℝ C x v :=
      fun C v => (measurable_fderiv_apply_const ℝ C v)
    exact ((m A _).mul (m B _)).sub ((m A _).mul (m B _))
  have jmeas : ∀ k, Measurable (jac (G₁ k) (G₂ k)) := fun k => meas _ _
  have bound : ∀ k, ∀ᵐ p ∂(volume.restrict R), ‖jac (G₁ k) (G₂ k) p‖ ≤ 2 * L ^ 2 :=
    fun k => Eventually.of_forall fun p => by
      rw [Real.norm_eq_abs]; exact norm_jac_le p (hL₁ k p) (hL₂ k p)
  have hGint : ∀ k, IntegrableOn (jac (G₁ k) (G₂ k)) R := fun k =>
    Integrable.mono' (integrable_const (2 * L ^ 2)) (jmeas k).aestronglyMeasurable (bound k)
  have hlim : Tendsto (fun k => ∫ p in R, jac (G₁ k) (G₂ k) p) atTop
      (𝓝 (∫ p in R, jac F₁ F₂ p)) :=
    tendsto_integral_of_dominated_convergence (fun _ => 2 * L ^ 2)
      (fun k => (jmeas k).aestronglyMeasurable) (integrable_const _) bound hae
  have hFint : IntegrableOn (jac F₁ F₂) R := by
    refine Integrable.mono' (integrable_const (2 * L ^ 2)) (meas F₁ F₂).aestronglyMeasurable ?_
    filter_upwards [hae, ae_all_iff.2 bound] with p hp hb
    exact le_of_tendsto hp.norm (Eventually.of_forall hb)
  have h2 : Tendsto (fun k => ∫ p in R, jac (G₁ k) (G₂ k) p) atTop (𝓝 B) := by
    refine hB.congr fun k => ?_
    rw [← iter_integral_eq ha₁ ha₂ (hGint k)]
    exact (integral_jac_eq_bdry (hG₁ k) (hG₂ k) a₁ a₂ b₁ b₂).symm
  rw [iter_integral_eq ha₁ ha₂ hFint]
  exact tendsto_nhds_unique hlim h2

end GreenBox
