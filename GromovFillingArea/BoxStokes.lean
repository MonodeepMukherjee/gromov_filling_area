/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.GreenLipschitz
public import GromovFillingArea.BoundaryEdge

/-!
# Green's theorem on a box of the Euclidean plane

`box_stokes`: let `F, G` be Lipschitz on the closed box `[a₁, b₁] × [a₂, b₂]` of the plane and let
`F` vanish on the three edges `x = b₁`, `y = a₂`, `y = b₂`. Then the integral of
`det (∇F, ∇G)` over the open box is `-∫ F(a₁, y) ∂_y G(a₁, y) dy`.
-/

@[expose] public section

namespace BoxStokes

open Set Filter Topology MeasureTheory intervalIntegral GreenBox GreenLipschitz RiemannArea
  TorusForm BoundaryEdge
open scoped NNReal

/-- The linear identification of `ℝ × ℝ` with the Euclidean plane. -/
noncomputable def toPl : (ℝ × ℝ) ≃L[ℝ] Pl :=
  (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm.trans (EuclideanSpace.equiv (Fin 2) ℝ).symm

@[simp] theorem toPl_zero (p : ℝ × ℝ) : toPl p 0 = p.1 := rfl

@[simp] theorem toPl_one (p : ℝ × ℝ) : toPl p 1 = p.2 := rfl

theorem toPl_eta (v : Pl) : toPl (v 0, v 1) = v := by
  ext i
  fin_cases i <;> rfl

theorem toPl_e0 : toPl (1, 0) = EuclideanSpace.single 0 1 := by
  ext i
  fin_cases i <;> simp

theorem toPl_e1 : toPl (0, 1) = EuclideanSpace.single 1 1 := by
  ext i
  fin_cases i <;> simp

theorem measurePreserving_toPl : MeasurePreserving toPl volume volume :=
  (PiLp.volume_preserving_toLp (Fin 2)).comp (volume_preserving_finTwoArrow ℝ).symm

theorem lipschitz_toPl : LipschitzWith 2 toPl := by
  refine LipschitzWith.of_dist_le_mul fun p q => ?_
  rw [EuclideanSpace.dist_eq]
  simp only [Fin.sum_univ_two, toPl_zero, toPl_one, Prod.dist_eq]
  have h1 := le_max_left (dist p.1 q.1) (dist p.2 q.2)
  have h2 := le_max_right (dist p.1 q.1) (dist p.2 q.2)
  have h3 : 0 ≤ dist p.1 q.1 := dist_nonneg
  have h4 : 0 ≤ dist p.2 q.2 := dist_nonneg
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  push_cast
  nlinarith

/-- The closed box. -/
def cbox (a₁ a₂ b₁ b₂ : ℝ) : Set Pl := {v | v 0 ∈ Icc a₁ b₁ ∧ v 1 ∈ Icc a₂ b₂}

/-- The open box. -/
def obox (a₁ a₂ b₁ b₂ : ℝ) : Set Pl := {v | v 0 ∈ Ioo a₁ b₁ ∧ v 1 ∈ Ioo a₂ b₂}

theorem isOpen_obox (a₁ a₂ b₁ b₂ : ℝ) : IsOpen (obox a₁ a₂ b₁ b₂) :=
  (isOpen_Ioo.preimage (by fun_prop : Continuous fun v : Pl => v 0)).inter
    (isOpen_Ioo.preimage (by fun_prop : Continuous fun v : Pl => v 1))

/-- The Jacobian in the two parametrizations. -/
theorem jac_eq_det2 (F G : Pl → ℝ) (p : ℝ × ℝ) :
    jac (fun q => F (toPl q)) (fun q => G (toPl q)) p =
      det2 (grad F (toPl p)) (grad G (toPl p)) := by
  have h : ∀ H : Pl → ℝ, fderiv ℝ (fun q => H (toPl q)) p =
      (fderiv ℝ H (toPl p)).comp (toPl : (ℝ × ℝ) →L[ℝ] Pl) := fun H =>
    toPl.comp_right_fderiv
  unfold jac det2 grad
  rw [h F, h G]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, toPl_e0, toPl_e1]

/-- **Green's theorem on a box**, for functions Lipschitz on the closed box. -/
theorem box_stokes {F G : Pl → ℝ} {a₁ a₂ b₁ b₂ : ℝ} (h1 : a₁ ≤ b₁) (h2 : a₂ ≤ b₂) {KF KG : ℝ≥0}
    (hF : LipschitzOnWith KF F (cbox a₁ a₂ b₁ b₂)) (hG : LipschitzOnWith KG G (cbox a₁ a₂ b₁ b₂))
    (hr : ∀ y ∈ Icc a₂ b₂, F (toPl (b₁, y)) = 0) (hb : ∀ x ∈ Icc a₁ b₁, F (toPl (x, a₂)) = 0)
    (ht : ∀ x ∈ Icc a₁ b₁, F (toPl (x, b₂)) = 0) :
    ∫ v in obox a₁ a₂ b₁ b₂, det2 (grad F v) (grad G v) =
      -∫ y in a₂..b₂, F (toPl (a₁, y)) * deriv (fun y => G (toPl (a₁, y))) y := by
  set Q : Set (ℝ × ℝ) := Icc a₁ b₁ ×ˢ Icc a₂ b₂ with hQ
  have hmaps : MapsTo toPl Q (cbox a₁ a₂ b₁ b₂) := fun p hp => ⟨hp.1, hp.2⟩
  set K : ℝ≥0 := max (KF * 2) (KG * 2) with hK
  obtain ⟨F₁, hF₁, hFe⟩ := ((hF.comp lipschitz_toPl.lipschitzOnWith hmaps).weaken
    (le_max_left (KF * 2) (KG * 2))).extend_real
  obtain ⟨F₂, hF₂, hGe⟩ := ((hG.comp lipschitz_toPl.lipschitzOnWith hmaps).weaken
    (le_max_right (KF * 2) (KG * 2))).extend_real
  have hgreen := integral_jac_eq_bdryLip hF₁ hF₂ h1 h2
  -- the left side
  set B : Set (ℝ × ℝ) := Ioo a₁ b₁ ×ˢ Ioo a₂ b₂ with hB
  have hBo : IsOpen B := isOpen_Ioo.prod isOpen_Ioo
  have hBQ : B ⊆ Q := prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  have hjacm : Measurable (jac F₁ F₂) :=
    ((measurable_fderiv_apply_const ℝ F₁ _).mul (measurable_fderiv_apply_const ℝ F₂ _)).sub
      ((measurable_fderiv_apply_const ℝ F₁ _).mul (measurable_fderiv_apply_const ℝ F₂ _))
  have hjacb : ∀ p, ‖jac F₁ F₂ p‖ ≤ 2 * (K : ℝ) ^ 2 := by
    intro p
    have b1 : ∀ v : ℝ × ℝ, ‖v‖ ≤ 1 → |fderiv ℝ F₁ p v| ≤ K := fun v hv =>
      ((fderiv ℝ F₁ p).le_opNorm v).trans ((mul_le_mul (norm_fderiv_le_of_lipschitz ℝ hF₁) hv
        (norm_nonneg _) K.coe_nonneg).trans_eq (mul_one _))
    have b2 : ∀ v : ℝ × ℝ, ‖v‖ ≤ 1 → |fderiv ℝ F₂ p v| ≤ K := fun v hv =>
      ((fderiv ℝ F₂ p).le_opNorm v).trans ((mul_le_mul (norm_fderiv_le_of_lipschitz ℝ hF₂) hv
        (norm_nonneg _) K.coe_nonneg).trans_eq (mul_one _))
    have e1 : ‖((1, 0) : ℝ × ℝ)‖ ≤ 1 := by simp [Prod.norm_def]
    have e2 : ‖((0, 1) : ℝ × ℝ)‖ ≤ 1 := by simp [Prod.norm_def]
    unfold jac
    rw [Real.norm_eq_abs]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul]
    have m1 := mul_le_mul (b1 _ e1) (b2 _ e2) (abs_nonneg _) K.coe_nonneg
    have m2 := mul_le_mul (b1 _ e2) (b2 _ e1) (abs_nonneg _) K.coe_nonneg
    nlinarith
  have hBfin : volume B ≠ ⊤ := by
    rw [hB, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hint : IntegrableOn (jac F₁ F₂) B (volume.prod volume) :=
    Measure.integrableOn_of_bounded (M := 2 * (K : ℝ) ^ 2) hBfin hjacm.aestronglyMeasurable
      (Eventually.of_forall hjacb)
  have hiter : (∫ x in a₁..b₁, ∫ y in a₂..b₂, jac F₁ F₂ (x, y)) = ∫ p in B, jac F₁ F₂ p := by
    rw [Measure.volume_eq_prod, setIntegral_prod _ hint, integral_of_le h1,
      integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun x _ => ?_
    rw [integral_of_le h2, integral_Ioc_eq_integral_Ioo]
  have hpre : toPl ⁻¹' (obox a₁ a₂ b₁ b₂) = B := rfl
  have hleft : ∫ v in obox a₁ a₂ b₁ b₂, det2 (grad F v) (grad G v) = ∫ p in B, jac F₁ F₂ p := by
    rw [← measurePreserving_toPl.setIntegral_preimage_emb
      toPl.toHomeomorph.measurableEmbedding, hpre]
    refine setIntegral_congr_fun hBo.measurableSet fun p hp => ?_
    rw [← jac_eq_det2]
    have n1 : F₁ =ᶠ[𝓝 p] fun q => F (toPl q) := by
      filter_upwards [hBo.mem_nhds hp] with q hq using (hFe (hBQ hq)).symm
    have n2 : F₂ =ᶠ[𝓝 p] fun q => G (toPl q) := by
      filter_upwards [hBo.mem_nhds hp] with q hq using (hGe (hBQ hq)).symm
    unfold jac
    rw [n1.fderiv_eq, n2.fderiv_eq]
  rw [hleft, ← hiter, hgreen]
  -- the right side
  have hza : a₂ ∈ Icc a₂ b₂ := ⟨le_rfl, h2⟩
  have hzb : b₂ ∈ Icc a₂ b₂ := ⟨h2, le_rfl⟩
  have hla : a₁ ∈ Icc a₁ b₁ := ⟨le_rfl, h1⟩
  have hlb : b₁ ∈ Icc a₁ b₁ := ⟨h1, le_rfl⟩
  have z1 : ∫ x in a₁..b₁, F₁ (x, b₂) * deriv (fun s => F₂ (s, b₂)) x = ∫ _ in a₁..b₁, (0 : ℝ) :=
    intervalIntegral.integral_congr_Ioo_of_le h1 fun x hx => by
      have hx' := Ioo_subset_Icc_self hx
      rw [← hFe (show (x, b₂) ∈ Q from ⟨hx', hzb⟩)]
      simp [ht x hx']
  have z2 : ∫ x in a₁..b₁, F₁ (x, a₂) * deriv (fun s => F₂ (s, a₂)) x = ∫ _ in a₁..b₁, (0 : ℝ) :=
    intervalIntegral.integral_congr_Ioo_of_le h1 fun x hx => by
      have hx' := Ioo_subset_Icc_self hx
      rw [← hFe (show (x, a₂) ∈ Q from ⟨hx', hza⟩)]
      simp [hb x hx']
  have z3 : ∫ y in a₂..b₂, F₁ (b₁, y) * deriv (fun s => F₂ (b₁, s)) y = ∫ _ in a₂..b₂, (0 : ℝ) :=
    intervalIntegral.integral_congr_Ioo_of_le h2 fun y hy => by
      have hy' := Ioo_subset_Icc_self hy
      rw [← hFe (show (b₁, y) ∈ Q from ⟨hlb, hy'⟩)]
      simp [hr y hy']
  have z4 : ∫ y in a₂..b₂, F₁ (a₁, y) * deriv (fun s => F₂ (a₁, s)) y =
      ∫ y in a₂..b₂, F (toPl (a₁, y)) * deriv (fun y => G (toPl (a₁, y))) y :=
    intervalIntegral.integral_congr_Ioo_of_le h2 fun y hy => by
      have hy' := Ioo_subset_Icc_self hy
      rw [← hFe (show (a₁, y) ∈ Q from ⟨hla, hy'⟩)]
      have he : (fun s => F₂ (a₁, s)) =ᶠ[𝓝 y] fun s => G (toPl (a₁, s)) := by
        filter_upwards [Icc_mem_nhds hy.1 hy.2] with s hs
        exact (hGe (show (a₁, s) ∈ Q from ⟨hla, hs⟩)).symm
      rw [he.deriv_eq]
      rfl
  rw [bdryLip, z1, z2, z3, z4]
  simp

end BoxStokes
