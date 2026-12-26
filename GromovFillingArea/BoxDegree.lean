/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.SquareDegree
public import GromovFillingArea.BoxStokes

/-!
# Integrality on finite unions of boxes

* `exists_int_cbox`: the degree lemma `SquareDegree.exists_int_integral_jac` for functions on the
  Euclidean plane that are Lipschitz near a closed box.
* `exists_int_iUnion`: if the integral of `J` over each set of a family closed under intersections
  is a multiple of `4`, then so is the integral over each finite union (inclusion-exclusion).
-/

@[expose] public section

namespace BoxDegree

open Set Filter Topology MeasureTheory GreenBox GreenLipschitz RiemannArea TorusForm BoxStokes
open scoped NNReal

theorem cbox_inter (a₁ a₂ b₁ b₂ a₁' a₂' b₁' b₂' : ℝ) :
    cbox a₁ a₂ b₁ b₂ ∩ cbox a₁' a₂' b₁' b₂' =
      cbox (max a₁ a₁') (max a₂ a₂') (min b₁ b₁') (min b₂ b₂') := by
  ext v
  simp only [cbox, mem_inter_iff, mem_ofPred_eq, mem_Icc, max_le_iff, le_min_iff]
  tauto

theorem cbox_eq_image (a₁ a₂ b₁ b₂ : ℝ) :
    cbox a₁ a₂ b₁ b₂ = toPl '' (Icc a₁ b₁ ×ˢ Icc a₂ b₂) := by
  ext v
  constructor
  · exact fun h => ⟨(v 0, v 1), ⟨h.1, h.2⟩, toPl_eta v⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨hp.1, hp.2⟩

theorem isCompact_cbox (a₁ a₂ b₁ b₂ : ℝ) : IsCompact (cbox a₁ a₂ b₁ b₂) := by
  rw [cbox_eq_image]
  exact (isCompact_Icc.prod isCompact_Icc).image toPl.continuous

/-- The four edges of a box. -/
def edges (a₁ a₂ b₁ b₂ : ℝ) : Set Pl :=
  {v ∈ cbox a₁ a₂ b₁ b₂ | v 0 = a₁ ∨ v 0 = b₁ ∨ v 1 = a₂ ∨ v 1 = b₂}

theorem isCompact_edges (a₁ a₂ b₁ b₂ : ℝ) : IsCompact (edges a₁ a₂ b₁ b₂) := by
  have h0 : Continuous fun v : Pl => v 0 := by fun_prop
  have h1 : Continuous fun v : Pl => v 1 := by fun_prop
  exact (isCompact_cbox a₁ a₂ b₁ b₂).inter_right
    ((isClosed_eq h0 continuous_const).union ((isClosed_eq h0 continuous_const).union
      ((isClosed_eq h1 continuous_const).union (isClosed_eq h1 continuous_const))))

theorem mem_obox_of_notMem_edges {a₁ a₂ b₁ b₂ : ℝ} {v : Pl} (h : v ∈ cbox a₁ a₂ b₁ b₂)
    (he : v ∉ edges a₁ a₂ b₁ b₂) : v ∈ obox a₁ a₂ b₁ b₂ := by
  have h1 : ¬ (v 0 = a₁ ∨ v 0 = b₁ ∨ v 1 = a₂ ∨ v 1 = b₂) := fun h2 => he ⟨h, h2⟩
  push Not at h1
  exact ⟨⟨lt_of_le_of_ne h.1.1 h1.1.symm, lt_of_le_of_ne h.1.2 h1.2.1⟩,
    ⟨lt_of_le_of_ne h.2.1 h1.2.2.1.symm, lt_of_le_of_ne h.2.2 h1.2.2.2⟩⟩

/-- The edges of the intersection of two boxes are contained in the edges of the boxes. -/
theorem edges_inter {a₁ a₂ b₁ b₂ a₁' a₂' b₁' b₂' : ℝ} {v : Pl}
    (h : v ∈ edges (max a₁ a₁') (max a₂ a₂') (min b₁ b₁') (min b₂ b₂')) :
    v ∈ edges a₁ a₂ b₁ b₂ ∨ v ∈ edges a₁' a₂' b₁' b₂' := by
  obtain ⟨hc, he⟩ := h
  rw [← cbox_inter] at hc
  rcases he with he | he | he | he
  · rcases max_choice a₁ a₁' with h1 | h1 <;> rw [h1] at he
    · exact Or.inl ⟨hc.1, by tauto⟩
    · exact Or.inr ⟨hc.2, by tauto⟩
  · rcases min_choice b₁ b₁' with h1 | h1 <;> rw [h1] at he
    · exact Or.inl ⟨hc.1, by tauto⟩
    · exact Or.inr ⟨hc.2, by tauto⟩
  · rcases max_choice a₂ a₂' with h1 | h1 <;> rw [h1] at he
    · exact Or.inl ⟨hc.1, by tauto⟩
    · exact Or.inr ⟨hc.2, by tauto⟩
  · rcases min_choice b₂ b₂' with h1 | h1 <;> rw [h1] at he
    · exact Or.inl ⟨hc.1, by tauto⟩
    · exact Or.inr ⟨hc.2, by tauto⟩

theorem norm_jac_le {F₁ F₂ : ℝ × ℝ → ℝ} {K : ℝ≥0} (h₁ : LipschitzWith K F₁)
    (h₂ : LipschitzWith K F₂) (p : ℝ × ℝ) : ‖jac F₁ F₂ p‖ ≤ 2 * (K : ℝ) ^ 2 := by
  have b : ∀ {F : ℝ × ℝ → ℝ}, LipschitzWith K F → ∀ v : ℝ × ℝ, ‖v‖ ≤ 1 →
      |fderiv ℝ F p v| ≤ K := fun {F} hF v hv =>
    ((fderiv ℝ F p).le_opNorm v).trans ((mul_le_mul (norm_fderiv_le_of_lipschitz ℝ hF) hv
      (norm_nonneg _) K.coe_nonneg).trans_eq (mul_one _))
  have e1 : ‖((1, 0) : ℝ × ℝ)‖ ≤ 1 := by simp [Prod.norm_def]
  have e2 : ‖((0, 1) : ℝ × ℝ)‖ ≤ 1 := by simp [Prod.norm_def]
  unfold jac
  rw [Real.norm_eq_abs]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul]
  have m1 := mul_le_mul (b h₁ _ e1) (b h₂ _ e2) (abs_nonneg _) K.coe_nonneg
  have m2 := mul_le_mul (b h₁ _ e2) (b h₂ _ e1) (abs_nonneg _) K.coe_nonneg
  nlinarith

/-- **The degree on a box is an integer**, for functions that are Lipschitz on the closed box and
map its edges to the boundary of the square `[-1, 1]²`. -/
theorem exists_int_cbox {F G : Pl → ℝ} {a₁ a₂ b₁ b₂ : ℝ} {KF KG : ℝ≥0}
    (hF : LipschitzOnWith KF F (cbox a₁ a₂ b₁ b₂)) (hG : LipschitzOnWith KG G (cbox a₁ a₂ b₁ b₂))
    (hF1 : ∀ v ∈ cbox a₁ a₂ b₁ b₂, |F v| ≤ 1) (hG1 : ∀ v ∈ cbox a₁ a₂ b₁ b₂, |G v| ≤ 1)
    (he : ∀ v ∈ edges a₁ a₂ b₁ b₂, |F v| = 1 ∨ |G v| = 1) :
    IntegrableOn (fun v => det2 (grad F v) (grad G v)) (cbox a₁ a₂ b₁ b₂) ∧
      ∃ n : ℤ, ∫ v in cbox a₁ a₂ b₁ b₂, det2 (grad F v) (grad G v) = 4 * n := by
  by_cases h1 : a₁ ≤ b₁
  swap
  · have : cbox a₁ a₂ b₁ b₂ = ∅ := eq_empty_of_forall_notMem fun v hv => h1 (hv.1.1.trans hv.1.2)
    rw [this]
    exact ⟨integrableOn_empty, 0, by simp⟩
  by_cases h2 : a₂ ≤ b₂
  swap
  · have : cbox a₁ a₂ b₁ b₂ = ∅ := eq_empty_of_forall_notMem fun v hv => h2 (hv.2.1.trans hv.2.2)
    rw [this]
    exact ⟨integrableOn_empty, 0, by simp⟩
  set Q : Set (ℝ × ℝ) := Icc a₁ b₁ ×ˢ Icc a₂ b₂ with hQ
  have hmaps : MapsTo toPl Q (cbox a₁ a₂ b₁ b₂) := fun p hp => ⟨hp.1, hp.2⟩
  obtain ⟨F₁, hF₁, hFe⟩ := ((hF.comp lipschitz_toPl.lipschitzOnWith hmaps).weaken
    (le_max_left (KF * 2) (KG * 2))).extend_real
  obtain ⟨F₂, hF₂, hGe⟩ := ((hG.comp lipschitz_toPl.lipschitzOnWith hmaps).weaken
    (le_max_right (KF * 2) (KG * 2))).extend_real
  set K : ℝ≥0 := max (KF * 2) (KG * 2)
  set B : Set (ℝ × ℝ) := Ioo a₁ b₁ ×ˢ Ioo a₂ b₂ with hB
  have hBo : IsOpen B := isOpen_Ioo.prod isOpen_Ioo
  have hBQ : B ⊆ Q := prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  have hBae : B =ᵐ[volume] Q := by
    rw [Measure.volume_eq_prod]
    exact Measure.set_prod_ae_eq Ioo_ae_eq_Icc Ioo_ae_eq_Icc
  have hjacm : Measurable (jac F₁ F₂) :=
    ((measurable_fderiv_apply_const ℝ F₁ _).mul (measurable_fderiv_apply_const ℝ F₂ _)).sub
      ((measurable_fderiv_apply_const ℝ F₁ _).mul (measurable_fderiv_apply_const ℝ F₂ _))
  have hBfin : volume B ≠ ⊤ := by
    rw [hB, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hint : IntegrableOn (jac F₁ F₂) B volume :=
    Measure.integrableOn_of_bounded (M := 2 * (K : ℝ) ^ 2) hBfin hjacm.aestronglyMeasurable
      (Eventually.of_forall (norm_jac_le hF₁ hF₂))
  have hcongr : ∀ p ∈ B, jac F₁ F₂ p = det2 (grad F (toPl p)) (grad G (toPl p)) := fun p hp => by
    rw [← jac_eq_det2]
    have n1 : F₁ =ᶠ[𝓝 p] fun q => F (toPl q) := by
      filter_upwards [hBo.mem_nhds hp] with q hq using (hFe (hBQ hq)).symm
    have n2 : F₂ =ᶠ[𝓝 p] fun q => G (toPl q) := by
      filter_upwards [hBo.mem_nhds hp] with q hq using (hGe (hBQ hq)).symm
    unfold jac
    rw [n1.fderiv_eq, n2.fderiv_eq]
  have hint2 := (integrableOn_congr_fun hcongr hBo.measurableSet).1 hint
  rw [integrableOn_congr_set_ae hBae] at hint2
  have hpre : toPl ⁻¹' cbox a₁ a₂ b₁ b₂ = Q := rfl
  have hemb := toPl.toHomeomorph.measurableEmbedding
  refine ⟨?_, ?_⟩
  · rw [← measurePreserving_toPl.integrableOn_comp_preimage hemb]
    exact hint2
  · rw [← measurePreserving_toPl.setIntegral_preimage_emb hemb, hpre, ← setIntegral_congr_set hBae,
      ← setIntegral_congr_fun hBo.measurableSet hcongr]
    have hiter : (∫ x in a₁..b₁, ∫ y in a₂..b₂, jac F₁ F₂ (x, y)) = ∫ p in B, jac F₁ F₂ p := by
      rw [Measure.volume_eq_prod] at hint ⊢
      rw [setIntegral_prod _ hint, intervalIntegral.integral_of_le h1,
        integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun x _ => ?_
      rw [intervalIntegral.integral_of_le h2, integral_Ioc_eq_integral_Ioo]
    rw [← hiter]
    have eF : ∀ p ∈ Q, F₁ p = F (toPl p) := fun p hp => (hFe hp).symm
    have eG : ∀ p ∈ Q, F₂ p = G (toPl p) := fun p hp => (hGe hp).symm
    refine SquareDegree.exists_int_integral_jac hF₁ hF₂ h1 h2
      (fun p hp => by rw [eF p hp]; exact hF1 _ (hmaps hp))
      (fun p hp => by rw [eG p hp]; exact hG1 _ (hmaps hp)) (fun x hx y hy => ?_)
      (fun y hy x hx => ?_)
    · have hp : (x, y) ∈ Q := by
        rcases hy with rfl | rfl
        exacts [⟨hx, ⟨le_rfl, h2⟩⟩, ⟨hx, ⟨h2, le_rfl⟩⟩]
      rw [eF _ hp, eG _ hp]
      refine he _ ⟨hmaps hp, ?_⟩
      rcases hy with h | h
      exacts [Or.inr (Or.inr (Or.inl h)), Or.inr (Or.inr (Or.inr h))]
    · have hp : (x, y) ∈ Q := by
        rcases hx with rfl | rfl
        exacts [⟨⟨le_rfl, h1⟩, hy⟩, ⟨⟨h1, le_rfl⟩, hy⟩]
      rw [eF _ hp, eG _ hp]
      refine he _ ⟨hmaps hp, ?_⟩
      rcases hx with h | h
      exacts [Or.inl h, Or.inr (Or.inl h)]

/-- **Inclusion-exclusion.** If the integral over each set of a family closed under intersections
is a multiple of `4`, then so is the integral over each finite union of sets of the family. -/
theorem exists_int_iUnion {α : Type*} [MeasurableSpace α] {μ : Measure α} {J : α → ℝ}
    {𝒬 : Set (Set α)} (hinter : ∀ Q ∈ 𝒬, ∀ Q' ∈ 𝒬, Q ∩ Q' ∈ 𝒬) (hm : ∀ Q ∈ 𝒬, MeasurableSet Q)
    (hi : ∀ Q ∈ 𝒬, IntegrableOn J Q μ) (hn : ∀ Q ∈ 𝒬, ∃ n : ℤ, ∫ x in Q, J x ∂μ = 4 * n)
    (N : ℕ) : ∀ q : Fin N → Set α, (∀ k, q k ∈ 𝒬) →
      ∃ n : ℤ, ∫ x in ⋃ k, q k, J x ∂μ = 4 * n := by
  induction N with
  | zero => exact fun q _ => ⟨0, by simp⟩
  | succ N ih =>
    intro q hq
    set U := ⋃ k : Fin N, q k.succ with hU
    have hsplit : ⋃ k, q k = q 0 ∪ U := by
      ext x
      simp only [mem_iUnion, mem_union, hU, Fin.exists_fin_succ]
    obtain ⟨n₁, h₁⟩ := hn _ (hq 0)
    obtain ⟨n₂, h₂⟩ := ih (fun k => q k.succ) fun k => hq _
    obtain ⟨n₃, h₃⟩ := ih (fun k => q 0 ∩ q k.succ) fun k => hinter _ (hq 0) _ (hq _)
    rw [← inter_iUnion] at h₃
    have hUm : MeasurableSet U := MeasurableSet.iUnion fun k => hm _ (hq _)
    have hUi : IntegrableOn J U μ := integrableOn_finite_iUnion.2 fun k => hi _ (hq _)
    have h4 := setIntegral_union (μ := μ) (f := J) (disjoint_sdiff_right (s := q 0) (t := U))
      (hUm.diff (hm _ (hq 0))) (hi _ (hq 0)) (hUi.mono_set sdiff_subset)
    have h5 := integral_inter_add_sdiff (μ := μ) (f := J) (s := U) (hm _ (hq 0)) hUi
    rw [inter_comm] at h5
    refine ⟨n₁ + n₂ - n₃, ?_⟩
    rw [hsplit, ← union_sdiff_self, h4]
    push_cast
    linarith

end BoxDegree

end
