/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.ApproxFDerivGeneral
public import GromovFillingArea.TangentProjection
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Area formula for embedded parametrizations, step 3: partition and summation

For `f = emb ∘ param : E2 → ℝᴺ` with `param` Lipschitz and **injective on `dom`** and `emb`
1-Lipschitz, we prove the lower area formula

    (4/π) ∫_dom √det(DfᵀDf) ≤ μH[2](M),

which is the area hypothesis of `GramLimit.embedded_hausdorff_bound`.

Proof. Fix `η > 0`. At each `A₀` choose a tangent projection `P` and radius `ρ`
(`exists_good_radius`), and a radius `r(A₀) ≤ ρ/2` that also makes `P ∘ f` injective when
`det (P ∘ A₀) ≠ 0`. Mathlib's partition lemma splits `dom` into pieces on which `f` is
`r(A₀)`-close to a linear map `A₀`; on each piece `Df` is a.e. within `ρ` of `A₀`
(`norm_fderiv_sub_le_of_approx`), so either `P ∘ f` is injective with
`|det D(P ∘ f)| ≥ √det G - η` and the projected area formula applies, or `√det G ≤ 2η` there.
Summing over pieces uses that `param` maps them to disjoint Borel sets (Lusin–Souslin).
Finally `η → 0` by monotone convergence.
-/

@[expose] public section

noncomputable section

open Set Filter Topology MeasureTheory Metric Function
open scoped NNReal ENNReal

namespace FourierJordan

section Piece

variable {N : ℕ}

local notation "Fn" => EuclideanSpace ℝ (Fin N)

theorem exists_good_radius (A₀ : E2 →L[ℝ] Fn) {η : ℝ} (hη : 0 < η) :
    ∃ P : Fn →L[ℝ] E2, (∀ w, ‖P w‖ ≤ ‖w‖) ∧ ∃ ρ > 0, ∀ A : E2 →L[ℝ] Fn, dist A A₀ < ρ →
      gramDens 0 A - η ≤ |(P.comp A).det| ∧ gramDens 0 A ≤ gramDens 0 A₀ + η := by
  obtain ⟨P, hP, hev⟩ := exists_tangentProjection A₀ hη
  have h2 : ∀ᶠ A in 𝓝 A₀, gramDens 0 A < gramDens 0 A₀ + η :=
    (continuous_gramDens 0).continuousAt.eventually (gt_mem_nhds (by linarith))
  obtain ⟨ρ, hρ, h⟩ := Metric.eventually_nhds_iff.1 (hev.and h2)
  exact ⟨P, hP, ρ, hρ, fun A hA => ⟨(h hA).1, (h hA).2.le⟩⟩

/-- The chosen tangent projection. -/
def goodP {η : ℝ} (hη : 0 < η) (A₀ : E2 →L[ℝ] Fn) : Fn →L[ℝ] E2 :=
  (exists_good_radius A₀ hη).choose

theorem goodP_spec {η : ℝ} (hη : 0 < η) (A₀ : E2 →L[ℝ] Fn) :
    (∀ w, ‖goodP hη A₀ w‖ ≤ ‖w‖) ∧ ∃ ρ > 0, ∀ A : E2 →L[ℝ] Fn, dist A A₀ < ρ →
      gramDens 0 A - η ≤ |((goodP hη A₀).comp A).det| ∧
        gramDens 0 A ≤ gramDens 0 A₀ + η :=
  (exists_good_radius A₀ hη).choose_spec

/-- The chosen radius. -/
def goodρ {η : ℝ} (hη : 0 < η) (A₀ : E2 →L[ℝ] Fn) : ℝ := (goodP_spec hη A₀).2.choose

theorem goodρ_pos {η : ℝ} (hη : 0 < η) (A₀ : E2 →L[ℝ] Fn) : 0 < goodρ hη A₀ :=
  (goodP_spec hη A₀).2.choose_spec.1

theorem goodρ_spec {η : ℝ} (hη : 0 < η) (A₀ : E2 →L[ℝ] Fn) (A : E2 →L[ℝ] Fn)
    (hA : dist A A₀ < goodρ hη A₀) :
    gramDens 0 A - η ≤ |((goodP hη A₀).comp A).det| ∧ gramDens 0 A ≤ gramDens 0 A₀ + η :=
  (goodP_spec hη A₀).2.choose_spec.2 A hA

theorem nnnorm_symm_ne_zero (e : E2 ≃L[ℝ] E2) : ‖(e.symm : E2 →L[ℝ] E2)‖₊ ≠ 0 := by
  intro h
  rw [nnNorm_eq_zero] at h
  have h1 : e.symm (e e₀) = 0 := by
    change (e.symm : E2 →L[ℝ] E2) (e e₀) = 0
    rw [h]; rfl
  rw [ContinuousLinearEquiv.symm_apply_apply] at h1
  have : (e₀ : E2) 0 = 0 := by rw [h1]; rfl
  simp [e₀] at this

/-- The injectivity margin. -/
def margin (B : E2 →L[ℝ] E2) : ℝ≥0 :=
  if h : B.det ≠ 0 then
    (‖((B.toContinuousLinearEquivOfDetNeZero h).symm : E2 →L[ℝ] E2)‖₊ + 1)⁻¹
  else 1

theorem margin_pos (B : E2 →L[ℝ] E2) : margin B ≠ 0 := by
  unfold margin
  split_ifs <;> simp

/-- The partition radius. -/
def goodR {η : ℝ} (hη : 0 < η) (A₀ : E2 →L[ℝ] Fn) : ℝ≥0 :=
  min ⟨goodρ hη A₀ / 2, by linarith [goodρ_pos hη A₀]⟩ (margin ((goodP hη A₀).comp A₀))

theorem goodR_pos {η : ℝ} (hη : 0 < η) (A₀ : E2 →L[ℝ] Fn) : goodR hη A₀ ≠ 0 := by
  unfold goodR
  refine (lt_min ?_ (pos_iff_ne_zero.2 (margin_pos _))).ne'
  change (0 : ℝ) < goodρ hη A₀ / 2
  linarith [goodρ_pos hη A₀]

theorem goodR_lt_ρ {η : ℝ} (hη : 0 < η) (A₀ : E2 →L[ℝ] Fn) :
    (goodR hη A₀ : ℝ) < goodρ hη A₀ := by
  have : (goodR hη A₀ : ℝ) ≤ goodρ hη A₀ / 2 := by
    unfold goodR
    exact min_le_left (α := ℝ≥0) _ _
  linarith [goodρ_pos hη A₀]

/-- **One piece.** -/
theorem piece_bound {f : E2 → Fn} {u : Set E2} (hu : MeasurableSet u)
    {f' : E2 → E2 →L[ℝ] Fn} (hf' : ∀ x ∈ u, HasFDerivWithinAt f (f' x) u x)
    {η : ℝ} (hη : 0 < η) {A₀ : E2 →L[ℝ] Fn}
    (happ : ApproximatesLinearOn f A₀ u (goodR hη A₀)) :
    ENNReal.ofReal (4 / Real.pi) * ∫⁻ x in u, ENNReal.ofReal (gramDens 0 (f' x) - 2 * η) ≤
      μH[2] (f '' u) := by
  set P := goodP hη A₀
  have hclose := norm_fderiv_sub_le_of_approx volume happ hu f' hf'
  have hgood : ∀ᵐ x ∂(volume.restrict u),
      gramDens 0 (f' x) - η ≤ |(P.comp (f' x)).det| ∧
        gramDens 0 (f' x) ≤ gramDens 0 A₀ + η := by
    filter_upwards [hclose] with x hx
    refine goodρ_spec hη A₀ _ ?_
    rw [dist_eq_norm]
    have : ‖f' x - A₀‖ ≤ goodR hη A₀ := by exact_mod_cast hx
    linarith [goodR_lt_ρ hη A₀]
  by_cases hdet : (P.comp A₀).det ≠ 0
  · set e := (P.comp A₀).toContinuousLinearEquivOfDetNeZero hdet
    have hPl : LipschitzWith 1 P := lipschitzWith_of_norm_le (goodP_spec hη A₀).1
    have hg : ∀ x ∈ u, HasFDerivWithinAt (P ∘ f) (P.comp (f' x)) u x :=
      fun x hx => P.hasFDerivAt.comp_hasFDerivWithinAt x (hf' x hx)
    have happ' : ApproximatesLinearOn (P ∘ f) (e : E2 →L[ℝ] E2) u (goodR hη A₀) := by
      intro x hx y hy
      have h1 := happ x hx y hy
      have h2 := (goodP_spec hη A₀).1 (f x - f y - A₀ (x - y))
      have : (e : E2 →L[ℝ] E2) (x - y) = P (A₀ (x - y)) := rfl
      simp only [Function.comp_apply, this, ← map_sub]
      exact h2.trans h1
    have hlt : goodR hη A₀ < ‖((e.symm : E2 ≃L[ℝ] E2) : E2 →L[ℝ] E2)‖₊⁻¹ := by
      have hm : goodR hη A₀ ≤ (‖(e.symm : E2 →L[ℝ] E2)‖₊ + 1)⁻¹ := by
        have : margin (P.comp A₀) = (‖(e.symm : E2 →L[ℝ] E2)‖₊ + 1)⁻¹ := by
          simp [margin, hdet, e]
        rw [← this]
        exact min_le_right _ _
      refine hm.trans_lt ?_
      have hne := nnnorm_symm_ne_zero e
      exact ENNReal.coe_lt_coe.1 (by
        rw [ENNReal.coe_inv (by simp), ENNReal.coe_inv hne]
        exact ENNReal.inv_lt_inv.2 (by
          rw [ENNReal.coe_add]
          exact ENNReal.lt_add_right (by simp) one_ne_zero))
    have hinj : InjOn (P ∘ f) u := happ'.injOn (Or.inr hlt)
    refine le_trans ?_ (four_div_pi_lintegral_le_hausdorff_image hPl hu hg hinj)
    refine mul_le_mul' le_rfl (lintegral_mono_ae ?_)
    filter_upwards [hgood] with x hx
    exact ENNReal.ofReal_le_ofReal (by linarith [hx.1])
  · rw [ne_eq, not_not] at hdet
    have h0 := (goodρ_spec hη A₀ A₀ (by simpa using goodρ_pos hη A₀)).1
    rw [hdet, abs_zero] at h0
    have hzero : ∫⁻ x in u, ENNReal.ofReal (gramDens 0 (f' x) - 2 * η) = 0 := by
      refine (setLIntegral_congr_fun_ae hu ?_).trans (lintegral_zero)
      filter_upwards [ae_restrict_iff' hu |>.1 hgood] with x hx hxu
      exact ENNReal.ofReal_eq_zero.2 (by linarith [(hx hxu).2])
    rw [hzero, mul_zero]
    exact bot_le

end Piece


section Sum

variable {N : ℕ}

local notation "Fn" => EuclideanSpace ℝ (Fin N)

/-- **Summation over a partition.** -/
theorem exists_partition_bound {f : E2 → Fn} {s : Set E2} (hs : MeasurableSet s)
    {f' : E2 → E2 →L[ℝ] Fn} (hf' : ∀ x ∈ s, HasFDerivWithinAt f (f' x) s x)
    {η : ℝ} (hη : 0 < η) :
    ∃ t : ℕ → Set E2, Pairwise (Disjoint on t) ∧ (∀ n, MeasurableSet (t n)) ∧
      ENNReal.ofReal (4 / Real.pi) * ∫⁻ x in s, ENNReal.ofReal (gramDens 0 (f' x) - 2 * η) ≤
        ∑' n, μH[2] (f '' (s ∩ t n)) := by
  obtain ⟨t, A, htd, htm, hst, happ, -⟩ :=
    exists_partition_approximatesLinearOn_of_hasFDerivWithinAt f s f' hf' (goodR hη)
      (goodR_pos hη)
  refine ⟨t, htd, htm, ?_⟩
  have hsU : s = ⋃ n, s ∩ t n := by
    rw [← inter_iUnion]; exact (inter_eq_left.2 hst).symm
  have hdisj : Pairwise (Disjoint on fun n => s ∩ t n) := fun i j hij =>
    ((htd hij).mono inter_subset_right inter_subset_right)
  rw [hsU, lintegral_iUnion (fun n => hs.inter (htm n)) hdisj, ← ENNReal.tsum_mul_left,
    ← hsU]
  refine tsum_le_tsum fun n => ?_
  exact piece_bound (hs.inter (htm n)) (fun x hx => (hf' x hx.1).mono inter_subset_left) hη
    (happ n)

end Sum

section Final

variable {M : Type*} [MetricSpace M] [MeasurableSpace M] [BorelSpace M] {N : ℕ}

/-- `η`-version on `M`, for an injective continuous parametrization. -/
theorem area_bound_eta {param : E2 → M} (hpc : Continuous param) {dom : Set E2}
    (hinj : InjOn param dom) {emb : M → EuclideanSpace ℝ (Fin N)} (he : LipschitzWith 1 emb)
    {s : Set E2} (hs : MeasurableSet s) (hsd : s ⊆ dom)
    {f' : E2 → E2 →L[ℝ] EuclideanSpace ℝ (Fin N)}
    (hf' : ∀ x ∈ s, HasFDerivWithinAt (emb ∘ param) (f' x) s x) {η : ℝ} (hη : 0 < η) :
    ENNReal.ofReal (4 / Real.pi) * ∫⁻ x in s, ENNReal.ofReal (gramDens 0 (f' x) - 2 * η) ≤
      μH[2] (univ : Set M) := by
  obtain ⟨t, htd, htm, hb⟩ := exists_partition_bound hs hf' hη
  refine hb.trans ?_
  have hpiece : ∀ n, μH[2] ((emb ∘ param) '' (s ∩ t n)) ≤ μH[2] (param '' (s ∩ t n)) := by
    intro n
    rw [image_comp]
    simpa using he.hausdorffMeasure_image_le (d := 2) (by norm_num) (param '' (s ∩ t n))
  refine (tsum_le_tsum hpiece).trans ?_
  have hmeas : ∀ n, MeasurableSet (param '' (s ∩ t n)) := fun n =>
    (hs.inter (htm n)).image_of_continuousOn_injOn hpc.continuousOn
      (hinj.mono (inter_subset_left.trans hsd))
  have hdisj : Pairwise (Disjoint on fun n => param '' (s ∩ t n)) := by
    intro i j hij
    have hi : s ∩ t i ⊆ dom := inter_subset_left.trans hsd
    have hj : s ∩ t j ⊆ dom := inter_subset_left.trans hsd
    have hd : Disjoint (s ∩ t i) (s ∩ t j) :=
      (htd hij).mono inter_subset_right inter_subset_right
    change Disjoint (param '' (s ∩ t i)) (param '' (s ∩ t j))
    rw [disjoint_iff_inter_eq_empty, ← hinj.image_inter hi hj, hd.inter_eq, image_empty]
  rw [← measure_iUnion hdisj hmeas]
  exact measure_mono (subset_univ _)

theorem gramDens_zero_le_one (A : E2 →L[ℝ] EuclideanSpace ℝ (Fin N)) :
    gramDens 0 A ≤ gramDens 1 A := by
  unfold gramDens
  refine Real.sqrt_le_sqrt ?_
  unfold gramD gramP gramR
  nlinarith [sq_nonneg ‖A e₀‖, sq_nonneg ‖A e₁‖]

omit [MetricSpace M] [MeasurableSpace M] [BorelSpace M] in
theorem measurable_gramDens_fderiv (f : E2 → EuclideanSpace ℝ (Fin N)) (δ : ℝ) :
    Measurable fun x => gramDens δ (fderiv ℝ f x) :=
  (continuous_gramDens δ).measurable.comp (measurable_fderiv ℝ f)

/-- **Lower area formula for injective embedded parametrizations.** This discharges the `area`
hypothesis of `embedded_hausdorff_bound` when `param` is injective on `dom`. -/
theorem embedded_area_formula {param : E2 → M} {lip : ℝ≥0} (hp : LipschitzWith lip param)
    {dom : Set E2} (hdm : MeasurableSet dom) (hdom : volume dom ≠ ⊤) (hinj : InjOn param dom)
    {emb : M → EuclideanSpace ℝ (Fin N)} (he : LipschitzWith 1 emb) :
    ENNReal.ofReal (4 / Real.pi * ∫ x in dom, gramDens 0 (fderiv ℝ (emb ∘ param) x)) ≤
      μH[2] (univ : Set M) := by
  set f := emb ∘ param
  set g : E2 → ℝ := fun x => gramDens 0 (fderiv ℝ f x)
  set s := dom ∩ {x | DifferentiableAt ℝ f x}
  have hsm : MeasurableSet s := hdm.inter (measurableSet_of_differentiableAt ℝ f)
  have hf' : ∀ x ∈ s, HasFDerivWithinAt f (fderiv ℝ f x) s x :=
    fun x hx => hx.2.hasFDerivAt.hasFDerivWithinAt
  have hfl : LipschitzWith (1 * lip) f := he.comp hp
  have hsd : s =ᵐ[volume] dom := by
    have h1 : s ≤ᵐ[volume] dom := Eventually.of_forall fun x (hx : x ∈ s) => hx.1
    refine h1.antisymm ?_
    filter_upwards [hfl.ae_differentiableAt] with x hx hxd
    exact ⟨hxd, hx⟩
  -- the η-bounds
  have heta : ∀ n : ℕ, ENNReal.ofReal (4 / Real.pi) *
      ∫⁻ x in s, ENNReal.ofReal (g x - 2 * (1 / ((n : ℝ) + 1))) ≤ μH[2] (univ : Set M) :=
    fun n => area_bound_eta hp.continuous hinj he hsm inter_subset_left hf' (by positivity)
  -- monotone convergence
  have hmono : Monotone fun (n : ℕ) (x : E2) =>
      ENNReal.ofReal (g x - 2 * (1 / ((n : ℝ) + 1))) := by
    intro m n hmn x
    refine ENNReal.ofReal_le_ofReal ?_
    have : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
    linarith
  have hmeas : ∀ n : ℕ, Measurable fun x => ENNReal.ofReal (g x - 2 * (1 / ((n : ℝ) + 1))) :=
    fun n => ENNReal.measurable_ofReal.comp
      ((measurable_gramDens_fderiv f 0).sub_const _)
  have hsup : ∀ x, ⨆ n : ℕ, ENNReal.ofReal (g x - 2 * (1 / ((n : ℝ) + 1))) =
      ENNReal.ofReal (g x) := by
    intro x
    refine le_antisymm (iSup_le fun n => ENNReal.ofReal_le_ofReal (by
      have : 0 ≤ 1 / ((n : ℝ) + 1) := by positivity
      linarith)) ?_
    have ht : Tendsto (fun n : ℕ => ENNReal.ofReal (g x - 2 * (1 / ((n : ℝ) + 1)))) atTop
        (𝓝 (ENNReal.ofReal (g x))) := by
      have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul 2).const_sub (g x)
      simp only [mul_zero, sub_zero] at h1
      exact (ENNReal.continuous_ofReal.tendsto _).comp h1
    exact le_of_tendsto' ht fun n => le_iSup (fun n : ℕ =>
      ENNReal.ofReal (g x - 2 * (1 / ((n : ℝ) + 1)))) n
  have hlim : ENNReal.ofReal (4 / Real.pi) * ∫⁻ x in s, ENNReal.ofReal (g x) ≤
      μH[2] (univ : Set M) := by
    have := lintegral_iSup (μ := volume.restrict s) hmeas hmono
    simp only [hsup] at this
    rw [this, ENNReal.mul_iSup]
    exact iSup_le heta
  -- convert the Bochner integral
  have hbound : ∀ x, ‖g x‖ ≤ ((1 * lip : ℝ≥0) : ℝ) ^ 2 + 1 := by
    intro x
    rw [Real.norm_eq_abs, abs_of_nonneg (gramDens_nonneg _ _)]
    refine (gramDens_zero_le_one _).trans ((gramDens_le one_pos _).trans ?_)
    gcongr
    exact norm_fderiv_le_of_lipschitz ℝ hfl
  have hint : IntegrableOn g dom := Measure.integrableOn_of_bounded hdom
    (measurable_gramDens_fderiv f 0).aestronglyMeasurable (Eventually.of_forall hbound)
  rw [ENNReal.ofReal_mul (by positivity), ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun x => gramDens_nonneg _ _), ← setLIntegral_congr hsd]
  exact hlim

end Final

end FourierJordan
