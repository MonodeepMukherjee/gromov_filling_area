/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.NearlyLinearN

/-!
# Weighted projection families for Lipschitz images

This module generalizes `NearlyLinearN` from coordinate-pair projections to an arbitrary finite
family of linear projections `P k : ℓ^∞_n → ℝ²` with weights `w k ≥ 0`. Write

`projW X = Σ_k w_k λ(P_k X)`,  `wS A = Σ_k w_k |det (P_k ∘ A)|`.

The only per-plane input is a hypothesis `PlaneBound P w κ`: for every linear
`A : ℝ² → ℓ^∞_n` and every `B` on which `A` has oscillation at most `d`,
`wS A · λ(B) ≤ κ d²`. From it the nearly-linear-pieces argument gives

* `projW_image_le`: **for `g : ℝ² → ℓ^∞_n` Lipschitz and compact `K`,
  `Σ_k w_k λ(P_k (g K)) ≤ κ · μH[2](g K)`.**

This is step (b) of the two-orbit projection dual: `StripSectionArea.hN_mul_volume_le`
supplies `PlaneBound` with `κ = 1` for the nine tilted directions of `ℓ^∞_3`.
-/

open MeasureTheory Set NearlyLinearN
open scoped NNReal ENNReal Topology

@[expose] public section

noncomputable section

namespace WeightedProjection

variable {n : ℕ} {ι : Type*} [Fintype ι]
  (P : ι → (Fin n → ℝ) →L[ℝ] (Fin 2 → ℝ)) (w : ι → ℝ≥0)

/-! ### The weighted projection functional -/

/-- `Σ_k w_k λ(P_k X)`. -/
def projW (X : Set (Fin n → ℝ)) : ℝ≥0∞ :=
  ∑ k, (w k : ℝ≥0∞) * volume (P k '' X)

theorem projW_empty : projW P w ∅ = 0 := by simp [projW]

theorem projW_mono {X Y : Set (Fin n → ℝ)} (h : X ⊆ Y) : projW P w X ≤ projW P w Y :=
  Finset.sum_le_sum fun _ _ => by gcongr

theorem projW_union_le (X Y : Set (Fin n → ℝ)) :
    projW P w (X ∪ Y) ≤ projW P w X + projW P w Y := by
  rw [projW, projW, projW, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [← mul_add, image_union]
  gcongr
  exact measure_union_le _ _

theorem projW_iUnion_le (X : ℕ → Set (Fin n → ℝ)) :
    projW P w (⋃ m, X m) ≤ ∑' m, projW P w (X m) := by
  calc projW P w (⋃ m, X m)
      ≤ ∑ k, ∑' m, (w k : ℝ≥0∞) * volume (P k '' X m) := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [ENNReal.tsum_mul_left, image_iUnion]
        gcongr
        exact measure_iUnion_le _
    _ = ∑' m, projW P w (X m) := by
        simp only [projW]
        rw [Summable.tsum_finsetSum fun k _ => CompleteLattice.summable]

/-! ### Weighted determinant sums -/

/-- `det (P_k ∘ A)`. -/
def wdet (A : (Fin 2 → ℝ) →L[ℝ] (Fin n → ℝ)) (k : ι) : ℝ := ((P k).comp A).det

/-- `wS A = Σ_k w_k |det (P_k ∘ A)|`. -/
def wS (A : (Fin 2 → ℝ) →L[ℝ] (Fin n → ℝ)) : ℝ := ∑ k, (w k : ℝ) * |wdet P A k|

theorem wS_nonneg (A : (Fin 2 → ℝ) →L[ℝ] (Fin n → ℝ)) : 0 ≤ wS P w A :=
  Finset.sum_nonneg fun _ _ => by positivity

/-- The per-plane bound with constant `κ`. -/
def PlaneBound (κ : ℝ) : Prop :=
  ∀ (A : (Fin 2 → ℝ) →L[ℝ] (Fin n → ℝ)) (B : Set (Fin 2 → ℝ)) (d : ℝ), 0 ≤ d →
    (∀ u ∈ B, ∀ v ∈ B, ‖A u - A v‖ ≤ d) →
    ENNReal.ofReal (wS P w A) * volume B ≤ ENNReal.ofReal (κ * d ^ 2)

/-- `Σ_k w_k + 1`. -/
def bigW : ℝ := ∑ k, (w k : ℝ) + 1

theorem bigW_pos : 0 < bigW w := by
  unfold bigW
  have : 0 ≤ ∑ k, (w k : ℝ) := Finset.sum_nonneg fun _ _ => NNReal.coe_nonneg _
  linarith

/-- The additive slack in the area expansion of each projection. -/
def slack (η : ℝ) (A : (Fin 2 → ℝ) →L[ℝ] (Fin n → ℝ)) : ℝ :=
  η * wS P w A / bigW w + η ^ 2

theorem slack_nonneg {η : ℝ} (hη : 0 ≤ η) (A : (Fin 2 → ℝ) →L[ℝ] (Fin n → ℝ)) :
    0 ≤ slack P w η A := by
  have := wS_nonneg P w A
  have := bigW_pos w
  unfold slack
  positivity

theorem slack_pos {η : ℝ} (hη : 0 < η) (A : (Fin 2 → ℝ) →L[ℝ] (Fin n → ℝ)) :
    0 < slack P w η A := by
  have := wS_nonneg P w A
  have := bigW_pos w
  unfold slack
  positivity

theorem weight_mul_slack_le {η : ℝ} (hη : 0 ≤ η) (A : (Fin 2 → ℝ) →L[ℝ] (Fin n → ℝ)) :
    (∑ k, (w k : ℝ)) * slack P w η A ≤ η * wS P w A + bigW w * η ^ 2 := by
  have hs := slack_nonneg P w hη A
  have h1 : (∑ k, (w k : ℝ)) * slack P w η A ≤ bigW w * slack P w η A := by
    gcongr
    unfold bigW
    linarith
  refine h1.trans (le_of_eq ?_)
  unfold slack
  field_simp [(bigW_pos w).ne']

/-! ### Good scales -/

/-- A scale `δ` is good for `A` at tolerance `η`. -/
def GoodScale (η : ℝ) (A : (Fin 2 → ℝ) →L[ℝ] (Fin n → ℝ)) (δ : ℝ≥0) : Prop :=
  (∀ k, NearlyLinear.Expands ((P k).comp A) (|wdet P A k| + slack P w η A)
      ((‖P k‖₊ + 1) * δ)) ∧
    (η < wS P w A → ∀ u, (δ : ℝ) * ‖u‖ ≤ η * ‖A u‖)

variable {P w} {g : (Fin 2 → ℝ) → Fin n → ℝ} {A : (Fin 2 → ℝ) →L[ℝ] (Fin n → ℝ)}
  {B : Set (Fin 2 → ℝ)} {δ : ℝ≥0} {η : ℝ}

omit [Fintype ι] in
theorem approximatesLinearOn_proj (h : ApproximatesLinearOn g A B δ) (k : ι) :
    ApproximatesLinearOn (P k ∘ g) ((P k).comp A) B ((‖P k‖₊ + 1) * δ) := by
  intro x hx y hy
  have e : (P k ∘ g) x - (P k ∘ g) y - ((P k).comp A) (x - y) =
      P k (g x - g y - A (x - y)) := by
    simp only [Function.comp_apply, ContinuousLinearMap.comp_apply, map_sub]
  rw [e]
  have h1 := h x hx y hy
  have hn : 0 ≤ ‖P k‖ := norm_nonneg _
  calc ‖P k (g x - g y - A (x - y))‖ ≤ ‖P k‖ * ‖g x - g y - A (x - y)‖ :=
        (P k).le_opNorm _
    _ ≤ ‖P k‖ * ((δ : ℝ) * ‖x - y‖) := by gcongr
    _ ≤ (‖P k‖ + 1) * ((δ : ℝ) * ‖x - y‖) :=
        mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg δ.2 (norm_nonneg _))
    _ = (((‖P k‖₊ + 1) * δ : ℝ≥0) : ℝ) * ‖x - y‖ := by
        push_cast
        ring

/-- On a piece, `projW (g B) ≤ (wS + η wS + W η²) λ(B)`. -/
theorem projW_le_of_good (hgood : GoodScale P w η A δ) (h : ApproximatesLinearOn g A B δ)
    (hη : 0 ≤ η) :
    projW P w (g '' B) ≤
      ENNReal.ofReal (wS P w A + η * wS P w A + bigW w * η ^ 2) * volume B := by
  have hs := slack_nonneg P w hη A
  calc projW P w (g '' B)
      ≤ ∑ k, ENNReal.ofReal ((w k : ℝ) * (|wdet P A k| + slack P w η A)) * volume B := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [ENNReal.ofReal_mul NNReal.zero_le_coe, ENNReal.ofReal_coe_nnreal, mul_assoc,
          image_image]
        gcongr
        exact hgood.1 k B _ (approximatesLinearOn_proj h k)
    _ = ENNReal.ofReal (∑ k, (w k : ℝ) * (|wdet P A k| + slack P w η A)) * volume B := by
        rw [ENNReal.ofReal_sum_of_nonneg (fun k _ => by positivity), Finset.sum_mul]
    _ ≤ ENNReal.ofReal (wS P w A + η * wS P w A + bigW w * η ^ 2) * volume B := by
        gcongr
        have e : ∑ k, (w k : ℝ) * (|wdet P A k| + slack P w η A) =
            wS P w A + (∑ k, (w k : ℝ)) * slack P w η A := by
          simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, wS]
        rw [e]
        linarith [weight_mul_slack_le P w hη A, mul_nonneg hη (wS_nonneg P w A)]

/-- **Degenerate pieces.** If `wS A ≤ η ≤ 1`, `projW (g B) ≤ (W + 2) η λ(B)`. -/
theorem projW_le_deg (hgood : GoodScale P w η A δ) (h : ApproximatesLinearOn g A B δ)
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hS : wS P w A ≤ η) :
    projW P w (g '' B) ≤ ENNReal.ofReal ((bigW w + 2) * η) * volume B := by
  refine (projW_le_of_good hgood h hη0).trans ?_
  gcongr
  have := wS_nonneg P w A
  have := bigW_pos w
  nlinarith [mul_le_mul_of_nonneg_left hη1 (mul_nonneg (bigW_pos w).le hη0)]

theorem wS_mul_volume_le {κ : ℝ} (hP : PlaneBound P w κ)
    (hc : ∀ u, (δ : ℝ) * ‖u‖ ≤ η * ‖A u‖) (hη : η < 1)
    (h : ApproximatesLinearOn g A B δ) {d : ℝ} (hd : 0 ≤ d)
    (hB : ∀ x ∈ B, ∀ y ∈ B, dist (g x) (g y) ≤ d) :
    ENNReal.ofReal (wS P w A) * volume B ≤ ENNReal.ofReal (κ * (d / (1 - η)) ^ 2) := by
  have hη' : 0 < 1 - η := by linarith
  refine hP A B _ (div_nonneg hd hη'.le) fun u hu v hv => ?_
  rw [← map_sub, le_div_iff₀ hη']
  have h1 := one_sub_mul_norm_le hc h hu hv
  have h2 := hB u hu v hv
  rw [dist_eq_norm] at h2
  nlinarith

/-- The nondegenerate constant `κ (1 + (2W + 6)η)`. -/
def cst (w : ι → ℝ≥0) (κ η : ℝ) : ℝ := κ * (1 + (2 * (bigW w + 1) + 4) * η)

/-- **Nondegenerate pieces.** -/
theorem projW_le_nondeg {κ : ℝ} (hκ : 0 ≤ κ) (hP : PlaneBound P w κ)
    (hgood : GoodScale P w η A δ) (h : ApproximatesLinearOn g A B δ)
    (hη0 : 0 < η) (hη1 : η ≤ 1 / 4) (hS : η < wS P w A) {d : ℝ} (hd : 0 ≤ d)
    (hB : ∀ x ∈ B, ∀ y ∈ B, dist (g x) (g y) ≤ d) :
    projW P w (g '' B) ≤ ENNReal.ofReal (cst w κ η * d ^ 2) := by
  have hc := hgood.2 hS
  have hS0 := wS_nonneg P w A
  have hN := bigW_pos w
  calc projW P w (g '' B)
      ≤ ENNReal.ofReal (wS P w A + η * wS P w A + bigW w * η ^ 2) * volume B :=
        projW_le_of_good hgood h hη0.le
    _ ≤ ENNReal.ofReal (1 + (bigW w + 1) * η) *
          (ENNReal.ofReal (wS P w A) * volume B) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        gcongr
        nlinarith [mul_lt_mul_of_pos_left hS (mul_pos hN hη0)]
    _ ≤ ENNReal.ofReal (1 + (bigW w + 1) * η) *
          ENNReal.ofReal (κ * (d / (1 - η)) ^ 2) := by
        gcongr
        exact wS_mul_volume_le hP hc (by linarith) h hd hB
    _ ≤ ENNReal.ofReal (cst w κ η * d ^ 2) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have := const_le (a := bigW w + 1) (c := κ) (d := d) (by linarith) hκ hη0.le hη1
        unfold cst
        linarith

/-! ### Good scales exist and pieces -/

theorem exists_wdet_ne_zero (hη : 0 ≤ η) (hS : η < wS P w A) : ∃ k, wdet P A k ≠ 0 := by
  by_contra! h
  have : wS P w A = 0 := by simp [wS, h]
  linarith

theorem exists_conorm (hη : 0 ≤ η) (hS : η < wS P w A) :
    ∃ c : ℝ, 0 < c ∧ ∀ u, c * ‖u‖ ≤ ‖A u‖ := by
  obtain ⟨k, hk⟩ := exists_wdet_ne_zero hη hS
  have hu : IsUnit (((P k).comp A : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)) :
      (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) :=
    (LinearMap.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hk)
  have hinj := ((Module.End.isUnit_iff _).1 hu).1
  have hker : LinearMap.ker (A : (Fin 2 → ℝ) →ₗ[ℝ] (Fin n → ℝ)) = ⊥ := by
    refine LinearMap.ker_eq_bot'.2 fun u hu0 => hinj ?_
    change P k (A u) = P k (A 0)
    simp [show A u = 0 from hu0]
  obtain ⟨K, hK0, hK⟩ := LinearMap.exists_antilipschitzWith _ hker
  refine ⟨(K : ℝ)⁻¹, inv_pos.2 hK0, fun u => ?_⟩
  have h := ContinuousLinearMap.bound_of_antilipschitz A hK u
  have hK0' : (0 : ℝ) < K := hK0
  rw [inv_mul_le_iff₀ hK0']
  exact h

theorem tendsto_mul_nhdsGT (c : ℝ≥0) (hc : 0 < c) :
    Filter.Tendsto (fun δ : ℝ≥0 => c * δ) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · have : Filter.Tendsto (fun δ : ℝ≥0 => c * δ) (𝓝 0) (𝓝 (c * 0)) :=
      tendsto_const_nhds.mul Filter.tendsto_id
    rw [mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with δ hδ
    exact mul_pos hc hδ

variable (P w) in
theorem eventually_expands (A : (Fin 2 → ℝ) →L[ℝ] (Fin n → ℝ)) (hη : 0 < η) (k : ι) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ≥0), NearlyLinear.Expands ((P k).comp A)
      (|wdet P A k| + slack P w η A) ((‖P k‖₊ + 1) * δ) := by
  have hs := slack_pos P w hη A
  have hm : ENNReal.ofReal |((P k).comp A).det| <
      ((|wdet P A k| + slack P w η A).toNNReal : ENNReal) := by
    change ENNReal.ofReal _ < ENNReal.ofReal _
    rw [ENNReal.ofReal_lt_ofReal_iff (by positivity)]
    unfold wdet
    linarith
  have hE := addHaar_image_le_mul_of_det_lt volume _ hm
  filter_upwards [(tendsto_mul_nhdsGT (‖P k‖₊ + 1) (by positivity)).eventually hE]
    with δ hδ s f hf
  exact hδ s f hf

variable (P w) in
theorem eventually_conorm (A : (Fin 2 → ℝ) →L[ℝ] (Fin n → ℝ)) (hη : 0 < η) :
    ∀ᶠ δ : ℝ≥0 in 𝓝[>] 0, η < wS P w A → ∀ u, (δ : ℝ) * ‖u‖ ≤ η * ‖A u‖ := by
  by_cases hS : η < wS P w A
  · obtain ⟨c, hc, hcA⟩ := exists_conorm hη.le hS
    have hpos : (0 : ℝ≥0) < (η * c).toNNReal := Real.toNNReal_pos.2 (by positivity)
    have hev : ∀ᶠ δ : ℝ≥0 in 𝓝[>] 0, δ < (η * c).toNNReal :=
      nhdsWithin_le_nhds (Iio_mem_nhds hpos)
    filter_upwards [hev] with δ hδ _ u
    have hδ' : (δ : ℝ) < η * c := Real.lt_toNNReal_iff_coe_lt.1 hδ
    calc (δ : ℝ) * ‖u‖ ≤ η * c * ‖u‖ := by gcongr
      _ = η * (c * ‖u‖) := by ring
      _ ≤ η * ‖A u‖ := by gcongr; exact hcA u
  · exact Filter.Eventually.of_forall fun _ h => absurd h hS

variable (P w) in
theorem exists_goodScale (A : (Fin 2 → ℝ) →L[ℝ] (Fin n → ℝ)) (hη : 0 < η) :
    ∃ δ : ℝ≥0, 0 < δ ∧ GoodScale P w η A δ := by
  have h := ((Filter.eventually_all.2 (eventually_expands P w A hη)).and
    (eventually_conorm P w A hη)).and
    (self_mem_nhdsWithin : ∀ᶠ δ in 𝓝[>] (0 : ℝ≥0), δ ∈ Ioi 0)
  obtain ⟨δ, ⟨h1, h2⟩, h3⟩ := h.exists
  exact ⟨δ, h3, h1, h2⟩

variable (P w) in
/-- The chosen good scale. -/
def goodScale (hη : 0 < η) (A : (Fin 2 → ℝ) →L[ℝ] (Fin n → ℝ)) : ℝ≥0 :=
  (exists_goodScale P w A hη).choose

theorem goodScale_pos (hη : 0 < η) (A : (Fin 2 → ℝ) →L[ℝ] (Fin n → ℝ)) :
    0 < goodScale P w hη A :=
  (exists_goodScale P w A hη).choose_spec.1

theorem goodScale_spec (hη : 0 < η) (A : (Fin 2 → ℝ) →L[ℝ] (Fin n → ℝ)) :
    GoodScale P w η A (goodScale P w hη A) :=
  (exists_goodScale P w A hη).choose_spec.2

variable (P w) in
/-- **Nearly linear pieces.** -/
theorem exists_pieces {C : ℝ≥0} (hg : LipschitzWith C g)
    {K : Set (Fin 2 → ℝ)} (hK : IsCompact K) (hη : 0 < η) :
    ∃ (Q : ℕ → Set (Fin 2 → ℝ)) (A : ℕ → (Fin 2 → ℝ) →L[ℝ] (Fin n → ℝ)) (δ : ℕ → ℝ≥0),
      Pairwise (Function.onFun Disjoint Q) ∧ (∀ m, MeasurableSet (Q m)) ∧ (∀ m, Q m ⊆ K) ∧
      volume (K \ ⋃ m, Q m) = 0 ∧ (∀ m, 0 < δ m) ∧ (∀ m, GoodScale P w η (A m) (δ m)) ∧
      ∀ m, ApproximatesLinearOn g (A m) (Q m) (δ m) := by
  set s := K ∩ {x | DifferentiableAt ℝ g x} with hs_def
  have hs : MeasurableSet s :=
    hK.isClosed.measurableSet.inter (measurableSet_of_differentiableAt ℝ g)
  have hf' : ∀ x ∈ s, HasFDerivWithinAt g (fderiv ℝ g x) s x :=
    fun x hx => hx.2.hasFDerivAt.hasFDerivWithinAt
  obtain ⟨t, A, ht_disj, ht_meas, hst, happrox, -⟩ :=
    exists_partition_approximatesLinearOn_of_hasFDerivWithinAt g s (fderiv ℝ g) hf'
      (goodScale P w hη) fun A => (goodScale_pos hη A).ne'
  refine ⟨fun m => s ∩ t m, A, fun m => goodScale P w hη (A m), ?_,
    fun m => hs.inter (ht_meas m), fun m x hx => hx.1.1, ?_, fun m => goodScale_pos hη _,
    fun m => goodScale_spec hη _, happrox⟩
  · intro a b hab
    exact (ht_disj hab).mono inter_subset_right inter_subset_right
  · have hnull : volume {x | ¬DifferentiableAt ℝ g x} = 0 :=
      ae_iff.1 hg.ae_differentiableAt
    refine measure_mono_null (fun x hx => ?_) hnull
    intro hd
    obtain ⟨m, hm⟩ := mem_iUnion.1 (hst ⟨hx.1, hd⟩)
    exact hx.2 (mem_iUnion.2 ⟨m, ⟨hx.1, hd⟩, hm⟩)

/-! ### Cover argument -/

variable {Q : Set (Fin 2 → ℝ)} {κ : ℝ}

theorem cst_pos (hκ : 0 < κ) (hη : 0 ≤ η) : 0 < cst w κ η := by
  have := bigW_pos w
  unfold cst
  positivity

theorem projW_image_le_ediam (hκ : 0 < κ) (hP : PlaneBound P w κ)
    (hgood : GoodScale P w η A δ) (h : ApproximatesLinearOn g A Q δ) (hη0 : 0 < η)
    (hη1 : η ≤ 1 / 4) (hS : η < wS P w A) (E : Set (Fin n → ℝ)) :
    projW P w (g '' (Q ∩ g ⁻¹' E)) ≤
      ENNReal.ofReal (cst w κ η) * ⨆ _ : E.Nonempty, Metric.ediam E ^ (2 : ℝ) := by
  rcases (Q ∩ g ⁻¹' E).eq_empty_or_nonempty with he | ⟨x0, hx0⟩
  · rw [he, image_empty, projW_empty]
    exact zero_le
  have hE : E.Nonempty := ⟨g x0, hx0.2⟩
  rw [iSup_pos hE]
  rcases eq_or_ne (Metric.ediam E) ⊤ with htop | hne
  · rw [htop, ENNReal.top_rpow_of_pos (by norm_num),
      ENNReal.mul_top (ENNReal.ofReal_pos.2 (cst_pos hκ hη0.le)).ne']
    exact le_top
  have hB : ∀ x ∈ Q ∩ g ⁻¹' E, ∀ y ∈ Q ∩ g ⁻¹' E,
      dist (g x) (g y) ≤ (Metric.ediam E).toReal := fun x hx y hy => by
    rw [dist_edist]
    exact ENNReal.toReal_mono hne (Metric.edist_le_ediam_of_mem hx.2 hy.2)
  refine (projW_le_nondeg hκ.le hP hgood (h.mono_set inter_subset_left) hη0 hη1 hS
    ENNReal.toReal_nonneg hB).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_mul (cst_pos hκ hη0.le).le, ENNReal.ofReal_pow ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal hne, ENNReal.rpow_two]

theorem projW_le_hausdorff (hκ : 0 < κ) (hP : PlaneBound P w κ)
    (hgood : GoodScale P w η A δ) (h : ApproximatesLinearOn g A Q δ) (hη0 : 0 < η)
    (hη1 : η ≤ 1 / 4) (hS : η < wS P w A) {T : Set (Fin n → ℝ)} (hT : T ⊆ g '' Q) :
    projW P w T ≤ ENNReal.ofReal (cst w κ η) * Measure.hausdorffMeasure 2 T := by
  set c := ENNReal.ofReal (cst w κ η)
  have hc0 : c ≠ 0 := (ENNReal.ofReal_pos.2 (cst_pos hκ hη0.le)).ne'
  have hct : c ≠ ⊤ := ENNReal.ofReal_ne_top
  have key : ∀ t : ℕ → Set (Fin n → ℝ), T ⊆ ⋃ m, t m →
      projW P w T ≤ c * ∑' m, ⨆ _ : (t m).Nonempty, Metric.ediam (t m) ^ (2 : ℝ) := by
    intro t ht
    have hsub : T ⊆ ⋃ m, g '' (Q ∩ g ⁻¹' t m) := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := hT hy
      obtain ⟨m, hm⟩ := mem_iUnion.1 (ht hy)
      exact mem_iUnion.2 ⟨m, x, ⟨hx, hm⟩, rfl⟩
    calc projW P w T ≤ projW P w (⋃ m, g '' (Q ∩ g ⁻¹' t m)) := projW_mono P w hsub
      _ ≤ ∑' m, projW P w (g '' (Q ∩ g ⁻¹' t m)) := projW_iUnion_le P w _
      _ ≤ ∑' m, c * ⨆ _ : (t m).Nonempty, Metric.ediam (t m) ^ (2 : ℝ) :=
          tsum_le_tsum fun m =>
            projW_image_le_ediam hκ hP hgood h hη0 hη1 hS (t m)
      _ = _ := ENNReal.tsum_mul_left
  have : c⁻¹ * projW P w T ≤ Measure.hausdorffMeasure 2 T := by
    rw [Measure.hausdorffMeasure_apply]
    refine le_iSup₂_of_le 1 one_pos (le_iInf fun t => le_iInf fun ht => le_iInf fun _ => ?_)
    rw [ENNReal.inv_mul_le_iff hc0 hct]
    exact key t ht
  rwa [ENNReal.inv_mul_le_iff hc0 hct] at this

/-! ### Summing over pieces -/

variable (P w) in
/-- The degenerate pieces. -/
def degPart (η : ℝ) (A : ℕ → (Fin 2 → ℝ) →L[ℝ] (Fin n → ℝ)) (Q : ℕ → Set (Fin 2 → ℝ))
    (m : ℕ) : Set (Fin 2 → ℝ) :=
  if η < wS P w (A m) then ∅ else Q m

variable (P w) in
/-- The images of the nondegenerate pieces. -/
def ndegImage (g : (Fin 2 → ℝ) → Fin n → ℝ) (η : ℝ)
    (A : ℕ → (Fin 2 → ℝ) →L[ℝ] (Fin n → ℝ)) (Q : ℕ → Set (Fin 2 → ℝ)) (m : ℕ) :
    Set (Fin n → ℝ) :=
  if η < wS P w (A m) then g '' Q m else ∅

theorem degPart_subset (A : ℕ → (Fin 2 → ℝ) →L[ℝ] (Fin n → ℝ)) (Q : ℕ → Set (Fin 2 → ℝ))
    (m : ℕ) : degPart P w η A Q m ⊆ Q m := by
  unfold degPart
  split_ifs
  · exact empty_subset _
  · exact subset_rfl

theorem ndegImage_subset (A : ℕ → (Fin 2 → ℝ) →L[ℝ] (Fin n → ℝ))
    (Q : ℕ → Set (Fin 2 → ℝ)) (m : ℕ) : ndegImage P w g η A Q m ⊆ g '' Q m := by
  unfold ndegImage
  split_ifs
  · exact subset_rfl
  · exact empty_subset _

/-- **Main estimate at tolerance `η`.** -/
theorem projW_image_le_eta (hκ : 0 < κ) (hP : PlaneBound P w κ) {C : ℝ≥0}
    (hg : LipschitzWith C g) {K : Set (Fin 2 → ℝ)} (hK : IsCompact K) (hη0 : 0 < η)
    (hη1 : η ≤ 1 / 4) :
    projW P w (g '' K) ≤ ENNReal.ofReal ((bigW w + 2) * η) * volume K +
      ENNReal.ofReal (cst w κ η) * Measure.hausdorffMeasure 2 (g '' K) := by
  obtain ⟨Q, A, δ, hdisj, hmeas, hQK, hnull, hδ, hgood, happrox⟩ :=
    exists_pieces P w hg hK hη0
  have hcover : g '' K ⊆ (g '' (K \ ⋃ m, Q m) ∪ ⋃ m, g '' (degPart P w η A Q) m) ∪
      ⋃ m, disjointed (ndegImage P w g η A Q) m := by
    rintro _ ⟨x, hxK, rfl⟩
    by_cases hx : x ∈ ⋃ m, Q m
    · obtain ⟨m, hm⟩ := mem_iUnion.1 hx
      by_cases hD : η < wS P w (A m)
      · right
        rw [iUnion_disjointed]
        refine mem_iUnion.2 ⟨m, ?_⟩
        rw [ndegImage, ite_eq_left hD]
        exact mem_image_of_mem g hm
      · left
        right
        refine mem_iUnion.2 ⟨m, ?_⟩
        rw [degPart, ite_eq_right hD]
        exact mem_image_of_mem g hm
    · left
      left
      exact mem_image_of_mem g ⟨hxK, hx⟩
  have h0 : projW P w (g '' (K \ ⋃ m, Q m)) = 0 := by
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [image_image, show (fun x => P k (g x)) = P k ∘ g from rfl,
      NearlyLinear.volume_image_eq_zero ((P k).lipschitzWith.comp hg) hnull, mul_zero]
  have hdeg : ∀ m, projW P w (g '' (degPart P w η A Q) m) ≤
      ENNReal.ofReal ((bigW w + 2) * η) * volume ((degPart P w η A Q) m) := by
    intro m
    by_cases hD : η < wS P w (A m)
    · rw [degPart, ite_eq_left hD, image_empty, projW_empty]
      exact zero_le
    · rw [degPart, ite_eq_right hD]
      exact projW_le_deg (hgood m) (happrox m) hη0.le (by linarith) (not_lt.1 hD)
  have hQd_meas : ∀ m, MeasurableSet ((degPart P w η A Q) m) := by
    intro m
    unfold degPart
    split_ifs
    · exact MeasurableSet.empty
    · exact hmeas m
  have hQd_disj : Pairwise (Function.onFun Disjoint (degPart P w η A Q)) := fun a b hab =>
    (hdisj hab).mono (degPart_subset A Q a) (degPart_subset A Q b)
  have hdeg_sum : ∑' m, projW P w (g '' (degPart P w η A Q) m) ≤
      ENNReal.ofReal ((bigW w + 2) * η) * volume K := by
    calc ∑' m, projW P w (g '' (degPart P w η A Q) m)
        ≤ ∑' m, ENNReal.ofReal ((bigW w + 2) * η) * volume ((degPart P w η A Q) m) :=
          tsum_le_tsum hdeg
      _ = ENNReal.ofReal ((bigW w + 2) * η) * volume (⋃ m, (degPart P w η A Q) m) := by
          rw [ENNReal.tsum_mul_left, measure_iUnion hQd_disj hQd_meas]
      _ ≤ ENNReal.ofReal ((bigW w + 2) * η) * volume K := by
          gcongr
          exact iUnion_subset fun m => (degPart_subset A Q m).trans (hQK m)
  have hU_meas : ∀ m, MeasurableSet ((ndegImage P w g η A Q) m) := by
    intro m
    by_cases hD : η < wS P w (A m)
    · rw [ndegImage, ite_eq_left hD]
      exact (hmeas m).image_of_continuousOn_injOn hg.continuous.continuousOn
        (injOn_of_goodScale (hδ m) (by linarith) ((hgood m).2 hD) (happrox m))
    · rw [ndegImage, ite_eq_right hD]
      exact MeasurableSet.empty
  have hW : ∀ m, projW P w (disjointed (ndegImage P w g η A Q) m) ≤
      ENNReal.ofReal (cst w κ η) *
        Measure.hausdorffMeasure 2 (disjointed (ndegImage P w g η A Q) m) := by
    intro m
    by_cases hD : η < wS P w (A m)
    · refine projW_le_hausdorff hκ hP (hgood m) (happrox m) hη0 hη1 hD ?_
      exact (disjointed_subset (ndegImage P w g η A Q) m).trans (ndegImage_subset A Q m)
    · have he : disjointed (ndegImage P w g η A Q) m = ∅ := by
        refine subset_empty_iff.1 ((disjointed_subset (ndegImage P w g η A Q) m).trans ?_)
        change ndegImage P w g η A Q m ⊆ ∅
        rw [ndegImage, ite_eq_right hD]
      rw [he, projW_empty]
      exact zero_le
  have hndeg_sum : ∑' m, projW P w (disjointed (ndegImage P w g η A Q) m) ≤
      ENNReal.ofReal (cst w κ η) * Measure.hausdorffMeasure 2 (g '' K) := by
    calc ∑' m, projW P w (disjointed (ndegImage P w g η A Q) m)
        ≤ ∑' m, ENNReal.ofReal (cst w κ η) *
            Measure.hausdorffMeasure 2 (disjointed (ndegImage P w g η A Q) m) :=
          tsum_le_tsum hW
      _ = ENNReal.ofReal (cst w κ η) *
            Measure.hausdorffMeasure 2 (⋃ m, disjointed (ndegImage P w g η A Q) m) := by
          rw [ENNReal.tsum_mul_left,
            measure_iUnion (disjoint_disjointed (ndegImage P w g η A Q))
              (MeasurableSet.disjointed hU_meas)]
      _ ≤ ENNReal.ofReal (cst w κ η) * Measure.hausdorffMeasure 2 (g '' K) := by
          gcongr
          rw [iUnion_disjointed]
          exact iUnion_subset fun m =>
            (ndegImage_subset A Q m).trans (image_mono (hQK m))
  calc projW P w (g '' K)
      ≤ projW P w ((g '' (K \ ⋃ m, Q m) ∪ ⋃ m, g '' (degPart P w η A Q) m) ∪
          ⋃ m, disjointed (ndegImage P w g η A Q) m) := projW_mono P w hcover
    _ ≤ projW P w (g '' (K \ ⋃ m, Q m)) + projW P w (⋃ m, g '' (degPart P w η A Q) m) +
          projW P w (⋃ m, disjointed (ndegImage P w g η A Q) m) :=
        (projW_union_le P w _ _).trans (add_le_add_left (projW_union_le P w _ _) _)
    _ ≤ 0 + ∑' m, projW P w (g '' (degPart P w η A Q) m) +
          ∑' m, projW P w (disjointed (ndegImage P w g η A Q) m) := by
        rw [h0]
        gcongr
        · exact projW_iUnion_le P w _
        · exact projW_iUnion_le P w _
    _ ≤ ENNReal.ofReal ((bigW w + 2) * η) * volume K +
          ENNReal.ofReal (cst w κ η) * Measure.hausdorffMeasure 2 (g '' K) := by
        rw [zero_add]
        gcongr

/-! ### Letting `η → 0` -/

/-- **Weighted projection inequality.** If the family `(P, w)` satisfies the per-plane bound
with constant `κ > 0`, then for `g : ℝ² → ℓ^∞_n` Lipschitz and `K` compact,
`Σ_k w_k λ(P_k (g K)) ≤ κ · μH[2](g K)`. -/
theorem projW_image_le (hκ : 0 < κ) (hP : PlaneBound P w κ) {C : ℝ≥0}
    (hg : LipschitzWith C g) {K : Set (Fin 2 → ℝ)} (hK : IsCompact K) :
    projW P w (g '' K) ≤ ENNReal.ofReal κ * Measure.hausdorffMeasure 2 (g '' K) := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε hb => ?_
  set H := Measure.hausdorffMeasure 2 (g '' K)
  have hH : H ≠ ⊤ := by
    intro h
    rw [h, ENNReal.mul_top] at hb
    · exact lt_irrefl _ hb
    · exact (ENNReal.ofReal_pos.2 hκ).ne'
  have hV : volume K ≠ ⊤ := hK.measure_lt_top.ne
  set k : ℝ := κ * (2 * (bigW w + 1) + 4)
  have hk : 0 ≤ k := by have := bigW_pos w; positivity
  set X := ENNReal.ofReal (bigW w + 2) * volume K + ENNReal.ofReal k * H
  have hX : X ≠ ⊤ := ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hV,
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hH⟩
  obtain ⟨η, hη0, hη1, hηX⟩ := NearlyLinear.ofReal_mul_le_of_small hX hε
  have hN := bigW_pos w
  calc projW P w (g '' K)
      ≤ ENNReal.ofReal ((bigW w + 2) * η) * volume K + ENNReal.ofReal (cst w κ η) * H :=
        projW_image_le_eta hκ hP hg hK hη0 hη1
    _ = ENNReal.ofReal κ * H + ENNReal.ofReal η * X := by
        have e : cst w κ η = κ + k * η := by
          simp only [cst, k]
          ring
        rw [e, ENNReal.ofReal_add hκ.le (by positivity),
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hk]
        ring
    _ ≤ ENNReal.ofReal κ * H + ε := by gcongr

end WeightedProjection
