/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.ZonotopeMinkowski
public import GromovFillingArea.LipschitzSixteenPiSq

/-!
# The `n`-coordinate projection inequality for Lipschitz images

This module generalizes `NearlyLinearPieceBound`, `LinearApproxPieces` and
`PieceAreaLowerBound` from `ℓ^∞_3` to `ℓ^∞_n`, with all ordered coordinate pairs. Write

`projSum X = Σ_{i,j} λ(π_ij X)`, where `π_ij x = (x_i, x_j)`.

The per-plane input is `Zonotope.sum_abs_minorN_mul_volume_le`:
`(Σ_{i,j} |m_ij(A)|) λ(B) ≤ (n²/2) d²`. With it, the argument of the three-coordinate case goes
through unchanged:

* nearly linear pieces from Mathlib's change-of-variables partition and Rademacher's theorem;
* degenerate pieces (`S(A) ≤ η`) contribute `≤ (N + 2) η λ(K)`, with `N = n² + 1`;
* on nondegenerate pieces `g` is injective, and a cover argument against
  `hausdorffMeasure_apply` gives `projSum T ≤ (n²/2)(1 + (2N + 6)η) μH[2](T)`.

Letting `η → 0`:

* `projSum_image_le`: **for `g : ℝ² → ℓ^∞_n` Lipschitz and compact `K`,
  `Σ_{i,j} λ(π_ij (g K)) ≤ (n²/2) · μH[2](g K)`.**
-/

open MeasureTheory Set Zonotope
open scoped NNReal ENNReal Matrix Topology

@[expose] public section

noncomputable section

namespace NearlyLinearN

variable {n : ℕ}

/-! ### Coordinate-pair projections -/

/-- `π_ij` as a continuous linear map `ℓ^∞_n → ℝ²`. -/
def pairCLM (i j : Fin n) : (Fin n → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
  LinearMap.toContinuousLinearMap (LinearMap.pi fun k => LinearMap.proj (![i, j] k))

theorem pairCLM_apply (i j : Fin n) (w : Fin n → ℝ) : pairCLM i j w = ![w i, w j] := by
  ext k
  fin_cases k <;> rfl

theorem norm_pairCLM_apply_le (i j : Fin n) (w : Fin n → ℝ) : ‖pairCLM i j w‖ ≤ ‖w‖ := by
  rw [pairCLM_apply]
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg w)).2 fun k => ?_
  fin_cases k
  · simpa using norm_le_pi_norm w i
  · simpa using norm_le_pi_norm w j

theorem lipschitzWith_pairCLM (i j : Fin n) : LipschitzWith 1 (pairCLM i j) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, ← map_sub]
  exact norm_pairCLM_apply_le i j _

/-- `Σ_{i,j} λ(π_ij X)`. -/
def projSum (X : Set (Fin n → ℝ)) : ℝ≥0∞ :=
  ∑ i, ∑ j, volume (pairCLM i j '' X)

theorem projSum_empty : projSum (∅ : Set (Fin n → ℝ)) = 0 := by
  simp [projSum]

theorem projSum_mono {X Y : Set (Fin n → ℝ)} (h : X ⊆ Y) : projSum X ≤ projSum Y :=
  Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => measure_mono (image_mono h)

theorem projSum_union_le (X Y : Set (Fin n → ℝ)) :
    projSum (X ∪ Y) ≤ projSum X + projSum Y := by
  rw [projSum, projSum, projSum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [image_union]
  exact measure_union_le _ _

theorem projSum_iUnion_le (X : ℕ → Set (Fin n → ℝ)) :
    projSum (⋃ m, X m) ≤ ∑' m, projSum (X m) := by
  calc projSum (⋃ m, X m)
      ≤ ∑ i, ∑ j, ∑' m, volume (pairCLM i j '' X m) := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        rw [image_iUnion]
        exact measure_iUnion_le _
    _ = ∑' m, projSum (X m) := by
        simp only [projSum]
        rw [Summable.tsum_finsetSum fun i _ => ENNReal.summable]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Summable.tsum_finsetSum fun j _ => ENNReal.summable]

/-! ### Matrices and minors of `A : ℝ² →L ℝ^n` -/

/-- The matrix of a linear map `ℝ² → ℝ^n`. -/
def mat (A : (Fin 2 → ℝ) →L[ℝ] (Fin n → ℝ)) : Matrix (Fin n) (Fin 2) ℝ :=
  LinearMap.toMatrix' (A : (Fin 2 → ℝ) →ₗ[ℝ] (Fin n → ℝ))

theorem mat_mulVec (A : (Fin 2 → ℝ) →L[ℝ] (Fin n → ℝ)) (u : Fin 2 → ℝ) :
    mat A *ᵥ u = A u := by
  rw [← Matrix.toLin'_apply, mat, Matrix.toLin'_toMatrix']
  rfl

theorem det_pairCLM_comp (A : (Fin 2 → ℝ) →L[ℝ] (Fin n → ℝ)) (i j : Fin n) :
    ((pairCLM i j).comp A).det = minorN (mat A) i j := by
  have h : (((pairCLM i j).comp A : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)) :
      (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) = Matrix.toLin' ((mat A).submatrix ![i, j] id) := by
    apply LinearMap.ext
    intro u
    ext k
    rw [Matrix.toLin'_apply]
    change pairCLM i j (A u) k = _
    rw [pairCLM_apply, ← mat_mulVec]
    fin_cases k <;> rfl
  rw [ContinuousLinearMap.det, h, LinearMap.det_toLin', Matrix.det_fin_two, minorN]
  rfl

/-- `S(A) = Σ_{i,j} |m_ij(A)|`. -/
def minorSum (A : (Fin 2 → ℝ) →L[ℝ] (Fin n → ℝ)) : ℝ :=
  ∑ i, ∑ j, |minorN (mat A) i j|

theorem minorSum_nonneg (A : (Fin 2 → ℝ) →L[ℝ] (Fin n → ℝ)) : 0 ≤ minorSum A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

/-- `N = n² + 1`, an upper bound for the number of ordered pairs. -/
def bigN (n : ℕ) : ℝ := (n : ℝ) ^ 2 + 1

theorem bigN_pos (n : ℕ) : 0 < bigN n := by unfold bigN; positivity

/-- The additive slack in the area expansion of each projection. -/
def slack (η : ℝ) (A : (Fin 2 → ℝ) →L[ℝ] (Fin n → ℝ)) : ℝ :=
  η * minorSum A / bigN n + η ^ 2

theorem slack_pos {η : ℝ} (hη : 0 < η) (A : (Fin 2 → ℝ) →L[ℝ] (Fin n → ℝ)) :
    0 < slack η A := by
  have := minorSum_nonneg A
  have := bigN_pos n
  unfold slack
  positivity

/-! ### Good scales -/

/-- A scale `δ` is good for `A` at tolerance `η`. -/
def GoodScale (η : ℝ) (A : (Fin 2 → ℝ) →L[ℝ] (Fin n → ℝ)) (δ : ℝ≥0) : Prop :=
  (∀ i j : Fin n, NearlyLinear.Expands ((pairCLM i j).comp A)
      (|minorN (mat A) i j| + slack η A) δ) ∧
    (η < minorSum A → ∀ u, (δ : ℝ) * ‖u‖ ≤ η * ‖A u‖)

variable {g : (Fin 2 → ℝ) → Fin n → ℝ} {A : (Fin 2 → ℝ) →L[ℝ] (Fin n → ℝ)}
  {B : Set (Fin 2 → ℝ)} {δ : ℝ≥0} {η : ℝ}

theorem approximatesLinearOn_pair (h : ApproximatesLinearOn g A B δ) (i j : Fin n) :
    ApproximatesLinearOn (pairCLM i j ∘ g) ((pairCLM i j).comp A) B δ := by
  intro x hx y hy
  have e : (pairCLM i j ∘ g) x - (pairCLM i j ∘ g) y - ((pairCLM i j).comp A) (x - y) =
      pairCLM i j (g x - g y - A (x - y)) := by
    simp only [Function.comp_apply, ContinuousLinearMap.comp_apply, map_sub]
  rw [e]
  exact (norm_pairCLM_apply_le i j _).trans (h x hx y hy)

theorem card_mul_slack_le (hη : 0 ≤ η) (A : (Fin 2 → ℝ) →L[ℝ] (Fin n → ℝ)) :
    (n : ℝ) ^ 2 * slack η A ≤ η * minorSum A + bigN n * η ^ 2 := by
  have hs : 0 ≤ slack η A := by
    have := minorSum_nonneg A
    have := bigN_pos n
    unfold slack
    positivity
  have h1 : (n : ℝ) ^ 2 * slack η A ≤ bigN n * slack η A := by
    gcongr
    unfold bigN
    linarith
  refine h1.trans (le_of_eq ?_)
  unfold slack
  field_simp [(bigN_pos n).ne']
  try ring

/-- On a piece, `projSum (g B) ≤ (S(A) + ηS(A) + Nη²) λ(B)`. -/
theorem sum_volume_le_of_good (hgood : GoodScale η A δ) (h : ApproximatesLinearOn g A B δ)
    (hη : 0 ≤ η) :
    projSum (g '' B) ≤
      ENNReal.ofReal (minorSum A + η * minorSum A + bigN n * η ^ 2) * volume B := by
  have hs : 0 ≤ slack η A := by
    have := minorSum_nonneg A
    have := bigN_pos n
    unfold slack
    positivity
  calc projSum (g '' B)
      ≤ ∑ i : Fin n, ∑ j : Fin n, ENNReal.ofReal (|minorN (mat A) i j| + slack η A) *
          volume B := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        rw [image_image]
        exact hgood.1 i j B _ (approximatesLinearOn_pair h _ _)
    _ = ENNReal.ofReal (minorSum A + (n : ℝ) ^ 2 * slack η A) * volume B := by
        have hr : minorSum A + (n : ℝ) ^ 2 * slack η A =
            ∑ i : Fin n, ∑ j : Fin n, (|minorN (mat A) i j| + slack η A) := by
          simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, minorSum]
          push_cast
          ring
        rw [hr, ENNReal.ofReal_sum_of_nonneg (fun i _ => Finset.sum_nonneg fun j _ =>
          by positivity), Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => by positivity), Finset.sum_mul]
    _ ≤ ENNReal.ofReal (minorSum A + η * minorSum A + bigN n * η ^ 2) * volume B := by
        refine mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) zero_le
        linarith [card_mul_slack_le hη A, mul_nonneg hη (minorSum_nonneg A)]

/-- **Degenerate pieces.** If `S(A) ≤ η ≤ 1`, `projSum (g B) ≤ (N + 2) η λ(B)`. -/
theorem sum_volume_le_deg (hgood : GoodScale η A δ) (h : ApproximatesLinearOn g A B δ)
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hS : minorSum A ≤ η) :
    projSum (g '' B) ≤ ENNReal.ofReal ((bigN n + 2) * η) * volume B := by
  refine (sum_volume_le_of_good hgood h hη0).trans ?_
  gcongr
  have := minorSum_nonneg A
  have := bigN_pos n
  nlinarith [mul_le_mul_of_nonneg_left hη1 (mul_nonneg (bigN_pos n).le hη0)]

/-- On a nondegenerate piece, `‖A (x - y)‖` is controlled by `‖g x - g y‖`. -/
theorem one_sub_mul_norm_le (hc : ∀ u, (δ : ℝ) * ‖u‖ ≤ η * ‖A u‖)
    (h : ApproximatesLinearOn g A B δ) {x y : Fin 2 → ℝ} (hx : x ∈ B) (hy : y ∈ B) :
    (1 - η) * ‖A (x - y)‖ ≤ ‖g x - g y‖ := by
  have h1 := h x hx y hy
  have h2 := hc (x - y)
  have h3 : ‖A (x - y)‖ ≤ ‖g x - g y‖ + ‖g x - g y - A (x - y)‖ := by
    calc ‖A (x - y)‖ = ‖(g x - g y) - (g x - g y - A (x - y))‖ := by rw [sub_sub_cancel]
      _ ≤ _ := norm_sub_le _ _
  nlinarith

theorem injOn_of_goodScale (hδ : 0 < δ) (hη : η < 1)
    (hc : ∀ u, (δ : ℝ) * ‖u‖ ≤ η * ‖A u‖) (h : ApproximatesLinearOn g A B δ) : InjOn g B := by
  intro x hx y hy hxy
  have h1 := one_sub_mul_norm_le hc h hx hy
  rw [hxy, sub_self, norm_zero] at h1
  have hA : ‖A (x - y)‖ = 0 := by nlinarith [norm_nonneg (A (x - y))]
  have h2 := hc (x - y)
  rw [hA, mul_zero] at h2
  have hδ' : (0 : ℝ) < δ := hδ
  have : ‖x - y‖ = 0 := by nlinarith [norm_nonneg (x - y)]
  exact sub_eq_zero.1 (norm_eq_zero.1 this)

theorem minorSum_mul_volume_le (hc : ∀ u, (δ : ℝ) * ‖u‖ ≤ η * ‖A u‖) (hη : η < 1)
    (h : ApproximatesLinearOn g A B δ) {d : ℝ} (hd : 0 ≤ d)
    (hB : ∀ x ∈ B, ∀ y ∈ B, dist (g x) (g y) ≤ d) :
    ENNReal.ofReal (minorSum A) * volume B ≤
      ENNReal.ofReal ((n : ℝ) ^ 2 / 2 * (d / (1 - η)) ^ 2) := by
  have hη' : 0 < 1 - η := by linarith
  refine sum_abs_minorN_mul_volume_le (mat A) B (div_nonneg hd hη'.le) fun u hu v hv k => ?_
  rw [mat_mulVec, mat_mulVec, ← Pi.sub_apply, ← map_sub]
  calc (A (u - v)) k ≤ ‖A (u - v)‖ := (Real.le_norm_self _).trans (norm_le_pi_norm _ k)
    _ ≤ d / (1 - η) := by
      rw [le_div_iff₀ hη']
      have h1 := one_sub_mul_norm_le hc h hu hv
      have h2 := hB u hu v hv
      rw [dist_eq_norm] at h2
      nlinarith

theorem const_le {a η c d : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (h0 : 0 ≤ η) (h1 : η ≤ 1 / 4) :
    (1 + a * η) * (c * (d / (1 - η)) ^ 2) ≤ c * (1 + (2 * a + 4) * η) * d ^ 2 := by
  have hne : 1 - η ≠ 0 := by intro h; linarith
  have key : 1 + a * η ≤ (1 + (2 * a + 4) * η) * (1 - η) ^ 2 := by
    have hq : 0 ≤ (a + 2) + (-4 * a - 7) * η + (2 * a + 4) * η ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ 4 * a + 7),
        sq_nonneg η, mul_nonneg ha (sq_nonneg η)]
    nlinarith [mul_nonneg h0 hq]
  have e : (d / (1 - η)) ^ 2 * (1 - η) ^ 2 = d ^ 2 := by
    rw [← mul_pow, div_mul_cancel₀ _ hne]
  rw [← e]
  have hdd := sq_nonneg (d / (1 - η))
  nlinarith [mul_le_mul_of_nonneg_left key (mul_nonneg hc hdd)]

/-- The nondegenerate constant `(n²/2)(1 + (2N + 6)η)`. -/
def cst (n : ℕ) (η : ℝ) : ℝ := (n : ℝ) ^ 2 / 2 * (1 + (2 * (bigN n + 1) + 4) * η)

/-- **Nondegenerate pieces.** -/
theorem sum_volume_le_nondeg (hgood : GoodScale η A δ) (h : ApproximatesLinearOn g A B δ)
    (hη0 : 0 < η) (hη1 : η ≤ 1 / 4) (hS : η < minorSum A) {d : ℝ} (hd : 0 ≤ d)
    (hB : ∀ x ∈ B, ∀ y ∈ B, dist (g x) (g y) ≤ d) :
    projSum (g '' B) ≤ ENNReal.ofReal (cst n η * d ^ 2) := by
  have hc := hgood.2 hS
  have hS0 := minorSum_nonneg A
  have hN := bigN_pos n
  calc projSum (g '' B)
      ≤ ENNReal.ofReal (minorSum A + η * minorSum A + bigN n * η ^ 2) * volume B :=
        sum_volume_le_of_good hgood h hη0.le
    _ ≤ ENNReal.ofReal (1 + (bigN n + 1) * η) * (ENNReal.ofReal (minorSum A) * volume B) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        gcongr
        nlinarith [mul_lt_mul_of_pos_left hS (mul_pos hN hη0)]
    _ ≤ ENNReal.ofReal (1 + (bigN n + 1) * η) *
          ENNReal.ofReal ((n : ℝ) ^ 2 / 2 * (d / (1 - η)) ^ 2) := by
        gcongr
        exact minorSum_mul_volume_le hc (by linarith) h hd hB
    _ ≤ ENNReal.ofReal (cst n η * d ^ 2) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal (const_le (by positivity) (by positivity) hη0.le hη1)

/-! ### Good scales exist and pieces -/

theorem eq_zero_of_minorN_ne_zero {M : Matrix (Fin n) (Fin 2) ℝ} {i j : Fin n}
    (hm : minorN M i j ≠ 0) {u : Fin 2 → ℝ} (hu : M *ᵥ u = 0) : u = 0 := by
  have hi : M i 0 * u 0 + M i 1 * u 1 = 0 := by
    have := congrFun hu i
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using this
  have hj : M j 0 * u 0 + M j 1 * u 1 = 0 := by
    have := congrFun hu j
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using this
  rw [minorN] at hm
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

theorem exists_minor_ne_zero (hη : 0 ≤ η) (hS : η < minorSum A) :
    ∃ i j : Fin n, minorN (mat A) i j ≠ 0 := by
  by_contra! h
  have : minorSum A = 0 := by simp [minorSum, h]
  linarith

theorem exists_conorm (hη : 0 ≤ η) (hS : η < minorSum A) :
    ∃ c : ℝ, 0 < c ∧ ∀ u, c * ‖u‖ ≤ ‖A u‖ := by
  obtain ⟨i, j, hk⟩ := exists_minor_ne_zero hη hS
  have hker : LinearMap.ker (A : (Fin 2 → ℝ) →ₗ[ℝ] (Fin n → ℝ)) = ⊥ := by
    refine LinearMap.ker_eq_bot'.2 fun u hu => eq_zero_of_minorN_ne_zero hk ?_
    rw [mat_mulVec]
    exact hu
  obtain ⟨K, hK0, hK⟩ := LinearMap.exists_antilipschitzWith _ hker
  refine ⟨(K : ℝ)⁻¹, inv_pos.2 hK0, fun u => ?_⟩
  have h := ContinuousLinearMap.bound_of_antilipschitz A hK u
  have hK0' : (0 : ℝ) < K := hK0
  rw [inv_mul_le_iff₀ hK0']
  exact h

theorem eventually_expands (A : (Fin 2 → ℝ) →L[ℝ] (Fin n → ℝ)) (hη : 0 < η) (i j : Fin n) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ≥0), NearlyLinear.Expands ((pairCLM i j).comp A)
      (|minorN (mat A) i j| + slack η A) δ := by
  have hs := slack_pos hη A
  have hm : ENNReal.ofReal |((pairCLM i j).comp A).det| <
      ((|minorN (mat A) i j| + slack η A).toNNReal : ENNReal) := by
    change ENNReal.ofReal _ < ENNReal.ofReal _
    rw [ENNReal.ofReal_lt_ofReal_iff (by positivity), det_pairCLM_comp]
    linarith
  filter_upwards [addHaar_image_le_mul_of_det_lt volume _ hm] with δ hδ s f hf
  exact hδ s f hf

theorem eventually_conorm (A : (Fin 2 → ℝ) →L[ℝ] (Fin n → ℝ)) (hη : 0 < η) :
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
  · exact Filter.Eventually.of_forall fun _ h => absurd h hS

theorem exists_goodScale (A : (Fin 2 → ℝ) →L[ℝ] (Fin n → ℝ)) (hη : 0 < η) :
    ∃ δ : ℝ≥0, 0 < δ ∧ GoodScale η A δ := by
  have h := ((Filter.eventually_all.2 fun i => Filter.eventually_all.2
    (eventually_expands A hη i)).and (eventually_conorm A hη)).and
    (self_mem_nhdsWithin : ∀ᶠ δ in 𝓝[>] (0 : ℝ≥0), δ ∈ Ioi 0)
  obtain ⟨δ, ⟨h1, h2⟩, h3⟩ := h.exists
  exact ⟨δ, h3, h1, h2⟩

/-- The chosen good scale. -/
def goodScale (hη : 0 < η) (A : (Fin 2 → ℝ) →L[ℝ] (Fin n → ℝ)) : ℝ≥0 :=
  (exists_goodScale A hη).choose

theorem goodScale_pos (hη : 0 < η) (A : (Fin 2 → ℝ) →L[ℝ] (Fin n → ℝ)) :
    0 < goodScale hη A :=
  (exists_goodScale A hη).choose_spec.1

theorem goodScale_spec (hη : 0 < η) (A : (Fin 2 → ℝ) →L[ℝ] (Fin n → ℝ)) :
    GoodScale η A (goodScale hη A) :=
  (exists_goodScale A hη).choose_spec.2

/-- **Nearly linear pieces.** -/
theorem exists_pieces {C : ℝ≥0} (hg : LipschitzWith C g)
    {K : Set (Fin 2 → ℝ)} (hK : IsCompact K) (hη : 0 < η) :
    ∃ (P : ℕ → Set (Fin 2 → ℝ)) (A : ℕ → (Fin 2 → ℝ) →L[ℝ] (Fin n → ℝ)) (δ : ℕ → ℝ≥0),
      Pairwise (Function.onFun Disjoint P) ∧ (∀ m, MeasurableSet (P m)) ∧ (∀ m, P m ⊆ K) ∧
      volume (K \ ⋃ m, P m) = 0 ∧ (∀ m, 0 < δ m) ∧ (∀ m, GoodScale η (A m) (δ m)) ∧
      ∀ m, ApproximatesLinearOn g (A m) (P m) (δ m) := by
  set s := K ∩ {x | DifferentiableAt ℝ g x} with hs_def
  have hs : MeasurableSet s :=
    hK.isClosed.measurableSet.inter (measurableSet_of_differentiableAt ℝ g)
  have hf' : ∀ x ∈ s, HasFDerivWithinAt g (fderiv ℝ g x) s x :=
    fun x hx => hx.2.hasFDerivAt.hasFDerivWithinAt
  obtain ⟨t, A, ht_disj, ht_meas, hst, happrox, -⟩ :=
    exists_partition_approximatesLinearOn_of_hasFDerivWithinAt g s (fderiv ℝ g) hf'
      (goodScale hη) fun A => (goodScale_pos hη A).ne'
  refine ⟨fun m => s ∩ t m, A, fun m => goodScale hη (A m), ?_, fun m => hs.inter (ht_meas m),
    fun m x hx => hx.1.1, ?_, fun m => goodScale_pos hη _, fun m => goodScale_spec hη _,
    happrox⟩
  · intro a b hab
    exact (ht_disj hab).mono inter_subset_right inter_subset_right
  · have hnull : volume {x | ¬DifferentiableAt ℝ g x} = 0 :=
      ae_iff.1 hg.ae_differentiableAt
    refine measure_mono_null (fun x hx => ?_) hnull
    intro hd
    obtain ⟨m, hm⟩ := mem_iUnion.1 (hst ⟨hx.1, hd⟩)
    exact hx.2 (mem_iUnion.2 ⟨m, ⟨hx.1, hd⟩, hm⟩)

/-! ### Cover argument -/

variable {P : Set (Fin 2 → ℝ)}

theorem cst_pos [NeZero n] (hη : 0 ≤ η) : 0 < cst n η := by
  have : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
  have := bigN_pos n
  unfold cst
  positivity

theorem projSum_image_le_ediam [NeZero n] (hgood : GoodScale η A δ)
    (h : ApproximatesLinearOn g A P δ) (hη0 : 0 < η) (hη1 : η ≤ 1 / 4)
    (hS : η < minorSum A) (E : Set (Fin n → ℝ)) :
    projSum (g '' (P ∩ g ⁻¹' E)) ≤
      ENNReal.ofReal (cst n η) * ⨆ _ : E.Nonempty, Metric.ediam E ^ (2 : ℝ) := by
  rcases (P ∩ g ⁻¹' E).eq_empty_or_nonempty with he | ⟨x0, hx0⟩
  · rw [he, image_empty, projSum_empty]
    exact zero_le
  have hE : E.Nonempty := ⟨g x0, hx0.2⟩
  rw [iSup_pos hE]
  rcases eq_or_ne (Metric.ediam E) ⊤ with htop | hne
  · rw [htop, ENNReal.top_rpow_of_pos (by norm_num),
      ENNReal.mul_top (ENNReal.ofReal_pos.2 (cst_pos hη0.le)).ne']
    exact le_top
  have hB : ∀ x ∈ P ∩ g ⁻¹' E, ∀ y ∈ P ∩ g ⁻¹' E,
      dist (g x) (g y) ≤ (Metric.ediam E).toReal := fun x hx y hy => by
    rw [dist_edist]
    exact ENNReal.toReal_mono hne (Metric.edist_le_ediam_of_mem hx.2 hy.2)
  refine (sum_volume_le_nondeg hgood (h.mono_set inter_subset_left) hη0 hη1 hS
    ENNReal.toReal_nonneg hB).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_mul (cst_pos hη0.le).le, ENNReal.ofReal_pow ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal hne, ENNReal.rpow_two]

theorem projSum_le_hausdorff [NeZero n] (hgood : GoodScale η A δ)
    (h : ApproximatesLinearOn g A P δ) (hη0 : 0 < η) (hη1 : η ≤ 1 / 4)
    (hS : η < minorSum A) {T : Set (Fin n → ℝ)} (hT : T ⊆ g '' P) :
    projSum T ≤ ENNReal.ofReal (cst n η) * Measure.hausdorffMeasure 2 T := by
  set c := ENNReal.ofReal (cst n η)
  have hc0 : c ≠ 0 := (ENNReal.ofReal_pos.2 (cst_pos hη0.le)).ne'
  have hct : c ≠ ⊤ := ENNReal.ofReal_ne_top
  have key : ∀ t : ℕ → Set (Fin n → ℝ), T ⊆ ⋃ m, t m →
      projSum T ≤ c * ∑' m, ⨆ _ : (t m).Nonempty, Metric.ediam (t m) ^ (2 : ℝ) := by
    intro t ht
    have hsub : T ⊆ ⋃ m, g '' (P ∩ g ⁻¹' t m) := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := hT hy
      obtain ⟨m, hm⟩ := mem_iUnion.1 (ht hy)
      exact mem_iUnion.2 ⟨m, x, ⟨hx, hm⟩, rfl⟩
    calc projSum T ≤ projSum (⋃ m, g '' (P ∩ g ⁻¹' t m)) := projSum_mono hsub
      _ ≤ ∑' m, projSum (g '' (P ∩ g ⁻¹' t m)) := projSum_iUnion_le _
      _ ≤ ∑' m, c * ⨆ _ : (t m).Nonempty, Metric.ediam (t m) ^ (2 : ℝ) :=
          tsum_le_tsum fun m => projSum_image_le_ediam hgood h hη0 hη1 hS (t m)
      _ = _ := ENNReal.tsum_mul_left
  have : c⁻¹ * projSum T ≤ Measure.hausdorffMeasure 2 T := by
    rw [Measure.hausdorffMeasure_apply]
    refine le_iSup₂_of_le 1 one_pos (le_iInf fun t => le_iInf fun ht => le_iInf fun _ => ?_)
    rw [ENNReal.inv_mul_le_iff hc0 hct]
    exact key t ht
  rwa [ENNReal.inv_mul_le_iff hc0 hct] at this

/-! ### Summing over pieces -/

/-- The degenerate pieces. -/
def degPart (η : ℝ) (A : ℕ → (Fin 2 → ℝ) →L[ℝ] (Fin n → ℝ)) (P : ℕ → Set (Fin 2 → ℝ))
    (m : ℕ) : Set (Fin 2 → ℝ) :=
  if η < minorSum (A m) then ∅ else P m

/-- The images of the nondegenerate pieces. -/
def ndegImage (g : (Fin 2 → ℝ) → Fin n → ℝ) (η : ℝ)
    (A : ℕ → (Fin 2 → ℝ) →L[ℝ] (Fin n → ℝ)) (P : ℕ → Set (Fin 2 → ℝ)) (m : ℕ) :
    Set (Fin n → ℝ) :=
  if η < minorSum (A m) then g '' P m else ∅

theorem degPart_subset (A : ℕ → (Fin 2 → ℝ) →L[ℝ] (Fin n → ℝ)) (P : ℕ → Set (Fin 2 → ℝ))
    (m : ℕ) : degPart η A P m ⊆ P m := by
  unfold degPart
  split_ifs
  · exact empty_subset _
  · exact subset_rfl

theorem ndegImage_subset (A : ℕ → (Fin 2 → ℝ) →L[ℝ] (Fin n → ℝ)) (P : ℕ → Set (Fin 2 → ℝ))
    (m : ℕ) : ndegImage g η A P m ⊆ g '' P m := by
  unfold ndegImage
  split_ifs
  · exact subset_rfl
  · exact empty_subset _

/-- **Main estimate at tolerance `η`.** -/
theorem projSum_image_le_eta [NeZero n] {C : ℝ≥0} (hg : LipschitzWith C g)
    {K : Set (Fin 2 → ℝ)} (hK : IsCompact K) (hη0 : 0 < η) (hη1 : η ≤ 1 / 4) :
    projSum (g '' K) ≤ ENNReal.ofReal ((bigN n + 2) * η) * volume K +
      ENNReal.ofReal (cst n η) * Measure.hausdorffMeasure 2 (g '' K) := by
  obtain ⟨P, A, δ, hdisj, hmeas, hPK, hnull, hδ, hgood, happrox⟩ := exists_pieces hg hK hη0
  have hcover : g '' K ⊆ (g '' (K \ ⋃ m, P m) ∪ ⋃ m, g '' (degPart η A P) m) ∪
      ⋃ m, disjointed (ndegImage g η A P) m := by
    rintro _ ⟨x, hxK, rfl⟩
    by_cases hx : x ∈ ⋃ m, P m
    · obtain ⟨m, hm⟩ := mem_iUnion.1 hx
      by_cases hD : η < minorSum (A m)
      · right
        rw [iUnion_disjointed]
        refine mem_iUnion.2 ⟨m, ?_⟩
        change g x ∈ ndegImage g η A P m
        rw [ndegImage, if_pos hD]
        exact mem_image_of_mem g hm
      · left
        right
        refine mem_iUnion.2 ⟨m, ?_⟩
        change g x ∈ g '' degPart η A P m
        rw [degPart, if_neg hD]
        exact mem_image_of_mem g hm
    · left
      left
      exact mem_image_of_mem g ⟨hxK, hx⟩
  have h0 : projSum (g '' (K \ ⋃ m, P m)) = 0 := by
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    rw [image_image]
    exact NearlyLinear.volume_image_eq_zero ((lipschitzWith_pairCLM _ _).comp hg) hnull
  have hdeg : ∀ m, projSum (g '' (degPart η A P) m) ≤
      ENNReal.ofReal ((bigN n + 2) * η) * volume ((degPart η A P) m) := by
    intro m
    change projSum (g '' degPart η A P m) ≤ _ * volume (degPart η A P m)
    by_cases hD : η < minorSum (A m)
    · rw [degPart, if_pos hD, image_empty, projSum_empty]
      exact zero_le
    · rw [degPart, if_neg hD]
      exact sum_volume_le_deg (hgood m) (happrox m) hη0.le (by linarith) (not_lt.1 hD)
  have hPd_meas : ∀ m, MeasurableSet ((degPart η A P) m) := by
    intro m
    change MeasurableSet (degPart η A P m)
    unfold degPart
    split_ifs
    · exact MeasurableSet.empty
    · exact hmeas m
  have hPd_disj : Pairwise (Function.onFun Disjoint (degPart η A P)) := fun a b hab =>
    (hdisj hab).mono (degPart_subset A P a) (degPart_subset A P b)
  have hdeg_sum : ∑' m, projSum (g '' (degPart η A P) m) ≤
      ENNReal.ofReal ((bigN n + 2) * η) * volume K := by
    calc ∑' m, projSum (g '' (degPart η A P) m)
        ≤ ∑' m, ENNReal.ofReal ((bigN n + 2) * η) * volume ((degPart η A P) m) :=
          tsum_le_tsum hdeg
      _ = ENNReal.ofReal ((bigN n + 2) * η) * volume (⋃ m, (degPart η A P) m) := by
          rw [ENNReal.tsum_mul_left, measure_iUnion hPd_disj hPd_meas]
      _ ≤ ENNReal.ofReal ((bigN n + 2) * η) * volume K := by
          gcongr
          exact iUnion_subset fun m => (degPart_subset A P m).trans (hPK m)
  have hU_meas : ∀ m, MeasurableSet ((ndegImage g η A P) m) := by
    intro m
    change MeasurableSet (ndegImage g η A P m)
    by_cases hD : η < minorSum (A m)
    · rw [ndegImage, if_pos hD]
      exact (hmeas m).image_of_continuousOn_injOn hg.continuous.continuousOn
        (injOn_of_goodScale (hδ m) (by linarith) ((hgood m).2 hD) (happrox m))
    · rw [ndegImage, if_neg hD]
      exact MeasurableSet.empty
  have hW : ∀ m, projSum (disjointed (ndegImage g η A P) m) ≤ ENNReal.ofReal (cst n η) *
      Measure.hausdorffMeasure 2 (disjointed (ndegImage g η A P) m) := by
    intro m
    by_cases hD : η < minorSum (A m)
    · refine projSum_le_hausdorff (hgood m) (happrox m) hη0 hη1 hD ?_
      exact (disjointed_subset (ndegImage g η A P) m).trans (ndegImage_subset A P m)
    · have he : disjointed (ndegImage g η A P) m = ∅ := by
        refine subset_empty_iff.1 ((disjointed_subset (ndegImage g η A P) m).trans ?_)
        change ndegImage g η A P m ⊆ ∅
        rw [ndegImage, if_neg hD]
      rw [he, projSum_empty]
      exact zero_le
  have hndeg_sum : ∑' m, projSum (disjointed (ndegImage g η A P) m) ≤
      ENNReal.ofReal (cst n η) * Measure.hausdorffMeasure 2 (g '' K) := by
    calc ∑' m, projSum (disjointed (ndegImage g η A P) m)
        ≤ ∑' m, ENNReal.ofReal (cst n η) *
            Measure.hausdorffMeasure 2 (disjointed (ndegImage g η A P) m) := tsum_le_tsum hW
      _ = ENNReal.ofReal (cst n η) *
            Measure.hausdorffMeasure 2 (⋃ m, disjointed (ndegImage g η A P) m) := by
          rw [ENNReal.tsum_mul_left,
            measure_iUnion (disjoint_disjointed (ndegImage g η A P))
              (MeasurableSet.disjointed hU_meas)]
      _ ≤ ENNReal.ofReal (cst n η) * Measure.hausdorffMeasure 2 (g '' K) := by
          gcongr
          rw [iUnion_disjointed]
          exact iUnion_subset fun m =>
            (ndegImage_subset A P m).trans (image_mono (hPK m))
  calc projSum (g '' K)
      ≤ projSum ((g '' (K \ ⋃ m, P m) ∪ ⋃ m, g '' (degPart η A P) m) ∪
          ⋃ m, disjointed (ndegImage g η A P) m) := projSum_mono hcover
    _ ≤ projSum (g '' (K \ ⋃ m, P m)) + projSum (⋃ m, g '' (degPart η A P) m) +
          projSum (⋃ m, disjointed (ndegImage g η A P) m) :=
        (projSum_union_le _ _).trans (add_le_add_left (projSum_union_le _ _) _)
    _ ≤ 0 + ∑' m, projSum (g '' (degPart η A P) m) +
          ∑' m, projSum (disjointed (ndegImage g η A P) m) := by
        rw [h0]
        gcongr
        · exact projSum_iUnion_le _
        · exact projSum_iUnion_le _
    _ ≤ ENNReal.ofReal ((bigN n + 2) * η) * volume K +
          ENNReal.ofReal (cst n η) * Measure.hausdorffMeasure 2 (g '' K) := by
        rw [zero_add]
        gcongr

/-! ### Letting `η → 0` -/

/-- **The `n`-coordinate key inequality.** For `g : ℝ² → ℓ^∞_n` Lipschitz and `K` compact,
`Σ_{i,j} λ(π_ij (g K)) ≤ (n²/2) μH[2](g K)`. -/
theorem projSum_image_le [NeZero n] {C : ℝ≥0} (hg : LipschitzWith C g)
    {K : Set (Fin 2 → ℝ)} (hK : IsCompact K) :
    projSum (g '' K) ≤
      ENNReal.ofReal ((n : ℝ) ^ 2 / 2) * Measure.hausdorffMeasure 2 (g '' K) := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε hb => ?_
  set H := Measure.hausdorffMeasure 2 (g '' K)
  have hH : H ≠ ⊤ := by
    intro h
    rw [h, ENNReal.mul_top] at hb
    · exact lt_irrefl _ hb
    · have : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
      exact (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have hV : volume K ≠ ⊤ := hK.measure_lt_top.ne
  set k : ℝ := (n : ℝ) ^ 2 / 2 * (2 * (bigN n + 1) + 4)
  have hk : 0 ≤ k := by have := bigN_pos n; positivity
  set X := ENNReal.ofReal (bigN n + 2) * volume K + ENNReal.ofReal k * H
  have hX : X ≠ ⊤ := ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hV,
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hH⟩
  obtain ⟨η, hη0, hη1, hηX⟩ := NearlyLinear.ofReal_mul_le_of_small hX hε
  have hN := bigN_pos n
  calc projSum (g '' K)
      ≤ ENNReal.ofReal ((bigN n + 2) * η) * volume K + ENNReal.ofReal (cst n η) * H :=
        projSum_image_le_eta hg hK hη0 hη1
    _ = ENNReal.ofReal ((n : ℝ) ^ 2 / 2) * H + ENNReal.ofReal η * X := by
        have e : cst n η = (n : ℝ) ^ 2 / 2 + k * η := by
          simp only [cst, k]
          ring
        rw [e, ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hk]
        ring
    _ ≤ ENNReal.ofReal ((n : ℝ) ^ 2 / 2) * H + ε := by gcongr

end NearlyLinearN
