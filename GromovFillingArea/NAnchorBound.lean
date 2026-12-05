/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.NearlyLinearN

/-!
# The `2π²/3` bound for Lipschitz-parametrized fillings

Place `n = 2m + 1` anchors at the angles `2πk/n` and let `q : M → ℓ^∞_n` be the distance map
`q(x)_k = d(x, ι(2πk/n))`, which is `1`-Lipschitz.

* **Coverage** (`le_volume_pairProj`). For anchors at circle distance `0 < φ < π`, the pair
  projection `(q_i, q_j)` covers the rectangle `anchorRect φ` of area `2φ(π - φ)`. This is
  `ThreeAnchor.anchorRect_subset_range`, used with the anchor order that makes the spacing `φ`
  (the rectangle is symmetric under swapping coordinates).
* **Area sum** (`sum_rectArea`). `Σ_{i,j} 2φ_ij(π - φ_ij) = (4π²/3) m (m + 1)`.
* **Key inequality** (`NearlyLinearN.projSum_image_le`):
  `Σ_{i,j} λ(π_ij(q M)) ≤ (n²/2) μH[2](q M)`, proved from Brunn–Minkowski.

Together, `gromov_lipschitz_nAnchor`:

`μH[2](M) ≥ 8π² m(m + 1) / (3 (2m + 1)²) = (2π²/3)(1 - 1/n²)`.

For `m = 1` this is `16π²/27`, the bound of `LipschitzSixteenPiSq`. Letting `m → ∞` gives
`gromov_lipschitz_two_pi_sq_div_three`: **`μH[2](M) ≥ 2π²/3 ≈ 6.580`**, which is `82.2 %` of
the conjectured `8` (Riemannian area `≥ π³/6 ≈ 0.822 · 2π`).
-/

open MeasureTheory Set ThreeAnchor NearlyLinearN
open scoped NNReal ENNReal

@[expose] public section

noncomputable section

namespace NAnchor

variable {M : Type*} [MetricSpace M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]

/-! ### The `n`-anchor map -/

/-- The anchor angle `2πk/n`. -/
def anchor (n : ℕ) (k : Fin n) : ℝ := 2 * Real.pi * (k : ℝ) / n

/-- The `n`-anchor distance map `x ↦ (d(x, ι(2πk/n)))_k`. -/
def nPointMap (F : IsometricFilling M) (n : ℕ) (x : M) : Fin n → ℝ :=
  fun k => kuratowskiMap F x ((anchor n k : ℝ) : Circle2Pi)

theorem nPointMap_lipschitzWith (F : IsometricFilling M) (n : ℕ) :
    LipschitzWith 1 (nPointMap F n) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [NNReal.coe_one, one_mul]
  refine (dist_pi_le_iff dist_nonneg).2 fun k => ?_
  rw [Real.dist_eq]
  exact kuratowski_nonexpansive F x y _

theorem nPointMap_hausdorffMeasure_le (F : IsometricFilling M) (n : ℕ) :
    Measure.hausdorffMeasure 2 (range (nPointMap F n)) ≤
      Measure.hausdorffMeasure 2 (univ : Set M) := by
  have h := (nPointMap_lipschitzWith F n).hausdorffMeasure_image_le (d := 2) (by norm_num)
    (univ : Set M)
  rwa [image_univ, ENNReal.coe_one, ENNReal.one_rpow, one_mul] at h

/-! ### Coverage of pair projections -/

/-- The circle distance between the angles `α` and `β`. -/
def gap (α β : ℝ) : ℝ := ‖((β - α : ℝ) : Circle2Pi)‖

theorem gap_nonneg (α β : ℝ) : 0 ≤ gap α β := norm_nonneg _

theorem gap_le_pi (α β : ℝ) : gap α β ≤ Real.pi := by
  have h := AddCircle.norm_le_half_period (2 * Real.pi) (x := ((β - α : ℝ) : Circle2Pi))
    Real.two_pi_pos.ne'
  rw [gap]
  rw [abs_of_pos Real.two_pi_pos] at h
  linarith

theorem coe_add_int_mul (x : ℝ) (k : ℤ) :
    ((x + k * (2 * Real.pi) : ℝ) : Circle2Pi) = (x : Circle2Pi) := by
  have h0 : ((k * (2 * Real.pi) : ℝ) : Circle2Pi) = 0 :=
    (AddCircle.coe_eq_zero_iff (2 * Real.pi)).2 ⟨k, by rw [zsmul_eq_mul]⟩
  rw [AddCircle.coe_add, h0, add_zero]

theorem exists_int_of_gap (α β : ℝ) :
    ∃ k : ℤ, β = α + gap α β + k * (2 * Real.pi) ∨ α = β + gap α β + k * (2 * Real.pi) := by
  set k := round ((2 * Real.pi)⁻¹ * (β - α))
  have h := AddCircle.norm_eq (p := 2 * Real.pi) (x := β - α)
  rcases abs_choice (β - α - k * (2 * Real.pi)) with h1 | h1
  · refine ⟨k, Or.inl ?_⟩
    have : gap α β = β - α - k * (2 * Real.pi) := by rw [gap, h, h1]
    linarith
  · refine ⟨-k, Or.inr ?_⟩
    have : gap α β = -(β - α - k * (2 * Real.pi)) := by rw [gap, h, h1]
    push_cast
    linarith

/-- The pair map `x ↦ (d(x, α), d(x, β))`. -/
def pairMap (F : IsometricFilling M) (α β : ℝ) (x : M) : Fin 2 → ℝ :=
  ![kuratowskiMap F x (α : Circle2Pi), kuratowskiMap F x (β : Circle2Pi)]

theorem rectIn_swap {φ x y : ℝ} (h : RectIn φ x y) : RectIn φ y x := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- The pair map covers the rectangle of its anchor spacing. -/
theorem anchorRect_subset_range_pairMap (F : IsometricFilling M) {α β : ℝ}
    (h0 : 0 < gap α β) (h1 : gap α β < Real.pi) :
    anchorRect (gap α β) ⊆ range (pairMap F α β) := by
  obtain ⟨k, hk | hk⟩ := exists_int_of_gap α β
  · have hβ : (β : Circle2Pi) = ((α + gap α β : ℝ) : Circle2Pi) := by
      have := congrArg (fun x : ℝ => (x : Circle2Pi)) hk
      rw [this, coe_add_int_mul]
    have he : pairMap F α β = anchorPair F α (gap α β) := by
      funext x
      rw [pairMap, anchorPair, hβ]
    rw [he]
    exact anchorRect_subset_range F α h0 h1
  · have hα : (α : Circle2Pi) = ((β + gap α β : ℝ) : Circle2Pi) := by
      have := congrArg (fun x : ℝ => (x : Circle2Pi)) hk
      rw [this, coe_add_int_mul]
    intro p hp
    have hp' : ![p 1, p 0] ∈ anchorRect (gap α β) := by
      change RectIn _ _ _
      simpa using rectIn_swap hp
    obtain ⟨x, hx⟩ := anchorRect_subset_range F β h0 h1 hp'
    refine ⟨x, ?_⟩
    ext i
    fin_cases i
    · change kuratowskiMap F x (α : Circle2Pi) = p 0
      rw [hα]
      have := congrFun hx 1
      simpa [anchorPair] using this
    · change kuratowskiMap F x (β : Circle2Pi) = p 1
      have := congrFun hx 0
      simpa [anchorPair] using this

/-- The rectangle area `2φ(π - φ)`. -/
def rectArea (φ : ℝ) : ℝ := 2 * φ * (Real.pi - φ)

theorem rectArea_nonneg {φ : ℝ} (h0 : 0 ≤ φ) (h1 : φ ≤ Real.pi) : 0 ≤ rectArea φ := by
  unfold rectArea
  have : 0 ≤ Real.pi - φ := by linarith
  positivity

/-- Each pair projection of the `n`-anchor image has area at least `2φ_ij(π - φ_ij)`. -/
theorem le_volume_pairProj (F : IsometricFilling M) (n : ℕ) (i j : Fin n) :
    ENNReal.ofReal (rectArea (gap (anchor n i) (anchor n j))) ≤
      volume (pairCLM i j '' range (nPointMap F n)) := by
  rcases (gap_nonneg (anchor n i) (anchor n j)).eq_or_lt with h0 | h0
  · rw [← h0, rectArea]
    simp
  rcases (gap_le_pi (anchor n i) (anchor n j)).eq_or_lt with h1 | h1
  · rw [h1, rectArea]
    simp
  rw [rectArea, ← volume_anchorRect h1]
  refine measure_mono ?_
  have he : pairCLM i j '' range (nPointMap F n) =
      range (pairMap F (anchor n i) (anchor n j)) := by
    rw [← range_comp]
    congr 1
    funext x
    rw [Function.comp_apply, pairCLM_apply]
    rfl
  rw [he]
  exact anchorRect_subset_range_pairMap F h0 h1

/-! ### The area sum -/

/-- `h(k) = 2φ(π - φ)` for `φ = ‖2πk/n‖`. -/
def hk (n : ℕ) (k : ℤ) : ℝ := rectArea ‖((2 * Real.pi * k / n : ℝ) : Circle2Pi)‖

theorem hk_add_mul (n : ℕ) [NeZero n] (k c : ℤ) : hk n (k + n * c) = hk n k := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  unfold hk
  rw [show 2 * Real.pi * ((k + n * c : ℤ) : ℝ) / n = 2 * Real.pi * (k : ℝ) / n + c * (2 * Real.pi)
    by push_cast; field_simp; try ring, coe_add_int_mul]

theorem hk_of_modEq (n : ℕ) [NeZero n] {a b : ℤ} (h : a ≡ b [ZMOD n]) : hk n a = hk n b := by
  obtain ⟨c, hc⟩ := (Int.ModEq.dvd h)
  rw [show b = a + n * c by linarith, hk_add_mul]

theorem gap_anchor (n : ℕ) (i j : Fin n) :
    rectArea (gap (anchor n i) (anchor n j)) = hk n ((j : ℤ) - (i : ℤ)) := by
  unfold hk gap anchor
  congr 3
  push_cast
  ring

theorem fin_sub_modEq (n : ℕ) [NeZero n] (i j : Fin n) :
    (((j - i : Fin n) : ℕ) : ℤ) ≡ (j : ℤ) - (i : ℤ) [ZMOD n] := by
  rw [Fin.val_sub, Int.natCast_mod]
  refine (Int.mod_modEq _ _).trans ?_
  have hi : (i : ℕ) ≤ n := i.isLt.le
  push_cast [Nat.cast_sub hi]
  exact (Int.modEq_iff_dvd).2 ⟨-1, by ring⟩

theorem row_sum (n : ℕ) [NeZero n] (i : Fin n) :
    ∑ j : Fin n, hk n ((j : ℤ) - (i : ℤ)) = ∑ k : Fin n, hk n (k : ℤ) := by
  calc ∑ j : Fin n, hk n ((j : ℤ) - (i : ℤ)) = ∑ j : Fin n, hk n (((j - i : Fin n) : ℕ) : ℤ) :=
        Finset.sum_congr rfl fun j _ => hk_of_modEq n (fin_sub_modEq n i j).symm
    _ = ∑ k : Fin n, hk n (k : ℤ) :=
        Fintype.sum_equiv (Equiv.subRight i) _ _ fun j => rfl

theorem sum_id_succ (m : ℕ) :
    ∑ k ∈ Finset.range m, ((k : ℝ) + 1) = (m : ℝ) * (m + 1) / 2 := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

theorem sum_sq_succ (m : ℕ) :
    ∑ k ∈ Finset.range m, ((k : ℝ) + 1) ^ 2 = (m : ℝ) * (m + 1) * (2 * m + 1) / 6 := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

/-- For `0 ≤ k ≤ m`, the anchor distance is `2πk/n`. -/
theorem hk_small (m k : ℕ) (hk' : k ≤ m) :
    hk (2 * m + 1) k = rectArea (2 * Real.pi * k / (2 * m + 1)) := by
  unfold hk
  congr 1
  push_cast
  rw [circle2Pi_norm_coe_of_abs_le]
  · rw [abs_of_nonneg (by positivity)]
  · rw [abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
    have : (k : ℝ) ≤ m := by exact_mod_cast hk'
    nlinarith [Real.pi_pos]

theorem hk_neg (n : ℕ) (x : ℤ) : hk n (-x) = hk n x := by
  unfold hk
  rw [show 2 * Real.pi * ((-x : ℤ) : ℝ) / n = -(2 * Real.pi * (x : ℝ) / n) by push_cast; ring,
    AddCircle.coe_neg, norm_neg]

/-- The sum over one row: `Σ_k h(k) = 2 Σ_{j=1}^m h(j)`. -/
theorem sum_hk (m : ℕ) :
    ∑ k : Fin (2 * m + 1), hk (2 * m + 1) (k : ℤ) =
      2 * ∑ k ∈ Finset.range m, hk (2 * m + 1) ((k : ℤ) + 1) := by
  have hN : NeZero (2 * m + 1) := ⟨by omega⟩
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => hk (2 * m + 1) (k : ℤ)) (2 * m + 1)]
  have hr : Finset.range (2 * m + 1) = Finset.range ((m + 1) + m) := by congr 1; ring
  rw [hr, Finset.sum_range_add, Finset.sum_range_succ']
  have h0 : hk (2 * m + 1) ((0 : ℕ) : ℤ) = 0 := by simp [hk, rectArea]
  have hrefl : ∑ k ∈ Finset.range m, hk (2 * m + 1) (((m + 1 + k : ℕ) : ℤ)) =
      ∑ k ∈ Finset.range m, hk (2 * m + 1) ((k : ℤ) + 1) := by
    have h1 : ∀ k ∈ Finset.range m, hk (2 * m + 1) (((m + 1 + k : ℕ) : ℤ)) =
        (fun j : ℕ => hk (2 * m + 1) ((j : ℤ) + 1)) (m - 1 - k) := by
      intro k hk'
      rw [Finset.mem_range] at hk'
      have e1 : (((m + 1 + k : ℕ) : ℤ)) = ((k : ℤ) - m) + ((2 * m + 1 : ℕ) : ℤ) * 1 := by
        push_cast
        ring
      rw [e1, hk_add_mul, ← hk_neg]
      have : 1 + k ≤ m := by omega
      simp only
      congr 1
      push_cast [Nat.cast_sub this, Nat.sub_sub]
      ring
    rw [Finset.sum_congr rfl h1]
    exact Finset.sum_range_reflect (fun j : ℕ => hk (2 * m + 1) ((j : ℤ) + 1)) m
  rw [hrefl, h0, add_zero]
  push_cast
  ring

/-- The row sum in closed form. -/
theorem row_closed (m : ℕ) :
    ∑ k ∈ Finset.range m, hk (2 * m + 1) ((k : ℤ) + 1) =
      2 * Real.pi ^ 2 * m * (m + 1) / (3 * (2 * m + 1)) := by
  have hterm : ∀ k ∈ Finset.range m, hk (2 * m + 1) ((k : ℤ) + 1) =
      4 * Real.pi ^ 2 / (2 * m + 1) ^ 2 *
        ((2 * m + 1) * ((k : ℝ) + 1) - 2 * ((k : ℝ) + 1) ^ 2) := by
    intro k hk'
    rw [Finset.mem_range] at hk'
    rw [show ((k : ℤ) + 1) = ((k + 1 : ℕ) : ℤ) by push_cast; ring, hk_small m (k + 1) hk',
      rectArea]
    push_cast
    field_simp
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, sum_id_succ, sum_sq_succ]
  field_simp
  ring

/-- **The area sum.** `Σ_{i,j} 2φ_ij(π - φ_ij) = (4π²/3) m (m + 1)` for `n = 2m + 1`. -/
theorem sum_rectArea (m : ℕ) :
    ∑ i : Fin (2 * m + 1), ∑ j : Fin (2 * m + 1),
        rectArea (gap (anchor (2 * m + 1) i) (anchor (2 * m + 1) j)) =
      4 * Real.pi ^ 2 / 3 * m * (m + 1) := by
  have hN : NeZero (2 * m + 1) := ⟨by omega⟩
  simp_rw [gap_anchor, row_sum, sum_hk, row_closed]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  field_simp
  ring

/-! ### Assembly -/

/-- `projSum (range q) ≥ (4π²/3) m (m + 1)`. -/
theorem le_projSum (F : IsometricFilling M) (m : ℕ) :
    ENNReal.ofReal (4 * Real.pi ^ 2 / 3 * m * (m + 1)) ≤
      projSum (range (nPointMap F (2 * m + 1))) := by
  rw [← sum_rectArea m, ENNReal.ofReal_sum_of_nonneg (fun i _ => Finset.sum_nonneg fun j _ =>
    rectArea_nonneg (gap_nonneg _ _) (gap_le_pi _ _))]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => rectArea_nonneg (gap_nonneg _ _) (gap_le_pi _ _))]
  exact Finset.sum_le_sum fun j _ => le_volume_pairProj F _ i j

/-- **The `n`-anchor bound.** For `n = 2m + 1`, every Lipschitz-parametrized filling has
`μH[2](M) ≥ 8π² m(m + 1) / (3 (2m + 1)²) = (2π²/3)(1 - 1/n²)`. -/
theorem gromov_lipschitz_nAnchor (F : LipschitzParamFilling M) (m : ℕ) :
    ENNReal.ofReal (8 * Real.pi ^ 2 * m * (m + 1) / (3 * (2 * m + 1) ^ 2)) ≤
      Measure.hausdorffMeasure 2 (univ : Set M) := by
  set n := 2 * m + 1
  haveI : NeZero n := ⟨by omega⟩
  set G := F.toIsometricFilling
  obtain ⟨K, hK⟩ := F.lipschitz_param
  have hq : LipschitzOnWith (1 * K) (nPointMap G n ∘ F.param) F.param_dom :=
    (nPointMap_lipschitzWith G n).comp_lipschitzOnWith hK
  obtain ⟨g, hg, heq⟩ := hq.extend_pi
  have himg : g '' F.param_dom = range (nPointMap G n) := by
    rw [← heq.image_eq, image_comp, F.param_surj, image_univ]
  have key := projSum_image_le hg F.isCompact_param_dom
  rw [himg] at key
  have hn : (0 : ℝ) < n := by positivity
  have hc : (0 : ℝ) < (n : ℝ) ^ 2 / 2 := by positivity
  have h1 : ENNReal.ofReal (4 * Real.pi ^ 2 / 3 * m * (m + 1)) ≤
      ENNReal.ofReal ((n : ℝ) ^ 2 / 2) * Measure.hausdorffMeasure 2 (univ : Set M) :=
    (le_projSum G m).trans (key.trans (by gcongr; exact nPointMap_hausdorffMeasure_le G n))
  have e : 8 * Real.pi ^ 2 * m * (m + 1) / (3 * (2 * m + 1) ^ 2) =
      (4 * Real.pi ^ 2 / 3 * m * (m + 1)) / ((n : ℝ) ^ 2 / 2) := by
    simp only [n]
    push_cast
    field_simp
    ring
  rw [e, ENNReal.ofReal_div_of_pos hc, ENNReal.div_le_iff (ENNReal.ofReal_pos.2 hc).ne'
    ENNReal.ofReal_ne_top]
  exact h1.trans_eq (mul_comm _ _)

/-- **The `2π²/3` bound.** Every isometric filling of the circle of length `2π` with a
Lipschitz parametrization by a compact subset of `ℝ²` has `μH[2](M) ≥ 2π²/3 ≈ 6.580`. -/
theorem gromov_lipschitz_two_pi_sq_div_three (F : LipschitzParamFilling M) :
    ENNReal.ofReal (2 * Real.pi ^ 2 / 3) ≤ Measure.hausdorffMeasure 2 (univ : Set M) := by
  set H := Measure.hausdorffMeasure 2 (univ : Set M)
  rcases eq_or_ne H ⊤ with hH | hH
  · rw [hH]
    exact le_top
  rw [← ENNReal.ofReal_toReal hH]
  refine ENNReal.ofReal_le_ofReal (le_of_not_gt fun hlt => ?_)
  set t := H.toReal
  set c := 2 * Real.pi ^ 2 / 3
  have hc : 0 < c := by positivity
  have hct : 0 < c - t := by linarith
  obtain ⟨m, hm⟩ := exists_nat_gt (c / (c - t))
  have hb : ENNReal.ofReal (8 * Real.pi ^ 2 * m * (m + 1) / (3 * (2 * m + 1) ^ 2)) ≤ H :=
    gromov_lipschitz_nAnchor F m
  rw [← ENNReal.ofReal_toReal hH, ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg] at hb
  have hm1 : (0 : ℝ) < 2 * m + 1 := by positivity
  have e : 8 * Real.pi ^ 2 * m * (m + 1) / (3 * (2 * m + 1) ^ 2) =
      c - c / (2 * m + 1) ^ 2 := by
    simp only [c]
    field_simp
    ring
  rw [e] at hb
  have h2 : c / (2 * m + 1) ^ 2 ≤ c / (2 * m + 1) := by
    apply div_le_div_of_nonneg_left hc.le hm1
    nlinarith
  have h3 : c / (2 * m + 1) < c - t := by
    rw [div_lt_iff₀ hm1]
    rw [div_lt_iff₀ hct] at hm
    nlinarith
  linarith

end NAnchor
