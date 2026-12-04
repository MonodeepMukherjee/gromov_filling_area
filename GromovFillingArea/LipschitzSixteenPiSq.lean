/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.PieceAreaLowerBound
public import GromovFillingArea.LipschitzParamFilling
public import GromovFillingArea.ThreeAnchorAreaBound

/-!
# The `16π²/27` bound for Lipschitz-parametrized fillings

* `sum_volume_pairProj_le_hausdorff`, the **key inequality**. For `g : ℝ² → ℓ^∞_3`
  Lipschitz on a compact `K`,
  `Σ_k λ(π_{k+1,k+2}(g K)) ≤ (9/4) · μH[2](g K)`.
  It follows from `NearlyLinear.projSum_image_le_eta` by letting `η → 0`.
* `gromov_lipschitz_sixteen_pi_sq_div_27`: every `LipschitzParamFilling` has
  `μH[2](M) ≥ 16π²/27 ≈ 5.849`.

Unlike `gromov_rectifiable_sixteen_pi_sq_div_27`, this result assumes no area formula. The
only inputs are the Lipschitz parametrization, Rademacher's theorem and Mathlib's
change-of-variables machinery.

**Assembly.** Let `q = threePointMap` and `S = q(M) = g(dom)`, where `g = q ∘ param`.
Each `π_{k+1,k+2}(S)` has area at least `4π²/9` (`ThreeAnchorArea.le_volume_pairProj`).
So `3 · 4π²/9 ≤ (9/4) μH[2](S) ≤ (9/4) μH[2](M)`, the last step because `q` is
`1`-Lipschitz.
-/

open MeasureTheory Set NearlyLinear
open scoped NNReal ENNReal

@[expose] public section

noncomputable section

namespace NearlyLinear

theorem threeAnchor_pairProj_eq (i j : Fin 3) :
    ThreeAnchor.pairProj i j = ⇑(pairCLM i j) := by
  funext w
  rw [pairCLM_apply, pairProj_apply]
  rfl

theorem ofReal_eta_split {η : ℝ} (hη : 0 ≤ η) (V H : ℝ≥0∞) :
    ENNReal.ofReal (5 * η) * V + ENNReal.ofReal (9 / 4 + 60 * η) * H =
      ENNReal.ofReal (9 / 4) * H + ENNReal.ofReal η * (5 * V + 60 * H) := by
  rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_add (by norm_num) (by positivity),
    ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat]
  ring

theorem ofReal_mul_le_of_small {X : ℝ≥0∞} (hX : X ≠ ⊤) {ε : ℝ≥0} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 4 ∧ ENNReal.ofReal η * X ≤ ε := by
  set x := X.toReal
  have hx0 : 0 ≤ x := ENNReal.toReal_nonneg
  have hε' : (0 : ℝ) < ε := hε
  refine ⟨min (1 / 4) (ε / (x + 1)), lt_min (by norm_num) (by positivity), min_le_left _ _, ?_⟩
  rw [← ENNReal.ofReal_toReal hX, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_coe_nnreal]
  refine ENNReal.ofReal_le_ofReal ?_
  calc min (1 / 4) (ε / (x + 1)) * x ≤ ε / (x + 1) * x :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) hx0
    _ ≤ ε := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        nlinarith

/-- `projSum (g K) ≤ (9/4) μH[2](g K)` for globally Lipschitz `g`. -/
theorem projSum_image_le {g : (Fin 2 → ℝ) → Fin 3 → ℝ} {C : ℝ≥0} (hg : LipschitzWith C g)
    {K : Set (Fin 2 → ℝ)} (hK : IsCompact K) :
    projSum (g '' K) ≤ ENNReal.ofReal (9 / 4) * Measure.hausdorffMeasure 2 (g '' K) := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε hb => ?_
  set H := Measure.hausdorffMeasure 2 (g '' K)
  have hH : H ≠ ⊤ := by
    intro h
    rw [h, ENNReal.mul_top (ENNReal.ofReal_pos.2 (by norm_num)).ne'] at hb
    exact lt_irrefl _ hb
  have hV : volume K ≠ ⊤ := hK.measure_lt_top.ne
  have hX : 5 * volume K + 60 * H ≠ ⊤ := by
    refine ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (by norm_num) hV,
      ENNReal.mul_ne_top (by norm_num) hH⟩
  obtain ⟨η, hη0, hη1, hηX⟩ := ofReal_mul_le_of_small hX hε
  calc projSum (g '' K)
      ≤ ENNReal.ofReal (5 * η) * volume K + ENNReal.ofReal (9 / 4 + 60 * η) * H :=
        projSum_image_le_eta hg hK hη0 hη1
    _ = ENNReal.ofReal (9 / 4) * H + ENNReal.ofReal η * (5 * volume K + 60 * H) :=
        ofReal_eta_split hη0.le _ _
    _ ≤ ENNReal.ofReal (9 / 4) * H + ε := by gcongr

/-- **Key inequality.** For `g : ℝ² → ℓ^∞_3` Lipschitz on a compact `K`,
`Σ_k λ(π_{k+1,k+2}(g K)) ≤ (9/4) · μH[2](g K)`. -/
theorem sum_volume_pairProj_le_hausdorff {g : (Fin 2 → ℝ) → Fin 3 → ℝ} {C : ℝ≥0}
    {K : Set (Fin 2 → ℝ)} (hg : LipschitzOnWith C g K) (hK : IsCompact K) :
    ∑ k : Fin 3, volume (ThreeAnchor.pairProj (k + 1) (k + 2) '' (g '' K)) ≤
      ENNReal.ofReal (9 / 4) * Measure.hausdorffMeasure 2 (g '' K) := by
  obtain ⟨G, hG, heq⟩ := hg.extend_pi
  rw [heq.image_eq]
  simp only [threeAnchor_pairProj_eq]
  exact projSum_image_le hG hK

end NearlyLinear

open NearlyLinear in
/-- **Bridge to `RectifiableIsometricFilling`.** The two halves of its `area_formula` field are
only ever used together, as `Σ_k λ(π_k (range f)) ≤ (9/4) μH[2](range f)` for Lipschitz
`f : M → ℓ^∞_3`. For a `LipschitzParamFilling` this consequence is a theorem. -/
theorem LipschitzParamFilling.sum_volume_pairProj_range_le {M : Type*} [MetricSpace M]
    [CompactSpace M] [MeasurableSpace M] [BorelSpace M] (F : LipschitzParamFilling M)
    {f : M → Fin 3 → ℝ} {C : ℝ≥0} (hf : LipschitzWith C f) :
    ∑ k : Fin 3, volume (ThreeAnchor.pairProj (k + 1) (k + 2) '' range f) ≤
      ENNReal.ofReal (9 / 4) * Measure.hausdorffMeasure 2 (range f) := by
  obtain ⟨K, hK⟩ := F.lipschitz_param
  have h := sum_volume_pairProj_le_hausdorff (hf.comp_lipschitzOnWith hK) F.isCompact_param_dom
  rwa [image_comp, F.param_surj, image_univ] at h

open ThreeAnchorArea LipschitzParamFilling in
/-- **The `16π²/27` bound for Lipschitz-parametrized fillings.** Every isometric filling of
the circle of length `2π` that admits a Lipschitz parametrization by a compact subset of `ℝ²`
has `μH[2](M) ≥ 16π²/27 ≈ 5.849`. No area-formula hypothesis is assumed. -/
theorem gromov_lipschitz_sixteen_pi_sq_div_27 {M : Type*} [MetricSpace M] [CompactSpace M]
    [MeasurableSpace M] [BorelSpace M] (F : LipschitzParamFilling M) :
    ENNReal.ofReal (16 * Real.pi ^ 2 / 27) ≤
      MeasureTheory.Measure.hausdorffMeasure 2 (Set.univ : Set M) := by
  set G := F.toIsometricFilling
  obtain ⟨C, hC⟩ := lipschitzOnWith_threeParam F
  have key := sum_volume_pairProj_le_hausdorff hC F.isCompact_param_dom
  rw [image_threeParam] at key
  set c := ENNReal.ofReal (4 * Real.pi ^ 2 / 9)
  have h3 : ENNReal.ofReal (9 / 4) * ENNReal.ofReal (16 * Real.pi ^ 2 / 27) ≤
      ENNReal.ofReal (9 / 4) * Measure.hausdorffMeasure 2 (univ : Set M) := by
    rw [ofReal_arith]
    calc 3 * c = ∑ _k : Fin 3, c := by simp [Finset.sum_const]
      _ ≤ ∑ k : Fin 3, volume (ThreeAnchor.pairProj (k + 1) (k + 2) ''
            range (threePointMap G)) :=
          Finset.sum_le_sum fun k _ => le_volume_pairProj G k
      _ ≤ ENNReal.ofReal (9 / 4) * Measure.hausdorffMeasure 2 (range (threePointMap G)) := key
      _ ≤ ENNReal.ofReal (9 / 4) * Measure.hausdorffMeasure 2 (univ : Set M) := by
          gcongr
          exact threePointMap_hausdorffMeasure_le G
  have hinv : ∀ x : ENNReal,
      x = ENNReal.ofReal (4 / 9) * (ENNReal.ofReal (9 / 4) * x) := by
    intro x
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  calc ENNReal.ofReal (16 * Real.pi ^ 2 / 27)
      = ENNReal.ofReal (4 / 9) * (ENNReal.ofReal (9 / 4) *
          ENNReal.ofReal (16 * Real.pi ^ 2 / 27)) := hinv _
    _ ≤ ENNReal.ofReal (4 / 9) * (ENNReal.ofReal (9 / 4) *
          Measure.hausdorffMeasure 2 (univ : Set M)) := by gcongr
    _ = Measure.hausdorffMeasure 2 (univ : Set M) := (hinv _).symm

end
