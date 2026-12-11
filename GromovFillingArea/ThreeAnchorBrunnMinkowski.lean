/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.BrunnMinkowski3D
public import GromovFillingArea.ThreePointEmbedding
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.Normed.Module.Convex

/-!
# Brunn–Minkowski for the three-anchor image in `ℓ^∞_3`

Two consequences of Brunn–Minkowski for compact convex bodies `K ⊆ Fin 3 → ℝ`, applied to the
closed convex hull of the three-anchor image `range (threePointMap F)`:

* **Slice concavity** (`sqrt_sliceArea_concave`): for `K_s = {y ∈ ℝ² | (s, y) ∈ K}`,
  `(1 - l) √λ₂(K_s) + l √λ₂(K_t) ≤ √λ₂(K_{(1-l)s + l t})` whenever `K_s, K_t ≠ ∅`.
  This is the planar `BrunnMinkowski.brunnMinkowski` applied to `(1-l) • K_s` and `l • K_t`,
  whose sum lies in the middle slice by convexity.
* **Tubes** (`volume_add_closedBall_rpow`): `λ(K)^{1/3} + λ(B_r)^{1/3} ≤ λ(K + B_r)^{1/3}`
  for the sup-norm ball `B_r`, from `BrunnMinkowski3D.brunnMinkowski3D`.

`threeAnchorHull_*` instantiate both for `K = closedConvexHull ℝ (range (threePointMap F))`.

## Why this does not improve `16π²/27`

Both statements are *lower* bounds on volumes or slice areas of sets built from the image `S`
of the filling. A lower bound on `μH[2](M)` needs the opposite direction: an *upper* bound on
the tube volume `λ(S + B_r) ≤ 2r · μH[2](S) + o(r)` (Minkowski content dominated by area).
That inequality fails for general compact sets, and for `1`-Lipschitz images of a filling it
is a Federer-type Minkowski-content theorem that is not available. Brunn–Minkowski on
`conv(γ₃)` only bounds the hull from below and says nothing about how much of the hull the
surface `S` covers, so it gives no area bound for `LipschitzParamFilling` beyond the
projection-covering bound `16π²/27` of `ThreeAnchorRectangle`, and it does not discharge
the covering hypotheses of `MultiShellAreaBound` / `HarmonicTorusArea`.
-/

open MeasureTheory Set
open scoped Pointwise ENNReal

@[expose] public section

noncomputable section

namespace ThreeAnchorBrunnMinkowski

/-! ### Slices of a body in `Fin 3 → ℝ` -/

/-- The slice `{y | (s, y) ∈ K}` of `K ⊆ ℝ³` at first coordinate `s`. -/
def planeSlice (K : Set (Fin 3 → ℝ)) (s : ℝ) : Set (Fin 2 → ℝ) :=
  {y | (Fin.cons s y : Fin 3 → ℝ) ∈ K}

/-- The area of a slice. -/
def sliceArea (K : Set (Fin 3 → ℝ)) (s : ℝ) : ℝ := (volume (planeSlice K s)).toReal

theorem continuous_cons (s : ℝ) : Continuous fun y : Fin 2 → ℝ => (Fin.cons s y : Fin 3 → ℝ) :=
  continuous_const.finCons continuous_id

theorem continuous_tail : Continuous fun x : Fin 3 → ℝ => (Fin.tail x : Fin 2 → ℝ) :=
  continuous_pi fun _ => continuous_apply _

theorem isCompact_planeSlice {K : Set (Fin 3 → ℝ)} (hK : IsCompact K) (s : ℝ) :
    IsCompact (planeSlice K s) :=
  (hK.image continuous_tail).of_isClosed_subset (hK.isClosed.preimage (continuous_cons s))
    fun _ hy => ⟨_, hy, Fin.tail_cons _ _⟩

theorem cons_combo (s t l : ℝ) (y y' : Fin 2 → ℝ) :
    (Fin.cons ((1 - l) * s + l * t) ((1 - l) • y + l • y') : Fin 3 → ℝ) =
      (1 - l) • (Fin.cons s y : Fin 3 → ℝ) + l • (Fin.cons t y' : Fin 3 → ℝ) := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp

/-- Convexity puts the Minkowski combination of two slices inside the middle slice. -/
theorem smul_add_smul_subset {K : Set (Fin 3 → ℝ)} (hK : Convex ℝ K) {s t l : ℝ}
    (hl0 : 0 ≤ l) (hl1 : l ≤ 1) :
    (1 - l) • planeSlice K s + l • planeSlice K t ⊆ planeSlice K ((1 - l) * s + l * t) := by
  rintro _ ⟨_, ⟨y, hy, rfl⟩, _, ⟨y', hy', rfl⟩, rfl⟩
  change (Fin.cons _ _ : Fin 3 → ℝ) ∈ K
  rw [cons_combo]
  exact hK hy hy' (by linarith) hl0 (by ring)

theorem toReal_volume_smul {c : ℝ} (hc : 0 ≤ c) (S : Set (Fin 2 → ℝ)) :
    (volume (c • S)).toReal = c ^ 2 * (volume S).toReal := by
  rw [Measure.addHaar_smul, Module.finrank_fin_fun, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _), abs_of_nonneg (pow_nonneg hc 2)]

theorem sqrt_toReal_volume_smul {c : ℝ} (hc : 0 ≤ c) (S : Set (Fin 2 → ℝ)) :
    Real.sqrt (volume (c • S)).toReal = c * Real.sqrt (volume S).toReal := by
  rw [toReal_volume_smul hc, Real.sqrt_mul (by positivity), Real.sqrt_sq hc]

/-- **`√Area` of slices is concave** along the first coordinate, for compact convex `K`. -/
theorem sqrt_sliceArea_concave {K : Set (Fin 3 → ℝ)} (hK : IsCompact K) (hKc : Convex ℝ K)
    {s t l : ℝ} (hs : (planeSlice K s).Nonempty) (ht : (planeSlice K t).Nonempty)
    (hl0 : 0 ≤ l) (hl1 : l ≤ 1) :
    (1 - l) * Real.sqrt (sliceArea K s) + l * Real.sqrt (sliceArea K t) ≤
      Real.sqrt (sliceArea K ((1 - l) * s + l * t)) := by
  have hl1' : 0 ≤ 1 - l := by linarith
  have hA := (isCompact_planeSlice hK s).smul (1 - l)
  have hB := (isCompact_planeSlice hK t).smul l
  have bm := BrunnMinkowski.brunnMinkowski hA hB (hs.smul_set) (ht.smul_set)
  rw [sqrt_toReal_volume_smul hl1', sqrt_toReal_volume_smul hl0] at bm
  have hsub : (volume ((1 - l) • planeSlice K s + l • planeSlice K t)).toReal ≤
      sliceArea K ((1 - l) * s + l * t) :=
    ENNReal.toReal_mono (isCompact_planeSlice hK _).measure_lt_top.ne
      (measure_mono (smul_add_smul_subset hKc hl0 hl1))
  rw [← Real.sqrt_sq (by positivity : 0 ≤ (1 - l) * Real.sqrt (sliceArea K s) +
    l * Real.sqrt (sliceArea K t))]
  exact Real.sqrt_le_sqrt (bm.trans hsub)

/-- **Tubular Brunn–Minkowski** in `ℓ^∞_3`. -/
theorem volume_add_closedBall_rpow {K : Set (Fin 3 → ℝ)} (hK : IsCompact K) (hKne : K.Nonempty)
    {r : ℝ} (hr : 0 ≤ r) :
    (volume K).toReal ^ (1 / 3 : ℝ) + (volume (Metric.closedBall (0 : Fin 3 → ℝ) r)).toReal ^
      (1 / 3 : ℝ) ≤ (volume (K + Metric.closedBall 0 r)).toReal ^ (1 / 3 : ℝ) :=
  BrunnMinkowski3D.brunnMinkowski3D hK (isCompact_closedBall 0 r) hKne
    (Metric.nonempty_closedBall.2 hr)

/-! ### The three-anchor hull -/

/-- The closed convex hull of a compact set in `ℝ³` is compact. -/
theorem isCompact_closedConvexHull {S : Set (Fin 3 → ℝ)} (hS : IsCompact S) :
    IsCompact (closedConvexHull ℝ S) := by
  refine Metric.isCompact_of_isClosed_isBounded isClosed_closedConvexHull ?_
  rw [closedConvexHull_eq_closure_convexHull]
  exact (isBounded_convexHull.2 hS.isBounded).closure

variable {M : Type*} [MetricSpace M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]

/-- The closed convex hull of the three-anchor image of a filling. -/
def threeAnchorHull (F : IsometricFilling M) : Set (Fin 3 → ℝ) :=
  closedConvexHull ℝ (range (threePointMap F))

theorem isCompact_threeAnchorHull (F : IsometricFilling M) :
    IsCompact (threeAnchorHull F) :=
  isCompact_closedConvexHull
    (isCompact_range (threePointMap_lipschitzWith F).continuous)

theorem convex_threeAnchorHull (F : IsometricFilling M) : Convex ℝ (threeAnchorHull F) :=
  convex_closedConvexHull

/-- Slices of the three-anchor hull have concave `√Area`. -/
theorem threeAnchorHull_sqrt_sliceArea_concave (F : IsometricFilling M) {s t l : ℝ}
    (hs : (planeSlice (threeAnchorHull F) s).Nonempty)
    (ht : (planeSlice (threeAnchorHull F) t).Nonempty) (hl0 : 0 ≤ l) (hl1 : l ≤ 1) :
    (1 - l) * Real.sqrt (sliceArea (threeAnchorHull F) s) +
        l * Real.sqrt (sliceArea (threeAnchorHull F) t) ≤
      Real.sqrt (sliceArea (threeAnchorHull F) ((1 - l) * s + l * t)) :=
  sqrt_sliceArea_concave (isCompact_threeAnchorHull F) (convex_threeAnchorHull F) hs ht hl0 hl1

/-- Tubular Brunn–Minkowski for the three-anchor hull (needs `M` nonempty). -/
theorem threeAnchorHull_tube [Nonempty M] (F : IsometricFilling M) {r : ℝ} (hr : 0 ≤ r) :
    (volume (threeAnchorHull F)).toReal ^ (1 / 3 : ℝ) +
        (volume (Metric.closedBall (0 : Fin 3 → ℝ) r)).toReal ^ (1 / 3 : ℝ) ≤
      (volume (threeAnchorHull F + Metric.closedBall 0 r)).toReal ^ (1 / 3 : ℝ) :=
  volume_add_closedBall_rpow (isCompact_threeAnchorHull F)
    ((range_nonempty _).mono subset_closedConvexHull) hr

end ThreeAnchorBrunnMinkowski
