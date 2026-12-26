/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.LeftInvariantSU2
public import GromovFillingArea.OrientableSurface
public import GromovFillingArea.SphericalFilling

/-!
# The filling area bound in `SU(2)` with a left-invariant metric

Give `SU(2)` any left-invariant Riemannian metric, for example a squashed metric
`l₀² ω₀² + l₁² ω₁² + l₂² ω₂²`, and let `d` be its distance (see `LeftInvariantSU2`). Let `c` be a
great circle of `S³ = SU(2)`, parametrised by the circle of length `2π`.

## Results

* `eight_le_muH_range`, **the area bound**. Suppose `d` does not shorten the circle:
  `dist θ φ ≤ d (c θ) (c φ)` for all `θ, φ`. Let `f : S → SU(2)` be a continuous map on a compact
  space with boundary values `c`, such that the boundary circle is not a retract of `S`. Then
  `8 ≤ μH[2] (f S)`, which is `Area ≥ 2π` in Mathlib's normalization.
* `eight_le_muH_of_orientable_surface`, **the bound for surfaces of every genus**. Let `M` be a
  compact orientable `C¹` surface with a continuous Riemannian metric, whose boundary is an
  isometric copy of the circle. If `M` maps to `SU(2)` without increasing distances and its
  boundary goes to `c`, then `Area M ≥ 2π`. There is no topological assumption (see
  `OrientableSurface`).
* `eight_le_muH_range_of_mem_squares`: the bound for surfaces that need not be orientable. They
  enter through the relation of the fundamental group, as in `TopologicalSurfaceFilling`.
* `ofReal_le_muH_range`, the scale-invariant form: if `m * dist θ φ ≤ d (c θ) (c φ)`, then
  `Area ≥ 2π m²`. `SU2AreaBound` has a sharper bound without a condition on distances.
* `eight_le_muH_of_lipschitz`: the bound for fillings with their own metric that map to `SU(2)`
  without increasing distances.
* `isometry_greatCircle_iff`: `c` is isometric exactly when it has unit speed and the metric is at
  least the round metric. `isometry_eulerLoop_pi_div_two_iff`: for the loop `α ↦ (α, π/2, 0)` in
  Euler angles this means `l₀ = 1`, `l₁ ≥ 1` and `l₂ ≥ 1`.
* `eight_le_muH_range_euler`: the area bound for squashed metrics and loops in Euler angles.
  `ofReal_le_muH_range_euler` is the bound `2π min (l₀, l₁, l₂)²` without any condition
  (`SU2AreaBound` improves it to `2π min (l₀ l₁, l₀ l₂, l₁ l₂)`), and `norm_sq_mfderiv_euler`
  writes the squashed metric in these coordinates.

## Proof

1. The antipode `-x` lies on every great circle through `x`. So `d (c 0) (c π) ≥ π` forces the
   metric to be at least the round metric in every direction, not only along `c`.
2. Hence `d` is at least the angle, and the identity map to the round sphere does not increase
   distances or areas.
3. In the round sphere the bound is `SphericalFilling.eight_le_muH_of_angle_le`.

## Scope

The condition on `c` refers to the distance of `SU(2)`. A surface in `SU(2)` with its own path
metric can satisfy Gromov's condition although `c` has shortcuts in `SU(2)` outside the surface.
`SU2AreaBound` covers part of that case.
-/

open MeasureTheory Metric Set InnerProductGeometry LeftInvariantSU2 LeftInvariantSU2.SU2
open scoped ENNReal Quaternion Manifold ContDiff Bundle

@[expose] public section

noncomputable section

namespace SU2Filling

variable {A : V3 ≃L[ℝ] V3}

instance : MeasurableSpace (SU2 A) := borel _
instance : BorelSpace (SU2 A) := ⟨rfl⟩

/-! ### Great circles -/

theorem periodic_greatLine (x : SU2 A) {u : V3} (hu : ‖u‖ = 1) :
    Function.Periodic (greatLine x hu) (2 * Real.pi) := fun t =>
  val_injective (by rw [val_greatLine, val_greatLine, periodic_expQ u t])

/-- The great circle `t ↦ x exp (t u)`, parametrised by the circle of length `2π`. -/
def greatCircle (x : SU2 A) {u : V3} (hu : ‖u‖ = 1) : Circle2Pi → SU2 A :=
  (periodic_greatLine x hu).lift

theorem greatCircle_coe (x : SU2 A) {u : V3} (hu : ‖u‖ = 1) (t : ℝ) :
    greatCircle x hu (t : Circle2Pi) = greatLine x hu t := rfl

theorem greatCircle_zero (x : SU2 A) {u : V3} (hu : ‖u‖ = 1) : greatCircle x hu 0 = x :=
  greatLine_zero x hu

theorem greatLine_add (x : SU2 A) {u : V3} (hu : ‖u‖ = 1) (s t : ℝ) :
    greatLine x hu (s + t) = greatLine (greatLine x hu s) hu t :=
  val_injective (by simp only [val_greatLine]; rw [expQ_add hu, mul_assoc])

theorem val_greatCircle_coe (x : SU2 A) {u : V3} (hu : ‖u‖ = 1) (t : ℝ) :
    (greatCircle x hu (t : Circle2Pi) : ℍ) =
      Real.cos t • (x : ℍ) + Real.sin t • ((x : ℍ) * ofVec u) := by
  rw [greatCircle_coe, val_greatLine, expQ, mul_add, mul_smul_comm, Quaternion.mul_coe_eq_smul]

theorem val_greatCircle_pi (x : SU2 A) {u : V3} (hu : ‖u‖ = 1) :
    (greatCircle x hu (Real.pi : Circle2Pi) : ℍ) = -x := by
  rw [val_greatCircle_coe]
  simp

theorem norm_ofVec {u : V3} (hu : ‖u‖ = 1) : ‖ofVec u‖ = 1 := by
  rw [← norm_imVec (ofVec_re u), imVec_ofVec, hu]

theorem ofVec_imVec {a : ℍ} (ha : a.re = 0) : ofVec (imVec a) = a := by
  ext <;> simp [ha]

theorem norm_mul_ofVec (x : SU2 A) {u : V3} (hu : ‖u‖ = 1) : ‖(x : ℍ) * ofVec u‖ = 1 := by
  rw [norm_mul, norm_val, norm_ofVec hu, one_mul]

theorem inner_mul_ofVec (x : SU2 A) (u : V3) : inner ℝ (x : ℍ) ((x : ℍ) * ofVec u) = 0 := by
  rw [← re_star_mul, ← mul_assoc, star_val_mul_val, one_mul, ofVec_re]

/-- **Every great circle of `S³` has the form `x exp (t u)`.** -/
theorem exists_greatCircle_eq {e₁ e₂ : ℍ} (h₁ : ‖e₁‖ = 1) (h₂ : ‖e₂‖ = 1)
    (h : inner ℝ e₁ e₂ = 0) : ∃ (x : SU2 A) (u : V3) (hu : ‖u‖ = 1), ∀ t : ℝ,
      (greatCircle x hu (t : Circle2Pi) : ℍ) = Real.cos t • e₁ + Real.sin t • e₂ := by
  have hre : (star e₁ * e₂).re = 0 := by rw [re_star_mul, h]
  have hu : ‖imVec (star e₁ * e₂)‖ = 1 := by
    rw [norm_imVec hre, norm_mul, norm_star, h₁, h₂, one_mul]
  refine ⟨mk e₁ h₁, imVec (star e₁ * e₂), hu, fun t => ?_⟩
  have h3 := val_mul_star_val (mk e₁ h₁ : SU2 A)
  rw [val_mk] at h3
  rw [val_greatCircle_coe, val_mk, ofVec_imVec hre, ← mul_assoc, h3, one_mul]

/-- The angle between points of a great circle is their distance in the circle. -/
theorem angle_greatCircle (x : SU2 A) {u : V3} (hu : ‖u‖ = 1) (θ φ : Circle2Pi) :
    angle (greatCircle x hu θ : ℍ) (greatCircle x hu φ) = dist θ φ :=
  SphericalFilling.angle_great_circle (norm_val x) (norm_mul_ofVec x hu) (inner_mul_ofVec x u)
    (c := fun θ => (greatCircle x hu θ : ℍ)) (val_greatCircle_coe x hu) θ φ

theorem dist_zero_coe {s : ℝ} (hs : |s| ≤ Real.pi) :
    dist (0 : Circle2Pi) (s : Circle2Pi) = |s| := by
  rw [dist_comm, dist_zero_right, circle2Pi_norm_coe_of_abs_le s hs]

theorem dist_greatCircle_add_le (x : SU2 A) {u : V3} (hu : ‖u‖ = 1) (θ : Circle2Pi) {s : ℝ}
    (hs : 0 ≤ s) :
    dist (greatCircle x hu θ) (greatCircle x hu (θ + (s : Circle2Pi))) ≤ s * ‖A u‖ := by
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective θ
  change dist (greatCircle x hu (t : Circle2Pi)) (greatCircle x hu ((t + s : ℝ) : Circle2Pi)) ≤ _
  rw [greatCircle_coe, greatCircle_coe, greatLine_add]
  exact dist_greatLine_le _ hu hs

/-! ### When does a great circle keep its distances? -/

/-- **A great circle keeps its distances up to the factor `m` exactly when the metric is at least
`m²` times the round metric**, in every direction. -/
theorem forall_mul_dist_le_iff (x : SU2 A) {u : V3} (hu : ‖u‖ = 1) {m : ℝ} (hm : 0 ≤ m) :
    (∀ θ φ, m * dist θ φ ≤ dist (greatCircle x hu θ) (greatCircle x hu φ)) ↔
      ∀ v, m * ‖v‖ ≤ ‖A v‖ := by
  refine ⟨fun h => ?_, fun h θ φ => ?_⟩
  · have h1 := h 0 (Real.pi : Circle2Pi)
    rw [greatCircle_zero, dist_zero_coe (abs_of_pos Real.pi_pos).le, abs_of_pos Real.pi_pos] at h1
    exact mul_norm_le_of_mul_pi_le_dist_antipode (val_greatCircle_pi x hu) h1
  · have h1 := mul_angle_le_dist hm h (greatCircle x hu θ) (greatCircle x hu φ)
    rwa [angle_greatCircle] at h1

/-- **A great circle is isometric to the circle of length `2π`** exactly when it has unit speed and
the metric is at least the round metric in every direction. -/
theorem isometry_greatCircle_iff (x : SU2 A) {u : V3} (hu : ‖u‖ = 1) :
    Isometry (greatCircle x hu) ↔ ‖A u‖ = 1 ∧ ∀ v, ‖v‖ ≤ ‖A v‖ := by
  have hiff := forall_mul_dist_le_iff x hu zero_le_one
  simp only [one_mul] at hiff
  constructor
  · intro h
    have hA := hiff.1 fun θ φ => (h.dist_eq θ φ).ge
    refine ⟨le_antisymm (norm_le_one_of_dist_greatLine_le hA x hu fun s hs0 hs1 => ?_)
      (hu.symm.trans_le (hA u)), hA⟩
    have h1 := h.dist_eq (0 : Circle2Pi) (s : Circle2Pi)
    have h2 : |s| ≤ Real.pi := by rw [abs_of_pos hs0]; linarith [Real.two_le_pi]
    rw [greatCircle_zero, dist_zero_coe h2, abs_of_pos hs0, greatCircle_coe] at h1
    exact h1.le
  · rintro ⟨h1, hA⟩
    refine Isometry.of_dist_eq fun θ φ => le_antisymm ?_ (hiff.2 hA θ φ)
    obtain ⟨s, ⟨hs1, hs2⟩, hs⟩ := circle2Pi_exists_rep_Ioc (φ - θ)
    have hd : dist θ φ = |s| := by
      rw [dist_comm, dist_eq_norm, ← hs, circle2Pi_norm_coe_of_abs_le s (abs_le.2 ⟨hs1.le, hs2⟩)]
    rcases le_total 0 s with h0 | h0
    · have h2 := dist_greatCircle_add_le x hu θ h0
      rwa [hs, add_sub_cancel, h1, mul_one, ← abs_of_nonneg h0, ← hd] at h2
    · have h2 := dist_greatCircle_add_le x hu φ (neg_nonneg.2 h0)
      rwa [AddCircle.coe_neg, hs, neg_sub, add_sub_cancel, h1, mul_one, ← abs_of_nonpos h0,
        ← hd, dist_comm] at h2

/-! ### Comparison with the round sphere -/

/-- The round `SU(2)`: the unit sphere of `ℍ` with the angle as distance (`dist_eq_angle`). -/
abbrev Round := SU2 (ContinuousLinearEquiv.refl ℝ V3)

/-- The identity map from `SU(2)` with a left-invariant metric to the round `SU(2)`. -/
def toRound (q : SU2 A) : Round := mk q (norm_val q)

/-- If the metric is at least `m²` times the round metric, then `toRound` is `1/m`-Lipschitz. -/
theorem lipschitzWith_toRound {m : ℝ} (hm : 0 < m) (hA : ∀ v, m * ‖v‖ ≤ ‖A v‖) :
    LipschitzWith m⁻¹.toNNReal (toRound : SU2 A → Round) := by
  refine LipschitzWith.of_dist_le_mul fun p q => ?_
  rw [Real.coe_toNNReal _ (inv_nonneg.2 hm.le), dist_eq_angle, inv_mul_eq_div, le_div_iff₀' hm]
  exact mul_angle_le_dist hm.le hA p q

section Filling

variable {S : Type*} [TopologicalSpace S] [CompactSpace S]

/-- The area bound in the round metric. -/
theorem eight_le_muH_range_round {x : Round} {u : V3} (hu : ‖u‖ = 1) {f : S → Round}
    (hf : Continuous f) (ι : Circle2Pi → S) (hbd : ∀ θ, f (ι θ) = greatCircle x hu θ)
    (hr : ¬ ∃ r : S → Circle2Pi, Continuous r ∧ ∀ θ, r (ι θ) = θ) :
    (8 : ℝ≥0∞) ≤ μH[2] (range f) := by
  have : CompactSpace (range f) := isCompact_iff_compactSpace.1 (isCompact_range hf)
  have h := SphericalFilling.eight_le_muH_of_angle_le (M := range f) (norm_val x)
    (norm_mul_ofVec x hu) (inner_mul_ofVec x u) (f := fun p => ((p : Round) : ℍ))
    (fun p => norm_val _) (fun p q => (dist_eq_angle (p : Round) q).ge)
    (fun θ => ⟨greatCircle x hu θ, ι θ, hbd θ⟩) ?_ (val_greatCircle_coe x hu) ?_
  · have h1 := (isometry_subtype_coe (s := range f)).hausdorffMeasure_image (d := 2)
      (Or.inl zero_le_two) univ
    rw [image_univ, Subtype.range_coe] at h1
    rwa [h1]
  · refine LipschitzWith.of_dist_le_mul fun θ φ => ?_
    rw [NNReal.coe_one, one_mul, Subtype.dist_eq, dist_eq_angle, angle_greatCircle]
  · rintro ⟨r, hrc, hr'⟩
    refine hr ⟨fun p => r ⟨f p, p, rfl⟩, hrc.comp (hf.subtype_mk _), fun θ => ?_⟩
    simp only [hbd]
    exact hr' θ

/-- **The area bound without a condition on distances.** If the metric is at least `m²` times the
round metric, then every filling of a great circle in `SU(2)` has area at least `2π m²`. -/
theorem ofReal_le_muH_range_of_mul_norm_le {x : SU2 A} {u : V3} {hu : ‖u‖ = 1} {m : ℝ}
    (hm : 0 ≤ m) (hA : ∀ v, m * ‖v‖ ≤ ‖A v‖) {f : S → SU2 A} (hf : Continuous f)
    (ι : Circle2Pi → S) (hbd : ∀ θ, f (ι θ) = greatCircle x hu θ)
    (hr : ¬ ∃ r : S → Circle2Pi, Continuous r ∧ ∀ θ, r (ι θ) = θ) :
    ENNReal.ofReal (8 * m ^ 2) ≤ μH[2] (range f) := by
  rcases hm.eq_or_lt with rfl | hm'
  · simp
  have hL := lipschitzWith_toRound hm' hA
  have hbd' : ∀ θ, toRound (f (ι θ)) = greatCircle (toRound x) hu θ := fun θ => by
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective θ
    rw [hbd]
    rfl
  have h1 := eight_le_muH_range_round hu (hL.continuous.comp hf) ι hbd' hr
  rw [range_comp] at h1
  have h2 := h1.trans (hL.hausdorffMeasure_image_le (d := 2) zero_le_two (range f))
  rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
  have h3 : (m⁻¹.toNNReal : ℝ≥0∞) ^ (2 : ℝ) = ENNReal.ofReal (m⁻¹ ^ 2) := by
    rw [ENNReal.rpow_ofNat, ENNReal.ofReal_pow (inv_nonneg.2 hm)]
    rfl
  rw [h3] at h2
  calc 8 * ENNReal.ofReal (m ^ 2)
      ≤ ENNReal.ofReal (m⁻¹ ^ 2) * μH[2] (range f) * ENNReal.ofReal (m ^ 2) := by gcongr
    _ = μH[2] (range f) := by
        rw [mul_right_comm, ← ENNReal.ofReal_mul (by positivity), ← mul_pow,
          inv_mul_cancel₀ hm'.ne', one_pow, ENNReal.ofReal_one, one_mul]

/-! ### Main results -/

variable {x : SU2 A} {u : V3} {hu : ‖u‖ = 1}

/-- **The area bound, scale-invariant form.** If a great circle keeps its distances in `SU(2)` up
to the factor `m`, then every filling of it in `SU(2)` has area at least `2π m²`. -/
theorem ofReal_le_muH_range {m : ℝ} (hm : 0 ≤ m)
    (hc : ∀ θ φ, m * dist θ φ ≤ dist (greatCircle x hu θ) (greatCircle x hu φ)) {f : S → SU2 A}
    (hf : Continuous f) (ι : Circle2Pi → S) (hbd : ∀ θ, f (ι θ) = greatCircle x hu θ)
    (hr : ¬ ∃ r : S → Circle2Pi, Continuous r ∧ ∀ θ, r (ι θ) = θ) :
    ENNReal.ofReal (8 * m ^ 2) ≤ μH[2] (range f) :=
  ofReal_le_muH_range_of_mul_norm_le hm ((forall_mul_dist_le_iff x hu hm).1 hc) hf ι hbd hr

/-- **The filling area bound in `SU(2)`.** Let `SU(2)` carry any left-invariant Riemannian metric,
with distance `d`, and let `c` be a great circle with `dist θ φ ≤ d (c θ) (c φ)` for all `θ, φ`
(for example, `c` is isometric). Let `S` be a compact space and `ι` a circle in `S` that is not a
retract of `S`. If `f : S → SU(2)` is continuous and `f (ι θ) = c θ`, then `8 ≤ μH[2] (f S)`: the
area of `f S` is at least `2π`. -/
theorem eight_le_muH_range
    (hc : ∀ θ φ, dist θ φ ≤ dist (greatCircle x hu θ) (greatCircle x hu φ)) {f : S → SU2 A}
    (hf : Continuous f) (ι : Circle2Pi → S) (hbd : ∀ θ, f (ι θ) = greatCircle x hu θ)
    (hr : ¬ ∃ r : S → Circle2Pi, Continuous r ∧ ∀ θ, r (ι θ) = θ) :
    (8 : ℝ≥0∞) ≤ μH[2] (range f) := by
  simpa using ofReal_le_muH_range zero_le_one (by simpa only [one_mul] using hc) hf ι hbd hr

/-- **The filling area bound in `SU(2)`, with the great circle written out.** Here `c` is the great
circle `cos t • e₁ + sin t • e₂` through any two orthonormal quaternions. -/
theorem eight_le_muH_range_of_great_circle {e₁ e₂ : ℍ} (h₁ : ‖e₁‖ = 1) (h₂ : ‖e₂‖ = 1)
    (h : inner ℝ e₁ e₂ = 0) {c : Circle2Pi → SU2 A}
    (hc : ∀ t : ℝ, (c (t : Circle2Pi) : ℍ) = Real.cos t • e₁ + Real.sin t • e₂)
    (hd : ∀ θ φ, dist θ φ ≤ dist (c θ) (c φ)) {f : S → SU2 A} (hf : Continuous f)
    (ι : Circle2Pi → S) (hbd : ∀ θ, f (ι θ) = c θ)
    (hr : ¬ ∃ r : S → Circle2Pi, Continuous r ∧ ∀ θ, r (ι θ) = θ) :
    (8 : ℝ≥0∞) ≤ μH[2] (range f) := by
  obtain ⟨x, u, hu, hx⟩ := exists_greatCircle_eq (A := A) h₁ h₂ h
  have e : c = greatCircle x hu := funext fun θ => by
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective θ
    exact val_injective ((hc t).trans (hx t).symm)
  subst e
  exact eight_le_muH_range hd hf ι hbd hr

/-- **The filling area bound in `SU(2)`, in every genus.** Here `S` is a compact surface with
boundary circle `ι`, orientable or not. Its boundary is a product of commutators or of squares in
the fundamental group (see `TopologicalSurfaceFilling`), which is all that the proof uses. -/
theorem eight_le_muH_range_of_mem_squares
    (hc : ∀ θ φ, dist θ φ ≤ dist (greatCircle x hu θ) (greatCircle x hu φ)) {f : S → SU2 A}
    (hf : Continuous f) (ι : Circle2Pi → S) (hι : Continuous ι)
    (hbd : ∀ θ, f (ι θ) = greatCircle x hu θ)
    (hrel : TopologicalSurfaceFilling.boundaryClass ι hι ∈
      TopologicalSurfaceFilling.squares (FundamentalGroup S (ι 0))) :
    (8 : ℝ≥0∞) ≤ μH[2] (range f) :=
  eight_le_muH_range hc hf ι hbd (TopologicalSurfaceFilling.no_retraction_of_mem_squares ι hι hrel)

/-- **Fillings with their own metric.** The bound holds for the area of a filling `M` itself if `M`
maps to `SU(2)` without increasing distances, for example a surface in `SU(2)` with its path
metric. -/
theorem eight_le_muH_of_lipschitz {M : Type*} [MetricSpace M] [CompactSpace M]
    [MeasurableSpace M] [BorelSpace M]
    (hc : ∀ θ φ, dist θ φ ≤ dist (greatCircle x hu θ) (greatCircle x hu φ)) {f : M → SU2 A}
    (hf : LipschitzWith 1 f) (ι : Circle2Pi → M) (hbd : ∀ θ, f (ι θ) = greatCircle x hu θ)
    (hr : ¬ ∃ r : M → Circle2Pi, Continuous r ∧ ∀ θ, r (ι θ) = θ) :
    (8 : ℝ≥0∞) ≤ μH[2] (univ : Set M) := by
  refine (eight_le_muH_range hc hf.continuous ι hbd hr).trans ?_
  rw [← image_univ]
  simpa using hf.hausdorffMeasure_image_le (d := 2) zero_le_two univ

/-- **Gromov's conjecture for isometric fillings that map to `SU(2)`** without increasing
distances. -/
theorem eight_le_muH_of_isometricFilling {M : Type*} [MetricSpace M] [CompactSpace M]
    [MeasurableSpace M] [BorelSpace M] (F : IsometricFilling M)
    (hc : ∀ θ φ, dist θ φ ≤ dist (greatCircle x hu θ) (greatCircle x hu φ)) {f : M → SU2 A}
    (hf : LipschitzWith 1 f) (hbd : ∀ θ, f (F.ι θ) = greatCircle x hu θ) :
    (8 : ℝ≥0∞) ≤ μH[2] (univ : Set M) :=
  eight_le_muH_of_lipschitz hc hf F.ι hbd F.no_boundary_retraction

open SurfaceOrientation in
/-- **The filling area bound for surfaces of every genus that map to `SU(2)`.** Let `M` be a
compact orientable `C¹` surface with a continuous Riemannian metric, whose boundary is an isometric
copy `ι` of the circle of length `2π`. Let `f : M → SU(2)` be a map that does not increase
distances, for example the inclusion of a surface with its path metric. Suppose that `f` takes the
boundary to a great circle, and that the distance of `SU(2)` does not shorten this circle. Then the
area of `M` is at least `2π`. -/
theorem eight_le_muH_of_orientable_surface {M : Type*} [MetricSpace M] [CompactSpace M]
    [MeasurableSpace M] [BorelSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
    [IsManifold (𝓡∂ 2) 1 M] [Bundle.RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ 2) x)]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) (fun x : M ↦ TangentSpace (𝓡∂ 2) x)]
    [IsRiemannianManifold (𝓡∂ 2) M] (hor : IsOrientable M) {ι : Circle2Pi → M} (hι : Isometry ι)
    (hbd : (𝓡∂ 2).boundary M = range ι) {f : M → SU2 A} (hf : LipschitzWith 1 f) {e₁ e₂ : ℍ}
    (h₁ : ‖e₁‖ = 1) (h₂ : ‖e₂‖ = 1) (h : inner ℝ e₁ e₂ = 0)
    (hc : ∀ t : ℝ, (f (ι (t : Circle2Pi)) : ℍ) = Real.cos t • e₁ + Real.sin t • e₂)
    (hd : ∀ θ φ, dist θ φ ≤ dist (f (ι θ)) (f (ι φ))) :
    (8 : ℝ≥0∞) ≤ μH[2] (univ : Set M) := by
  refine (eight_le_muH_range_of_great_circle h₁ h₂ h hc hd hf.continuous ι (fun _ => rfl)
    (OrientableSurface.no_retraction hor hι hbd)).trans ?_
  rw [← image_univ]
  simpa using hf.hausdorffMeasure_image_le (d := 2) zero_le_two univ

/-! ### The hypotheses are satisfiable -/

theorem norm_sq_coe_add_ofVec (r : ℝ) (v : V3) :
    ‖(r : ℍ) + ofVec v‖ ^ 2 = r ^ 2 + ‖v‖ ^ 2 := by
  rw [norm_sq_quaternion, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp
  ring

/-- The great hemisphere of the points `a x + b x u + c x w` with `c ≥ 0`. Its boundary is the
great circle `x exp (t u)`. -/
def hemisphere (x : SU2 A) {u w : V3} (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) (huw : inner ℝ u w = 0)
    (p : Hemisphere.Hemi) : SU2 A :=
  mk ((x : ℍ) * ((p.1 0 : ℍ) + ofVec (p.1 1 • u + p.1 2 • w))) (by
    refine Hemisphere.eq_one_of_sq (norm_nonneg _) ?_
    have h := Hemisphere.norm_sq_E3 p.1
    rw [p.2.1] at h
    rw [norm_mul, norm_val, one_mul, norm_sq_coe_add_ofVec, norm_add_sq_real, norm_smul,
      norm_smul, hu, hw, real_inner_smul_left, real_inner_smul_right, huw]
    simp only [Real.norm_eq_abs, mul_one, sq_abs, mul_zero, add_zero]
    linarith)

theorem continuous_hemisphere (x : SU2 A) {u w : V3} (hu : ‖u‖ = 1) (hw : ‖w‖ = 1)
    (huw : inner ℝ u w = 0) : Continuous (hemisphere x hu hw huw) := by
  have h : ∀ i, Continuous fun p : Hemisphere.Hemi => p.1 i := fun i =>
    (EuclideanSpace.proj i).continuous.comp Hemisphere.Hemi.continuous_val
  refine Continuous.subtype_mk ?_ _
  refine continuous_const.mul (Continuous.add ?_ ?_)
  · exact (Algebra.linearMap ℝ ℍ).toContinuousLinearMap.continuous.comp (h 0)
  · exact ofVec.continuous.comp (((h 1).smul continuous_const).add ((h 2).smul continuous_const))

/-- The boundary of the great hemisphere is the great circle `x exp (t u)`. -/
theorem hemisphere_ι (x : SU2 A) {u w : V3} (hu : ‖u‖ = 1) (hw : ‖w‖ = 1)
    (huw : inner ℝ u w = 0) (θ : Circle2Pi) :
    hemisphere x hu hw huw (Hemisphere.ι θ) = greatCircle x hu θ := by
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective θ
  refine val_injective ?_
  refine Eq.trans ?_ (val_greatCircle_coe x hu t).symm
  have h0 : (Hemisphere.ι (t : Circle2Pi)).1 0 = Real.cos t := by
    simp [Hemisphere.ι, Hemisphere.lift, Hemisphere.toCircle_coe, Complex.exp_ofReal_mul_I_re]
  have h1 : (Hemisphere.ι (t : Circle2Pi)).1 1 = Real.sin t := by
    simp [Hemisphere.ι, Hemisphere.lift, Hemisphere.toCircle_coe, Complex.exp_ofReal_mul_I_im]
  have h2 : (Hemisphere.ι (t : Circle2Pi)).1 2 = 0 := by simp [Hemisphere.ι, Hemisphere.lift]
  change (x : ℍ) * (((Hemisphere.ι (t : Circle2Pi)).1 0 : ℍ) +
    ofVec ((Hemisphere.ι (t : Circle2Pi)).1 1 • u + (Hemisphere.ι (t : Circle2Pi)).1 2 • w)) = _
  rw [h0, h1, h2, zero_smul, add_zero, map_smul, mul_add, mul_smul_comm,
    Quaternion.mul_coe_eq_smul]

/-- The hypotheses of `eight_le_muH_range` are satisfiable: great hemispheres fill the great
circle. -/
theorem eight_le_muH_range_hemisphere
    (hc : ∀ θ φ, dist θ φ ≤ dist (greatCircle x hu θ) (greatCircle x hu φ)) {w : V3}
    (hw : ‖w‖ = 1) (huw : inner ℝ u w = 0) :
    (8 : ℝ≥0∞) ≤ μH[2] (range (hemisphere x hu hw huw)) :=
  eight_le_muH_range hc (continuous_hemisphere x hu hw huw) Hemisphere.ι
    (hemisphere_ι x hu hw huw) Hemisphere.hemiIsometricFilling.no_boundary_retraction

end Filling

/-! ### Squashed metrics -/

theorem norm_single_one (i : Fin 3) : ‖(EuclideanSpace.single i 1 : V3)‖ = 1 := by simp

/-- `diag (l₀, l₁, l₂)`. The metric of `SU2 (squash l hl)` is the squashed metric
`l₀² ω₀² + l₁² ω₁² + l₂² ω₂²` (`norm_sq_squash`). -/
def squash (l : Fin 3 → ℝ) (hl : ∀ i, 0 < l i) : V3 ≃L[ℝ] V3 :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun v => WithLp.toLp 2 fun i => l i * v i
      map_add' := fun v w => by ext i; simp [mul_add]
      map_smul' := fun c v => by ext i; simp [mul_left_comm]
      invFun := fun v => WithLp.toLp 2 fun i => (l i)⁻¹ * v i
      left_inv := fun v => by ext i; simp [inv_mul_cancel_left₀ (hl i).ne']
      right_inv := fun v => by ext i; simp [mul_inv_cancel_left₀ (hl i).ne'] }

variable {l : Fin 3 → ℝ} {hl : ∀ i, 0 < l i}

@[simp] theorem squash_apply (v : V3) (i : Fin 3) : squash l hl v i = l i * v i := rfl

theorem norm_sq_squash (v : V3) :
    ‖squash l hl v‖ ^ 2 = l 0 ^ 2 * v 0 ^ 2 + l 1 ^ 2 * v 1 ^ 2 + l 2 ^ 2 * v 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp [mul_pow]

theorem forall_mul_norm_le_squash_iff {m : ℝ} (hm : 0 ≤ m) :
    (∀ v, m * ‖v‖ ≤ ‖squash l hl v‖) ↔ ∀ i, m ≤ l i := by
  constructor
  · intro h i
    have h1 := h (EuclideanSpace.single i 1)
    have h2 : squash l hl (EuclideanSpace.single i 1) = l i • EuclideanSpace.single i 1 := by
      ext j
      rcases eq_or_ne j i with rfl | hj <;> simp [*]
    rwa [h2, norm_smul, norm_single_one, mul_one, mul_one, Real.norm_eq_abs,
      abs_of_pos (hl i)] at h1
  · intro h v
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [norm_sq_squash, mul_pow, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]
    have h1 : ∀ i, m ^ 2 * v i ^ 2 ≤ l i ^ 2 * v i ^ 2 := fun i =>
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hm (h i) 2) (sq_nonneg _)
    linarith [h1 0, h1 1, h1 2]

/-! ### Euler angles -/

/-- The unit quaternion with Euler angles `α, β, γ` in the z-y-z convention,
`exp (α k / 2) exp (β j / 2) exp (γ k / 2)`. -/
def euler (α β γ : ℝ) : SU2 A :=
  mk (expQ (EuclideanSpace.single 2 1) (α / 2) * expQ (EuclideanSpace.single 1 1) (β / 2) *
    expQ (EuclideanSpace.single 2 1) (γ / 2)) (by
      rw [norm_mul, norm_mul, norm_expQ (norm_single_one 2), norm_expQ (norm_single_one 1),
        norm_expQ (norm_single_one 2), one_mul, one_mul])

theorem val_euler (α β γ : ℝ) : ((euler α β γ : SU2 A) : ℍ) =
    ⟨Real.cos (β / 2) * Real.cos ((α + γ) / 2), -(Real.sin (β / 2) * Real.sin ((α - γ) / 2)),
      Real.sin (β / 2) * Real.cos ((α - γ) / 2), Real.cos (β / 2) * Real.sin ((α + γ) / 2)⟩ := by
  rw [show (α + γ) / 2 = α / 2 + γ / 2 by ring, show (α - γ) / 2 = α / 2 - γ / 2 by ring,
    Real.cos_add, Real.cos_sub, Real.sin_add, Real.sin_sub]
  ext <;> simp [euler, expQ] <;> ring

theorem sin_eq_half (x : ℝ) : Real.sin x = 2 * Real.sin (x / 2) * Real.cos (x / 2) := by
  rw [← Real.sin_two_mul, mul_div_cancel₀ x two_ne_zero]

theorem cos_eq_half (x : ℝ) : Real.cos x = 1 - 2 * Real.sin (x / 2) ^ 2 := by
  rw [← Real.cos_two_mul_eq_one_sub, mul_div_cancel₀ x two_ne_zero]

/-- The direction of the loop `α ↦ (α, β₀, 0)`, that is `Ad (exp (-β₀ j / 2)) k`. -/
def loopDir (β₀ : ℝ) : V3 := !₂[-Real.sin β₀, 0, Real.cos β₀]

theorem norm_loopDir (β₀ : ℝ) : ‖loopDir β₀‖ = 1 := by
  refine (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 ?_
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp [loopDir]

/-- The loop `α ↦ (α, β₀, 0)` in Euler angles. It closes in `SU(2)` after `α = 4π`. The parameter
is `α / 2`, so that the loop has length `2π` in the round metric. -/
def eulerLoop (β₀ : ℝ) : Circle2Pi → SU2 A := greatCircle (euler 0 β₀ 0) (norm_loopDir β₀)

theorem eulerLoop_coe (β₀ t : ℝ) :
    (eulerLoop β₀ (t : Circle2Pi) : SU2 A) = euler (2 * t) β₀ 0 := by
  refine val_injective ?_
  have h := Real.sin_sq_add_cos_sq (β₀ / 2)
  rw [eulerLoop, val_greatCircle_coe, val_euler, val_euler]
  ext <;> simp [loopDir, sin_eq_half β₀, cos_eq_half β₀]
  · ring
  · linear_combination (-2 * Real.sin t * Real.sin (β₀ / 2)) * h
  · ring
  · ring

theorem norm_sq_squash_loopDir (β₀ : ℝ) :
    ‖squash l hl (loopDir β₀)‖ ^ 2 = (l 0 * Real.sin β₀) ^ 2 + (l 2 * Real.cos β₀) ^ 2 := by
  rw [norm_sq_squash]
  simp [loopDir, mul_pow]

/-- **When does the loop `β = β₀` keep its distances?** Exactly when `l₀, l₁, l₂ ≥ 1`. -/
theorem forall_dist_le_eulerLoop_iff (β₀ : ℝ) :
    (∀ θ φ : Circle2Pi,
      dist θ φ ≤ dist (eulerLoop β₀ θ : SU2 (squash l hl)) (eulerLoop β₀ φ)) ↔ ∀ i, 1 ≤ l i := by
  have h := forall_mul_dist_le_iff (euler 0 β₀ 0 : SU2 (squash l hl)) (norm_loopDir β₀) zero_le_one
  rw [forall_mul_norm_le_squash_iff zero_le_one] at h
  simp only [one_mul] at h
  exact h

/-- **When is the loop `β = β₀` isometric?** -/
theorem isometry_eulerLoop_iff (β₀ : ℝ) :
    Isometry (eulerLoop β₀ : Circle2Pi → SU2 (squash l hl)) ↔
      (l 0 * Real.sin β₀) ^ 2 + (l 2 * Real.cos β₀) ^ 2 = 1 ∧ ∀ i, 1 ≤ l i := by
  have h := forall_mul_norm_le_squash_iff (hl := hl) zero_le_one
  simp only [one_mul] at h
  rw [eulerLoop, isometry_greatCircle_iff, h, ← norm_sq_squash_loopDir (hl := hl),
    pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero]

/-- **When is the loop `β = π/2` isometric?** Exactly when `l₀ = 1`, `l₁ ≥ 1` and `l₂ ≥ 1`. -/
theorem isometry_eulerLoop_pi_div_two_iff :
    Isometry (eulerLoop (Real.pi / 2) : Circle2Pi → SU2 (squash l hl)) ↔
      l 0 = 1 ∧ 1 ≤ l 1 ∧ 1 ≤ l 2 := by
  rw [isometry_eulerLoop_iff, Real.sin_pi_div_two, Real.cos_pi_div_two, mul_one, mul_zero,
    zero_pow two_ne_zero, add_zero, pow_eq_one_iff_of_nonneg (hl 0).le two_ne_zero]
  exact ⟨fun ⟨h, h'⟩ => ⟨h, h' 1, h' 2⟩, fun ⟨h, h1, h2⟩ =>
    ⟨h, fun i => by fin_cases i; exacts [h.ge, h1, h2]⟩⟩

/-- **The filling area bound in Euler angles.** Let `SU(2)` carry the squashed metric
`l₀² ω₀² + l₁² ω₁² + l₂² ω₂²`, and suppose that the loop `α ↦ (α, β₀, 0)` keeps the distances of
the circle of length `2π`. Let `S` be a compact surface with boundary circle `ι`, of any genus,
orientable or not, and let `f : S → SU(2)` be continuous with this loop as boundary values. Then
the area of `f S` is at least `2π`. -/
theorem eight_le_muH_range_euler {S : Type*} [TopologicalSpace S] [CompactSpace S] {β₀ : ℝ}
    (hc : ∀ θ φ : Circle2Pi,
      dist θ φ ≤ dist (eulerLoop β₀ θ : SU2 (squash l hl)) (eulerLoop β₀ φ))
    {f : S → SU2 (squash l hl)} (hf : Continuous f) (ι : Circle2Pi → S) (hι : Continuous ι)
    (hbd : ∀ t : ℝ, f (ι (t : Circle2Pi)) = euler (2 * t) β₀ 0)
    (hrel : TopologicalSurfaceFilling.boundaryClass ι hι ∈
      TopologicalSurfaceFilling.squares (FundamentalGroup S (ι 0))) :
    (8 : ℝ≥0∞) ≤ μH[2] (range f) := by
  refine eight_le_muH_range_of_mem_squares hc hf ι hι (fun θ => ?_) hrel
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective θ
  exact (hbd t).trans (eulerLoop_coe β₀ t).symm

/-- **Squashed metrics without a condition on distances.** Every filling of the loop `β = β₀` has
area at least `2π m²`, where `m` is the smallest of `l₀, l₁, l₂`. -/
theorem ofReal_le_muH_range_euler {S : Type*} [TopologicalSpace S] [CompactSpace S] {β₀ m : ℝ}
    (hm : 0 ≤ m) (hml : ∀ i, m ≤ l i)
    {f : S → SU2 (squash l hl)} (hf : Continuous f) (ι : Circle2Pi → S) (hι : Continuous ι)
    (hbd : ∀ t : ℝ, f (ι (t : Circle2Pi)) = euler (2 * t) β₀ 0)
    (hrel : TopologicalSurfaceFilling.boundaryClass ι hι ∈
      TopologicalSurfaceFilling.squares (FundamentalGroup S (ι 0))) :
    ENNReal.ofReal (8 * m ^ 2) ≤ μH[2] (range f) := by
  refine ofReal_le_muH_range_of_mul_norm_le (x := euler 0 β₀ 0) (hu := norm_loopDir β₀) hm
    ((forall_mul_norm_le_squash_iff hm).2 hml) hf ι (fun θ => ?_)
    (TopologicalSurfaceFilling.no_retraction_of_mem_squares ι hι hrel)
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective θ
  exact (hbd t).trans (eulerLoop_coe β₀ t).symm

/-! ### The squashed metric in Euler angles -/

/-- Conjugation by `exp (γ k / 2)` rotates the plane of `i, j`. -/
theorem ofVec_mul_expQ_two (x y z γ : ℝ) :
    ofVec !₂[x, y, z] * expQ (EuclideanSpace.single 2 1) (γ / 2) =
      expQ (EuclideanSpace.single 2 1) (γ / 2) *
        ofVec !₂[Real.cos γ * x + Real.sin γ * y, Real.cos γ * y - Real.sin γ * x, z] := by
  have h := Real.sin_sq_add_cos_sq (γ / 2)
  rw [sin_eq_half γ, cos_eq_half γ]
  ext <;> simp [expQ]
  · ring
  · linear_combination -2 * Real.sin (γ / 2) * y * h
  · linear_combination 2 * Real.sin (γ / 2) * x * h
  · ring

/-- Conjugation by `exp (β j / 2)` rotates the plane of `k, i`. -/
theorem ofVec_mul_expQ_one (x y z β : ℝ) :
    ofVec !₂[x, y, z] * expQ (EuclideanSpace.single 1 1) (β / 2) =
      expQ (EuclideanSpace.single 1 1) (β / 2) *
        ofVec !₂[Real.cos β * x - Real.sin β * z, y, Real.cos β * z + Real.sin β * x] := by
  have h := Real.sin_sq_add_cos_sq (β / 2)
  rw [sin_eq_half β, cos_eq_half β]
  ext <;> simp [expQ]
  · ring
  · linear_combination 2 * Real.sin (β / 2) * z * h
  · ring
  · linear_combination -2 * Real.sin (β / 2) * x * h

/-- **The left-invariant forms in Euler angles.** A curve with Euler angles `α, β, γ` has
`q⁻¹ q' = (ω₀, ω₁, ω₂)` with
`2 ω₀ = sin γ β' - sin β cos γ α'`, `2 ω₁ = cos γ β' + sin β sin γ α'`, `2 ω₂ = γ' + cos β α'`. -/
theorem hasDerivAt_euler {α β γ : ℝ → ℝ} {α' β' γ' t : ℝ} (hα : HasDerivAt α α' t)
    (hβ : HasDerivAt β β' t) (hγ : HasDerivAt γ γ' t) :
    HasDerivAt (fun s => ((euler (α s) (β s) (γ s) : SU2 A) : ℍ))
      ((euler (α t) (β t) (γ t) : SU2 A) * ofVec
        !₂[(Real.sin (γ t) * β' - Real.sin (β t) * Real.cos (γ t) * α') / 2,
          (Real.cos (γ t) * β' + Real.sin (β t) * Real.sin (γ t) * α') / 2,
          (γ' + Real.cos (β t) * α') / 2]) t := by
  have h1 := (hasDerivAt_expQ (norm_single_one 2) (α t / 2)).scomp t (hα.div_const 2)
  have h2 := (hasDerivAt_expQ (norm_single_one 1) (β t / 2)).scomp t (hβ.div_const 2)
  have h3 := (hasDerivAt_expQ (norm_single_one 2) (γ t / 2)).scomp t (hγ.div_const 2)
  have h := (h1.mul h2).mul h3
  refine h.congr_deriv ?_
  have key : ∀ {a b c i j v₁ v₂ v₃ : ℍ}, i * b = b * v₁ → v₁ * c = c * v₂ → j * c = c * v₃ →
      ((α' / 2) • (a * i) * b + a * ((β' / 2) • (b * j))) * c + a * b * ((γ' / 2) • (c * i)) =
        a * b * c * ((α' / 2) • v₂ + (β' / 2) • v₃ + (γ' / 2) • i) := by
    intro a b c i j v₁ v₂ v₃ e₁ e₂ e₃
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, mul_assoc]
    rw [← mul_assoc i b c, e₁, mul_assoc b v₁ c, e₂, e₃]
  have k2 : ofVec (EuclideanSpace.single 2 1) = ofVec !₂[0, 0, 1] := by ext <;> simp
  have k1 : ofVec (EuclideanSpace.single 1 1) = ofVec !₂[0, 1, 0] := by ext <;> simp
  refine (key (k2 ▸ ofVec_mul_expQ_one 0 0 1 (β t)) (ofVec_mul_expQ_two _ _ _ (γ t))
    (k1 ▸ ofVec_mul_expQ_two 0 1 0 (γ t))).trans ?_
  refine congrArg (((euler (α t) (β t) (γ t) : SU2 A) : ℍ) * ·) ?_
  ext <;> simp <;> ring

theorem contMDiff_euler {α β γ : ℝ → ℝ} {n : WithTop ℕ∞} (hα : ContDiff ℝ n α)
    (hβ : ContDiff ℝ n β) (hγ : ContDiff ℝ n γ) :
    ContMDiff 𝓘(ℝ) (𝓡 3) n (fun s => (euler (α s) (β s) (γ s) : SU2 A)) := by
  have h : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℍ) n (fun s => ((euler (α s) (β s) (γ s) : SU2 A) : ℍ)) :=
    (((contDiff_expQ.comp (hα.div_const 2)).mul (contDiff_expQ.comp (hβ.div_const 2))).mul
      (contDiff_expQ.comp (hγ.div_const 2))).contMDiff
  exact h.codRestrict_sphere (n := 3) (E := ℍ) fun s => (euler (α s) (β s) (γ s) : SU2 A).2

/-- **The squashed metric in Euler angles.** The squared speed of a curve with Euler angles
`α, β, γ` in the metric `l₀² ω₀² + l₁² ω₁² + l₂² ω₂²`. For `l = (2, 2, 2)` it equals
`α'² + β'² + γ'² + 2 cos β α' γ'`. -/
theorem norm_sq_mfderiv_euler {α β γ : ℝ → ℝ} (hα : ContDiff ℝ 1 α) (hβ : ContDiff ℝ 1 β)
    (hγ : ContDiff ℝ 1 γ) (t : ℝ) :
    ‖mfderiv 𝓘(ℝ) (𝓡 3) (fun s => (euler (α s) (β s) (γ s) : SU2 (squash l hl))) t 1‖ ^ 2 =
      l 0 ^ 2 * ((Real.sin (γ t) * deriv β t -
        Real.sin (β t) * Real.cos (γ t) * deriv α t) / 2) ^ 2 +
      l 1 ^ 2 * ((Real.cos (γ t) * deriv β t +
        Real.sin (β t) * Real.sin (γ t) * deriv α t) / 2) ^ 2 +
      l 2 ^ 2 * ((deriv γ t + Real.cos (β t) * deriv α t) / 2) ^ 2 := by
  have h := norm_mfderivWithin (s := univ) (t := t)
    ((contMDiff_euler (A := squash l hl) hα hβ hγ).mdifferentiable one_ne_zero
      t).mdifferentiableWithinAt uniqueDiffWithinAt_univ
  rw [mfderivWithin_univ, derivWithin_univ, (hasDerivAt_euler
    (hα.differentiable one_ne_zero t).hasDerivAt (hβ.differentiable one_ne_zero t).hasDerivAt
    (hγ.differentiable one_ne_zero t).hasDerivAt).deriv, ← mul_assoc, star_val_mul_val, one_mul,
    imVec_ofVec] at h
  rw [h, norm_sq_squash]
  simp

/-- For `l = (2, 2, 2)` the squashed metric is `dα² + dβ² + dγ² + 2 cos β dα dγ`. -/
theorem norm_sq_mfderiv_euler_two {α β γ : ℝ → ℝ} (hα : ContDiff ℝ 1 α) (hβ : ContDiff ℝ 1 β)
    (hγ : ContDiff ℝ 1 γ) (t : ℝ) :
    ‖mfderiv 𝓘(ℝ) (𝓡 3) (fun s => (euler (α s) (β s) (γ s) :
      SU2 (squash (fun _ => 2) fun _ => two_pos))) t 1‖ ^ 2 =
      deriv α t ^ 2 + deriv β t ^ 2 + deriv γ t ^ 2 +
        2 * Real.cos (β t) * deriv α t * deriv γ t := by
  rw [norm_sq_mfderiv_euler hα hβ hγ]
  linear_combination (deriv β t ^ 2 + Real.sin (β t) ^ 2 * deriv α t ^ 2) *
    Real.sin_sq_add_cos_sq (γ t) + deriv α t ^ 2 * Real.sin_sq_add_cos_sq (β t)

end SU2Filling

end

end
