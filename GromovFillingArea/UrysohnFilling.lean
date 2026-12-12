/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.UrysohnWidth
public import GromovFillingArea.AntipodalRadius

/-!
# Urysohn-width lower bounds for isometric fillings

For an isometric filling `F : IsometricFilling M` of the circle of length `2π`, only the
isometric boundary `ι` is used here (not `no_boundary_retraction`).

## Results

* `exists_antipodal_eq`: **real Borsuk–Ulam on `S¹`.** Every continuous `g : S¹ → ℝ` takes equal
  values at some antipodal pair `θ, θ + π`.
* `ofReal_pi_le_fibreWidth_of_injective`: if `f : M → Y` is continuous and `Y` injects
  continuously into `ℝ`, then some fibre of `f` contains an antipodal boundary pair, so
  `π ≤ fibreWidth f`.
* `ofReal_pi_le_widthInto_real`: `π ≤ widthInto M ℝ`.
* `ofReal_pi_le_fibreWidth_line_complex`: the same for every geometric complex in `ℝ¹`
  (a finite disjoint union of segments and points, i.e. a *linear forest*): its maps have a fibre
  of diameter `≥ π`. This is the `UW_1` lower bound restricted to linear targets.
* `ofReal_pi_le_urysohnWidth_zero`: `π ≤ UW_0(M)` (the boundary circle is connected).
* `ofReal_pi_le_ediam`, `urysohnWidth_le_ediam'`: `π ≤ diam M`, and `UW_k(M) ≤ diam M`.
* `exists_small_antipodal_step` (discrete Borsuk–Ulam): a `δ`-step sequence on the cycle
  `ℤ/2m` has an antipodal pair whose values differ by at most `δ`.

## Related modules

* Trees: the sharp bound `2π/3` is proved in `UrysohnStar`, `UrysohnTree` and
  `UrysohnTreeSet`.
* General `1`-complexes: these need the filling topology. The identity onto a circle graph,
  restricted to `∂M`, has fibres of diameter `0`, so no boundary-only argument bounds
  `UW_1(M)`. For circle targets on simply connected fillings, see `UrysohnCover`.
-/

open Set Metric UrysohnWidth
open scoped ENNReal

@[expose] public section

noncomputable section

namespace UrysohnFilling

/-! ### Real Borsuk–Ulam on the circle -/

/-- The antipodal difference `t ↦ g(t) - g(t + π)` of a function on `S¹`, lifted to `ℝ`. -/
def antiDiff (g : Circle2Pi → ℝ) (t : ℝ) : ℝ :=
  g (t : Circle2Pi) - g ((t + Real.pi : ℝ) : Circle2Pi)

theorem continuous_antiDiff {g : Circle2Pi → ℝ} (hg : Continuous g) : Continuous (antiDiff g) :=
  (hg.comp (AddCircle.continuous_mk' _)).sub
    ((hg.comp (AddCircle.continuous_mk' _)).comp (continuous_id.add continuous_const))

theorem antiDiff_pi (g : Circle2Pi → ℝ) : antiDiff g Real.pi = -antiDiff g 0 := by
  have h : ((Real.pi + Real.pi : ℝ) : Circle2Pi) = ((0 : ℝ) : Circle2Pi) := by
    rw [show Real.pi + Real.pi = 2 * Real.pi by ring, AddCircle.coe_period]; rfl
  simp only [antiDiff, h, zero_add]
  ring

/-- **Real Borsuk–Ulam on `S¹`.** -/
theorem exists_antipodal_eq {g : Circle2Pi → ℝ} (hg : Continuous g) :
    ∃ θ : Circle2Pi, g θ = g (θ + (Real.pi : Circle2Pi)) := by
  have h0 : (0 : ℝ) ∈ uIcc (antiDiff g 0) (antiDiff g Real.pi) := by
    rw [antiDiff_pi, mem_uIcc]
    rcases le_total (antiDiff g 0) 0 with h | h
    · exact Or.inl ⟨h, by linarith⟩
    · exact Or.inr ⟨by linarith, h⟩
  obtain ⟨t, -, ht⟩ := intermediate_value_uIcc (continuous_antiDiff hg).continuousOn h0
  refine ⟨(t : Circle2Pi), ?_⟩
  have := sub_eq_zero.1 ht
  rwa [AddCircle.coe_add] at this

/-! ### Fibre width of maps out of a filling -/

variable {M : Type*} [MetricSpace M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]

theorem edist_ι_antipodal (F : IsometricFilling M) (θ : Circle2Pi) :
    edist (F.ι θ) (F.ι (θ + (Real.pi : Circle2Pi))) = ENNReal.ofReal Real.pi := by
  rw [F.isometry_ι.edist_eq, edist_dist, circle2Pi_dist_add_pi]

/-- An antipodal boundary pair in one fibre forces `π ≤ fibreWidth f`. -/
theorem ofReal_pi_le_fibreWidth_of_antipodal (F : IsometricFilling M) {Y : Type*} {f : M → Y}
    {θ : Circle2Pi} (h : f (F.ι θ) = f (F.ι (θ + (Real.pi : Circle2Pi)))) :
    ENNReal.ofReal Real.pi ≤ fibreWidth f :=
  (edist_ι_antipodal F θ).symm.le.trans (edist_le_fibreWidth h)

/-- **Width lower bound for targets injecting into `ℝ`.** -/
theorem ofReal_pi_le_fibreWidth_of_injective (F : IsometricFilling M) {Y : Type*}
    [TopologicalSpace Y] {f : M → Y} (hf : Continuous f) {e : Y → ℝ} (he : Continuous e)
    (he' : Function.Injective e) : ENNReal.ofReal Real.pi ≤ fibreWidth f := by
  obtain ⟨θ, hθ⟩ := exists_antipodal_eq (he.comp (hf.comp F.isometry_ι.continuous))
  exact ofReal_pi_le_fibreWidth_of_antipodal F (he' hθ)

theorem ofReal_pi_le_fibreWidth_real (F : IsometricFilling M) {f : M → ℝ} (hf : Continuous f) :
    ENNReal.ofReal Real.pi ≤ fibreWidth f :=
  ofReal_pi_le_fibreWidth_of_injective F hf continuous_id Function.injective_id

/-- **`π ≤ widthInto M ℝ`**: every continuous real function on a filling has a fibre of
diameter at least `π`. -/
theorem ofReal_pi_le_widthInto_real (F : IsometricFilling M) :
    ENNReal.ofReal Real.pi ≤ widthInto M ℝ :=
  le_widthInto fun f => ofReal_pi_le_fibreWidth_real F f.continuous

/-- The coordinate of `ℝ¹` is a continuous injection into `ℝ`. -/
theorem coord_injective : Function.Injective (EuclideanSpace.proj (0 : Fin 1) : Amb 1 → ℝ) :=
  fun x y h => PiLp.ext fun i => by
    rw [Subsingleton.elim i 0]
    simpa using h

/-- **Linear complexes.** Every continuous map from a filling to a geometric complex in `ℝ¹`
has a fibre of diameter at least `π`. -/
theorem ofReal_pi_le_fibreWidth_line_complex (F : IsometricFilling M)
    (K : Geometry.SimplicialComplex ℝ (Amb 1)) (f : C(M, K.space)) :
    ENNReal.ofReal Real.pi ≤ fibreWidth f :=
  ofReal_pi_le_fibreWidth_of_injective F f.continuous
    ((EuclideanSpace.proj (0 : Fin 1)).continuous.comp continuous_subtype_val)
    (coord_injective.comp Subtype.val_injective)

/-- `π ≤ UW_0(M)`: a map to a finite discrete set is constant on the connected boundary. -/
theorem ofReal_pi_le_urysohnWidth_zero (F : IsometricFilling M) :
    ENNReal.ofReal Real.pi ≤ urysohnWidth 0 M := by
  refine le_urysohnWidth fun N K hK f => ?_
  have := (space_finite_of_dim_zero hK).to_subtype
  have hc : Continuous (fun t : ℝ => f (F.ι (t : Circle2Pi))) :=
    f.continuous.comp (F.isometry_ι.continuous.comp (AddCircle.continuous_mk' _))
  have h := hc.isConst_of_preconnectedSpace 0 Real.pi
  refine ofReal_pi_le_fibreWidth_of_antipodal F (θ := ((0 : ℝ) : Circle2Pi)) ?_
  simpa using h

/-- `π ≤ diam M`. -/
theorem ofReal_pi_le_ediam (F : IsometricFilling M) :
    ENNReal.ofReal Real.pi ≤ ediam (univ : Set M) :=
  (edist_ι_antipodal F 0).symm.le.trans (edist_le_ediam_of_mem (mem_univ _) (mem_univ _))

/-- Sandwich: `π ≤ UW_0(M) ≤ diam M`. -/
theorem ofReal_pi_le_urysohnWidth_zero_le_ediam (F : IsometricFilling M) :
    ENNReal.ofReal Real.pi ≤ urysohnWidth 0 M ∧ urysohnWidth 0 M ≤ ediam (univ : Set M) :=
  ⟨ofReal_pi_le_urysohnWidth_zero F, urysohnWidth_le_ediam 0⟩

/-! ### Discrete Borsuk–Ulam on the cycle `ℤ/2m` -/

/-- If `h` moves by at most `2δ` per step and stays above `δ` in absolute value, it keeps the
sign of `h 0 > δ`. -/
theorem gt_of_steps {h : ℕ → ℝ} {δ : ℝ} {m : ℕ} (hstep : ∀ i < m, |h (i + 1) - h i| ≤ 2 * δ)
    (hbig : ∀ i ≤ m, δ < |h i|) (h0 : δ < h 0) : ∀ i ≤ m, δ < h i := by
  intro i
  induction i with
  | zero => intro _; exact h0
  | succ i ih =>
    intro hi
    have h1 := ih (by omega)
    have h2 := abs_le.1 (hstep i (by omega))
    have h3 := hbig (i + 1) hi
    rcases le_or_gt 0 (h (i + 1)) with h4 | h4
    · rwa [abs_of_nonneg h4] at h3
    · rw [abs_of_neg h4] at h3; linarith

/-- An antisymmetric `2δ`-step sequence (`h m = -h 0`) has a term of size at most `δ`. -/
theorem exists_abs_le_of_antisymm {h : ℕ → ℝ} {δ : ℝ} {m : ℕ} (hδ : 0 ≤ δ)
    (hstep : ∀ i < m, |h (i + 1) - h i| ≤ 2 * δ) (hm : h m = -h 0) : ∃ i ≤ m, |h i| ≤ δ := by
  by_contra hne
  push Not at hne
  rcases le_or_gt 0 (h 0) with h0 | h0
  · have hp : δ < h 0 := by have := hne 0 (Nat.zero_le _); rwa [abs_of_nonneg h0] at this
    have := gt_of_steps hstep hne hp m le_rfl
    linarith
  · have hn : δ < -h 0 := by have := hne 0 (Nat.zero_le _); rwa [abs_of_neg h0] at this
    have : δ < -h m := gt_of_steps (h := fun i => -h i) (fun i hi => by
        rw [show -h (i + 1) - -h i = -(h (i + 1) - h i) by ring, abs_neg]; exact hstep i hi)
      (fun i hi => by simpa using hne i hi) hn m le_rfl
    linarith

/-- **Discrete Borsuk–Ulam.** A sequence `g` on `0, …, 2m` with `g (2m) = g 0` and steps of size
at most `δ ≥ 0` has an index `i ≤ m` with `|g i - g (i + m)| ≤ δ`. -/
theorem exists_small_antipodal_step {g : ℕ → ℝ} {δ : ℝ} {m : ℕ} (hδ : 0 ≤ δ)
    (hstep : ∀ i < 2 * m, |g (i + 1) - g i| ≤ δ) (hper : g (2 * m) = g 0) :
    ∃ i ≤ m, |g i - g (i + m)| ≤ δ := by
  refine exists_abs_le_of_antisymm (h := fun i => g i - g (i + m)) hδ (fun i hi => ?_) ?_
  · have h1 := hstep i (by omega)
    have h2 := hstep (i + m) (by omega)
    rw [show i + 1 + m = i + m + 1 by ring]
    calc |g (i + 1) - g (i + m + 1) - (g i - g (i + m))|
        = |(g (i + 1) - g i) - (g (i + m + 1) - g (i + m))| := by ring_nf
      _ ≤ |g (i + 1) - g i| + |g (i + m + 1) - g (i + m)| := abs_sub _ _
      _ ≤ 2 * δ := by linarith
  · simp only [show m + m = 2 * m by ring, hper, zero_add]
    ring

end UrysohnFilling

end

end
