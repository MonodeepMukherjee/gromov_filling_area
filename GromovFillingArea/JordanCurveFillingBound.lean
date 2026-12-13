/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import Mathlib.Analysis.Convex.StrictConvexBetween
public import Mathlib.Analysis.InnerProductSpace.Convex
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.MeasureTheory.Measure.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Planar (Jordan-curve) projections of a filling: what they can and cannot certify

Let `ι : ℝ → M` parametrize the boundary of a filling `M` of the circle of length `2π`, so that
`ι` is `2π`-periodic, `1`-Lipschitz, and antipodal points satisfy `dist (ι t) (ι (t + π)) = π`.
Let `Φ : M → E` be `1`-Lipschitz into a strictly convex normed space (the Euclidean plane `ℂ`,
the setting of the Jordan curve `J = Φ ∘ ι`).

* `exists_antipodal_level` (one-dimensional Borsuk–Ulam): every continuous `2π`-periodic
  `f : ℝ → ℝ` takes equal values at some antipodal pair `t, t + π` with `t ∈ [0, π]`.
  Applied to a coordinate of `Φ ∘ ι`, every planar projection has an antipodal chord
  orthogonal to any prescribed direction (`exists_antipodal_chord_perp`).
* `antipodal_dist_le`: the projected antipodal chords have length `≤ π`.
* `not_antipodal_tight` (**chord-collapse obstruction**): in a strictly convex space no
  `1`-Lipschitz `2π`-periodic loop has *both* antipodal chords `[γ t, γ (t + π)]` and
  `[γ (t + π/2), γ (t + 3π/2)]` of length `π`. Tightness forces `γ (t + π/2)` and
  `γ (t + 3π/2)` to be the *same* midpoint of `γ t` and `γ (t + π)`.
* `exists_antipodal_contraction`: hence every `1`-Lipschitz projection of a filling to the plane
  strictly shortens some antipodal chord. The hypothesis "antipodal separation `π` in the plane"
  of a planar Jordan-domain route to `Area ≥ 2π` is therefore never satisfiable: the planar
  route must lose information, and the full conjecture cannot follow from it alone.
* `area_ge_of_dichotomy`, `area_ge_of_disjoint_split`: the measure-theoretic reduction behind a
  "planar piece versus handles" dichotomy. Either branch giving `c` gives `c` for the whole
  surface, and disjoint pieces add. These are only reductions: proving either branch with
  `c = 2π` for every genus is the open conjecture, and this module does not claim it.
-/

open Set MeasureTheory

@[expose] public section

noncomputable section

namespace JordanCurveFillingBound

/-! ### One-dimensional Borsuk–Ulam: antipodal level chords -/

/-- The antipodal difference of a `2π`-periodic function changes sign over half a period. -/
lemma antipodal_diff_half_period {f : ℝ → ℝ} (hp : Function.Periodic f (2 * Real.pi)) :
    f (Real.pi + Real.pi) - f Real.pi = -(f (0 + Real.pi) - f 0) := by
  have h : f (Real.pi + Real.pi) = f 0 := by
    have := hp 0
    rw [zero_add] at this
    rw [← two_mul, this]
  rw [h, zero_add]
  ring

/-- **One-dimensional Borsuk–Ulam.** A continuous `2π`-periodic real function agrees with
itself at some antipodal pair `t, t + π` with `t ∈ [0, π]`. -/
theorem exists_antipodal_level {f : ℝ → ℝ} (hf : Continuous f)
    (hp : Function.Periodic f (2 * Real.pi)) :
    ∃ t ∈ Icc 0 Real.pi, f t = f (t + Real.pi) := by
  set g : ℝ → ℝ := fun t ↦ f (t + Real.pi) - f t with hg
  have hgc : Continuous g := (hf.comp (continuous_id.add continuous_const)).sub hf
  have hzero : (0 : ℝ) ∈ uIcc (g 0) (g Real.pi) := by
    have h := antipodal_diff_half_period hp
    simp only [hg, h, mem_uIcc]
    rcases le_total 0 (f (0 + Real.pi) - f 0) with h0 | h0
    · exact Or.inr ⟨by linarith, h0⟩
    · exact Or.inl ⟨h0, by linarith⟩
  obtain ⟨t, ht, hgt⟩ := intermediate_value_uIcc hgc.continuousOn hzero
  rw [uIcc_of_le Real.pi_pos.le] at ht
  refine ⟨t, ht, ?_⟩
  simp only [hg] at hgt
  linarith

/-- Every planar curve `γ = Φ ∘ ι : ℝ → ℂ` has, for every direction `u` (a unit complex
number), an antipodal chord orthogonal to `u`: the `u`-component of `γ t` and `γ (t + π)`
agree. -/
theorem exists_antipodal_chord_perp {γ : ℝ → ℂ} (hγ : Continuous γ)
    (hp : Function.Periodic γ (2 * Real.pi)) (u : ℂ) :
    ∃ t ∈ Icc 0 Real.pi, (γ t * star u).re = (γ (t + Real.pi) * star u).re := by
  apply exists_antipodal_level (f := fun t ↦ (γ t * star u).re)
  · exact Complex.continuous_re.comp (hγ.mul continuous_const)
  · intro t
    simp only [hp t]

/-! ### Chord lengths of a `1`-Lipschitz loop -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A `1`-Lipschitz loop moves at most `|s - t|` between parameters `s` and `t`. -/
lemma dist_le_abs_sub {X : Type*} [PseudoMetricSpace X] {γ : ℝ → X}
    (hγ : LipschitzWith 1 γ) (s t : ℝ) : dist (γ s) (γ t) ≤ |s - t| := by
  have h := hγ.dist_le_mul s t
  rwa [NNReal.coe_one, one_mul, Real.dist_eq] at h

/-- Antipodal chords of a `1`-Lipschitz loop have length at most `π`. -/
theorem antipodal_dist_le {X : Type*} [PseudoMetricSpace X] {γ : ℝ → X}
    (hγ : LipschitzWith 1 γ) (t : ℝ) : dist (γ t) (γ (t + Real.pi)) ≤ Real.pi := by
  have h := dist_le_abs_sub hγ t (t + Real.pi)
  rwa [sub_add_cancel_left, abs_neg, abs_of_pos Real.pi_pos] at h

/-- A quarter-period step of a `1`-Lipschitz loop has length at most `π / 2`. -/
lemma quarter_dist_le {X : Type*} [PseudoMetricSpace X] {γ : ℝ → X}
    (hγ : LipschitzWith 1 γ) (t : ℝ) :
    dist (γ t) (γ (t + Real.pi / 2)) ≤ Real.pi / 2 := by
  have h := dist_le_abs_sub hγ t (t + Real.pi / 2)
  rwa [sub_add_cancel_left, abs_neg, abs_of_pos (by positivity)] at h

/-- Tight triangle: if two legs are `≤ r / 2` and the endpoints are at distance `r`, the middle
point is the midpoint (strict convexity). -/
lemma eq_midpoint_of_tight [StrictConvexSpace ℝ E] {x y z : E} {r : ℝ}
    (hxy : dist x y ≤ r / 2) (hyz : dist y z ≤ r / 2) (hxz : dist x z = r) :
    y = midpoint ℝ x z := by
  have htri := dist_triangle x y z
  apply eq_midpoint_of_dist_eq_half <;> rw [hxz] <;> linarith

/-- If the antipodal chord at `t` is tight, `γ (t + π/2)` is the midpoint of that chord. -/
lemma quarter_eq_midpoint [StrictConvexSpace ℝ E] {γ : ℝ → E} (hγ : LipschitzWith 1 γ)
    {t : ℝ} (ht : dist (γ t) (γ (t + Real.pi)) = Real.pi) :
    γ (t + Real.pi / 2) = midpoint ℝ (γ t) (γ (t + Real.pi)) := by
  apply eq_midpoint_of_tight (quarter_dist_le hγ t) _ ht
  have h := quarter_dist_le hγ (t + Real.pi / 2)
  rwa [add_assoc, add_halves] at h

/-- **Chord-collapse obstruction.** A `1`-Lipschitz `2π`-periodic loop in a strictly convex
space cannot have two tight antipodal chords a quarter period apart. -/
theorem not_antipodal_tight [StrictConvexSpace ℝ E] {γ : ℝ → E} (hγ : LipschitzWith 1 γ)
    (hp : Function.Periodic γ (2 * Real.pi)) (t : ℝ) :
    ¬ (dist (γ t) (γ (t + Real.pi)) = Real.pi ∧
      dist (γ (t + Real.pi / 2)) (γ (t + Real.pi / 2 + Real.pi)) = Real.pi) := by
  rintro ⟨h1, h2⟩
  have hA := quarter_eq_midpoint hγ h1
  have hwrap : γ (t + Real.pi + Real.pi) = γ t := by
    rw [add_assoc, ← two_mul]
    exact hp t
  have h1' : dist (γ (t + Real.pi)) (γ (t + Real.pi + Real.pi)) = Real.pi := by
    rw [hwrap, dist_comm, h1]
  have hB := quarter_eq_midpoint hγ h1'
  have hshift : t + Real.pi / 2 + Real.pi = t + Real.pi + Real.pi / 2 := by ring
  rw [hshift, hB, hwrap, hA, midpoint_comm, dist_self] at h2
  exact Real.pi_pos.ne h2

/-- **Every planar projection shortens an antipodal chord.** For a filling boundary
`ι : ℝ → M` (`1`-Lipschitz, `2π`-periodic) and any `1`-Lipschitz `Φ : M → E` into a strictly
convex space, at every `t` one of the two antipodal chords `t` or `t + π/2` of the image curve
is strictly shorter than `π`. -/
theorem exists_antipodal_contraction [StrictConvexSpace ℝ E] {M : Type*} [PseudoMetricSpace M]
    {ι : ℝ → M} (hι : LipschitzWith 1 ι) (hp : Function.Periodic ι (2 * Real.pi))
    {Φ : M → E} (hΦ : LipschitzWith 1 Φ) (t : ℝ) :
    dist (Φ (ι t)) (Φ (ι (t + Real.pi))) < Real.pi ∨
      dist (Φ (ι (t + Real.pi / 2))) (Φ (ι (t + Real.pi / 2 + Real.pi))) < Real.pi := by
  have hγ : LipschitzWith 1 (Φ ∘ ι) := by simpa using hΦ.comp hι
  have hpγ : Function.Periodic (Φ ∘ ι) (2 * Real.pi) := fun s ↦ by simp [hp s]
  have hno := not_antipodal_tight hγ hpγ t
  have ha := antipodal_dist_le hγ t
  have hb := antipodal_dist_le hγ (t + Real.pi / 2)
  simp only [Function.comp] at hno ha hb
  by_contra hcon
  push Not at hcon
  exact hno ⟨le_antisymm ha hcon.1, le_antisymm hb hcon.2⟩

/-- The Euclidean plane case: no `1`-Lipschitz map of a filling into `ℂ` keeps every antipodal
boundary pair at distance `π`. -/
theorem planar_projection_not_antipodal_isometric {M : Type*} [PseudoMetricSpace M]
    {ι : ℝ → M} (hι : LipschitzWith 1 ι) (hp : Function.Periodic ι (2 * Real.pi))
    {Φ : M → ℂ} (hΦ : LipschitzWith 1 Φ) :
    ¬ ∀ t, dist (Φ (ι t)) (Φ (ι (t + Real.pi))) = Real.pi := by
  intro h
  rcases exists_antipodal_contraction hι hp hΦ 0 with h0 | h0
  · exact h0.ne (h 0)
  · exact h0.ne (h _)

/-! ### Measure reductions behind a planar-piece / handle dichotomy -/

variable {X : Type*} [MeasurableSpace X]

/-- If either a sub-piece `Ω₀` or a sub-piece `H` of `s` has measure `≥ c`, so does `s`. -/
theorem area_ge_of_dichotomy (μ : Measure X) {s Ω₀ H : Set X} (hΩ : Ω₀ ⊆ s) (hH : H ⊆ s)
    {c : ENNReal} (h : c ≤ μ Ω₀ ∨ c ≤ μ H) : c ≤ μ s := by
  rcases h with h | h
  · exact h.trans (measure_mono hΩ)
  · exact h.trans (measure_mono hH)

/-- Disjoint sub-pieces add: `μ Ω₀ + μ H ≤ μ s`. -/
theorem area_ge_of_disjoint_split (μ : Measure X) {s Ω₀ H : Set X} (hΩ : Ω₀ ⊆ s)
    (hH : H ⊆ s) (hd : Disjoint Ω₀ H) (hm : MeasurableSet H) : μ Ω₀ + μ H ≤ μ s := by
  rw [← measure_union hd hm]
  exact measure_mono (union_subset hΩ hH)

end JordanCurveFillingBound

end

end
