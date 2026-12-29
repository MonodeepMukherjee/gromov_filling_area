/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.DeltaLipschitzFilling

/-!
# Dehn functions and Gromov's filling area conjecture

The Dehn function of a space bounds from above the area needed to fill a loop of given length.
Gromov's conjecture bounds from below the area needed to fill a loop without shortcuts. Here the
two are compared inside an arbitrary metric space `X`.

A loop of scale `s` is an `s`-Lipschitz map `c` of the circle of length `2π`, so its length is at
most `2πs`. Its shortcut factor is at least `δ` if `s δ d(a, b) ≤ d(c a, c b)`.

* `fillArea c`: least `μH²` of a compact set `S ⊆ X` that contains the loop, such that the loop is
  not a retract of `S`. Every compact surface in `X` bounded by the loop has such an image, so all
  genera are allowed.
* `dehn X s`: the supremum of `fillArea` over loops of scale `s`.
* `le_dehn`: one loop with shortcut factor `δ` forces `(s δ)² π² / 2 ≤ dehn X s`.
* `exists_shortcut`: if `dehn X s < (s δ)² π² / 2`, every loop of scale `s` has a shortcut of
  factor `δ`.
* `conjecture_iff_fillArea`: Gromov's conjecture says exactly that `8 s² ≤ fillArea c` for every
  isometric loop `c` of scale `s` in every metric space.

The conjecture is not proved here. In `μH²` its constant is `8`, and `π² / 2` is 62% of that.
-/

open MeasureTheory Metric Set
open scoped ENNReal NNReal

@[expose] public section

noncomputable section

namespace DehnFunction

open DeltaLipschitzFilling

section Defs

variable {X : Type*} [MetricSpace X]

/-- A loop of scale `s`: its length is at most `2πs`. -/
def IsLoop (s : ℝ) (c : Circle2Pi → X) : Prop := ∀ a b, dist (c a) (c b) ≤ s * dist a b

/-- The compact set `S` fills the loop `c`: it contains `c`, and `c` is not a retract of `S`. -/
structure Fills (c : Circle2Pi → X) (S : Set X) : Prop where
  isCompact : IsCompact S
  mem : ∀ θ, c θ ∈ S
  no_retraction : ¬ ∃ r : S → Circle2Pi, Continuous r ∧ ∀ θ, r ⟨c θ, mem θ⟩ = θ

variable [MeasurableSpace X] [BorelSpace X]

/-- The least area of a filling of the loop `c` in `X`; it is `∞` if there is none. -/
def fillArea (c : Circle2Pi → X) : ℝ≥0∞ := ⨅ (S : Set X) (_ : Fills c S), μH[2] S

/-- The metric Dehn function at scale `s`, that is at length `2πs`. -/
def dehn (X : Type*) [MetricSpace X] [MeasurableSpace X] [BorelSpace X] (s : ℝ) : ℝ≥0∞ :=
  ⨆ (c : Circle2Pi → X) (_ : IsLoop s c), fillArea c

omit [BorelSpace X] in
theorem muH_univ_coe [BorelSpace X] (S : Set X) : μH[2] (univ : Set S) = μH[2] S := by
  have h := (isometry_subtype_coe (s := S)).hausdorffMeasure_image (d := 2)
    (Or.inl (by norm_num)) univ
  rw [image_univ, Subtype.range_coe] at h
  exact h.symm

theorem fillArea_le {c : Circle2Pi → X} {S : Set X} (h : Fills c S) : fillArea c ≤ μH[2] S :=
  iInf₂_le S h

theorem fillArea_le_dehn {s : ℝ} {c : Circle2Pi → X} (h : IsLoop s c) :
    fillArea c ≤ dehn X s :=
  le_iSup₂ (f := fun (c : Circle2Pi → X) (_ : IsLoop s c) => fillArea c) c h

/-- **A loop without large shortcuts is expensive to fill**, in every metric space:
if `d(c a, c b) ≥ κ d(a, b)` then every filling has `μH² ≥ κ² π² / 2`. -/
theorem le_fillArea {κ : ℝ} (hκ : 0 < κ) {c : Circle2Pi → X}
    (h : ∀ a b, κ * dist a b ≤ dist (c a) (c b)) :
    ENNReal.ofReal (κ ^ 2 * (Real.pi ^ 2 / 2)) ≤ fillArea c := by
  refine le_iInf₂ fun S hS => ?_
  have : CompactSpace S := isCompact_iff_compactSpace.1 hS.isCompact
  rw [← muH_univ_coe, ENNReal.ofReal_mul (by positivity)]
  refine le_trans ?_ (sq_mul_muH_repaired_le (ι := fun θ => (⟨c θ, hS.mem θ⟩ : S)) hκ)
  gcongr
  exact gromov_universal_pi_sq_div_two_bound (repairedFilling hκ h hS.no_retraction)

/-- **Lower bound for the Dehn function.** One loop of scale `s` whose shortcut factor is at least
`δ` forces `(s δ)² π² / 2 ≤ dehn X s`. -/
theorem le_dehn {s δ : ℝ} (hs : 0 < s) (hδ : 0 < δ) {c : Circle2Pi → X} (hc : IsLoop s c)
    (h : ∀ a b, s * δ * dist a b ≤ dist (c a) (c b)) :
    ENNReal.ofReal ((s * δ) ^ 2 * (Real.pi ^ 2 / 2)) ≤ dehn X s :=
  (le_fillArea (mul_pos hs hδ) h).trans (fillArea_le_dehn hc)

/-- **A small Dehn function forces shortcuts.** If `dehn X s < (s δ)² π² / 2`, then every loop of
scale `s` has two points whose distance is less than `δ` times the one along the loop. -/
theorem exists_shortcut {s δ : ℝ} (hs : 0 < s) (hδ : 0 < δ)
    (hX : dehn X s < ENNReal.ofReal ((s * δ) ^ 2 * (Real.pi ^ 2 / 2)))
    {c : Circle2Pi → X} (hc : IsLoop s c) :
    ∃ a b, dist (c a) (c b) < s * δ * dist a b := by
  by_contra! H
  exact absurd (le_dehn hs hδ hc H) (not_le.2 hX)

/-- **Large scale version.** If `dehn X s ≤ C s²` for all `s ≥ s₀`, with `C < δ² π² / 2`, then
every loop of scale `s ≥ s₀` has a shortcut of factor `δ`. For some `δ < 1` this applies as soon as
`C < π² / 2`. -/
theorem exists_shortcut_of_quadratic {C δ s₀ : ℝ} (hs₀ : 0 < s₀) (hδ : 0 < δ)
    (hC : C < δ ^ 2 * (Real.pi ^ 2 / 2))
    (hX : ∀ s, s₀ ≤ s → dehn X s ≤ ENNReal.ofReal (C * s ^ 2))
    {s : ℝ} (hs : s₀ ≤ s) {c : Circle2Pi → X} (hc : IsLoop s c) :
    ∃ a b, dist (c a) (c b) < s * δ * dist a b := by
  have h0 : 0 < s := hs₀.trans_le hs
  refine exists_shortcut h0 hδ ((hX s hs).trans_lt ?_) hc
  rw [ENNReal.ofReal_lt_ofReal_iff (by positivity)]
  have h1 : 0 < s ^ 2 := by positivity
  nlinarith [mul_lt_mul_of_pos_right hC h1]

/-- **A quadratic constant below `π² / 2` gives a uniform shortcut factor `δ < 1`.** So the space
has no isometric circles beyond the scale `s₀`, nor nearly isometric ones. -/
theorem exists_uniform_shortcut {C s₀ : ℝ} (hs₀ : 0 < s₀) (hC : C < Real.pi ^ 2 / 2)
    (hX : ∀ s, s₀ ≤ s → dehn X s ≤ ENNReal.ofReal (C * s ^ 2)) :
    ∃ δ, 0 < δ ∧ δ < 1 ∧ ∀ s, s₀ ≤ s → ∀ c : Circle2Pi → X, IsLoop s c →
      ∃ a b, dist (c a) (c b) < s * δ * dist a b := by
  have hP : 0 < Real.pi ^ 2 / 2 := by positivity
  obtain ⟨t, ht1, ht2⟩ : ∃ t, max (C / (Real.pi ^ 2 / 2)) 0 < t ∧ t < 1 :=
    exists_between (max_lt ((div_lt_one hP).2 hC) one_pos)
  have ht0 : 0 < t := (le_max_right _ _).trans_lt ht1
  refine ⟨√t, Real.sqrt_pos.2 ht0, (Real.sqrt_lt' one_pos).2 (by simpa using ht2),
    fun s hs c hc => exists_shortcut_of_quadratic hs₀ (Real.sqrt_pos.2 ht0) ?_ hX hs hc⟩
  rw [Real.sq_sqrt ht0.le]
  exact (div_lt_iff₀ hP).1 ((le_max_left _ _).trans_lt ht1)

end Defs

/-- **Gromov's conjecture as a lower bound on filling areas in all metric spaces.** It holds if and
only if every isometric loop of scale `s > 0` (length `2πs`) in every metric space has filling area
at least `8 s²`, the value for the round hemisphere of radius `s`. -/
theorem conjecture_iff_fillArea :
    GromovFillingAreaConjecture ↔
      ∀ (X : Type) [MetricSpace X] [MeasurableSpace X] [BorelSpace X] (s : ℝ) (c : Circle2Pi → X),
        0 < s → (∀ a b, dist (c a) (c b) = s * dist a b) →
        ENNReal.ofReal (s ^ 2) * 8 ≤ fillArea c := by
  constructor
  · intro H X _ _ _ s c hs hc
    refine le_iInf₂ fun S hS => ?_
    have : CompactSpace S := isCompact_iff_compactSpace.1 hS.isCompact
    have h : ∀ a b, s * dist a b ≤ dist (c a) (c b) := fun a b => (hc a b).ge
    rw [← muH_univ_coe]
    refine le_trans ?_ (sq_mul_muH_repaired_le (ι := fun θ => (⟨c θ, hS.mem θ⟩ : S)) hs)
    gcongr
    exact H _ ⟨repairedFilling hs h hS.no_retraction⟩
  · rintro H M _ _ _ _ ⟨F⟩
    have h := H M 1 F.ι one_pos fun a b => by rw [F.isometry_ι.dist_eq, one_mul]
    rw [one_pow, ENNReal.ofReal_one, one_mul] at h
    refine h.trans (fillArea_le ⟨isCompact_univ, fun θ => mem_univ _, ?_⟩)
    rintro ⟨r, hr, hb⟩
    exact F.no_boundary_retraction ⟨fun x => r ⟨x, mem_univ x⟩, by fun_prop, hb⟩

/-- **What the conjecture says about Dehn functions:** a space with an isometric loop of scale `s`
has `dehn X s ≥ 8 s²`. -/
theorem le_dehn_of_conjecture (H : GromovFillingAreaConjecture) {X : Type} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {s : ℝ} (hs : 0 < s) {c : Circle2Pi → X}
    (hc : ∀ a b, dist (c a) (c b) = s * dist a b) :
    ENNReal.ofReal (s ^ 2) * 8 ≤ dehn X s :=
  (conjecture_iff_fillArea.1 H X s c hs hc).trans (fillArea_le_dehn fun a b => (hc a b).le)

end DehnFunction

end
