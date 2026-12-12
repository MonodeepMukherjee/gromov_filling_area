/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.Basic
public import GromovFillingArea.LoewnerTorusBound
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Conformal Loewner averaging and the 4-point branched torus of a filling

* `sq_intervalIntegral_le`: Cauchy–Schwarz on `[0, 1]`.
* `conformal_loewner`: a conformal metric `f² g₀` on the flat torus `ℝ² / (ℤ v₁ + ℤ v₂)`,
  written in lattice coordinates `(t, s) ∈ [0,1]²` with `v₁` a shortest lattice vector,
  whose loops `t ↦ t v₁ + s v₂` all have length `≥ L`, has area `≥ (√3/2) L²`.
* `dist_opposite_arcs`: on the circle of length `2π`, the arcs `[π/2, π]` and `[3π/2, 2π]`
  are at distance `≥ π/2`; through an isometric filling the same holds in `M`.
* `branched_torus_area_bound`: if the 4-point branched double cover of the doubled
  filling is modelled by such a conformal torus (area `4 · Area(M)`, systole `≥ π`),
  then `Area(M) ≥ √3 π² / 8`.

The branched-cover construction itself (doubling, the 2-sheeted cover over four equatorial
points, uniformization) is not formalized: it enters only through the hypotheses of
`BranchedTorusModel`. Since `Area(M) ≥ 2π` is already known for disk fillings (Gromov,
via Pu), this bound is of interest only for genus `≥ 1` fillings.
-/

@[expose] public section

open intervalIntegral

namespace BranchedTorus

/-- Cauchy–Schwarz on the unit interval. -/
lemma sq_intervalIntegral_le {g : ℝ → ℝ} (hg : Continuous g) :
    (∫ t in (0 : ℝ)..1, g t) ^ 2 ≤ ∫ t in (0 : ℝ)..1, g t ^ 2 := by
  set c := ∫ t in (0 : ℝ)..1, g t
  have h0 : 0 ≤ ∫ t in (0 : ℝ)..1, (g t - c) ^ 2 :=
    integral_nonneg zero_le_one (fun t _ => sq_nonneg _)
  have hfun : (fun t => (g t - c) ^ 2) = fun t => (g t ^ 2 - (2 * c) * g t) + c ^ 2 := by
    funext t; ring
  rw [hfun, integral_add (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop),
    integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop),
    integral_const_mul] at h0
  simp only [integral_const, sub_zero, one_smul] at h0
  nlinarith

/-- **Loewner's conformal Cauchy–Schwarz lemma.** The torus `ℝ² / (ℤ v₁ + ℤ v₂)` with the
conformal metric `f² g₀` (in lattice coordinates `(t, s)`), where `v₁` is a shortest lattice
vector, and every loop `t ↦ t v₁ + s v₂` has `g`-length `|v₁| ∫₀¹ f(t, s) dt ≥ L`.
Then `Area(g) = |det(v₁, v₂)| ∫∫ f² ≥ (√3 / 2) L²`. -/
theorem conformal_loewner {x₁ y₁ x₂ y₂ L : ℝ} (f : ℝ → ℝ → ℝ)
    (hf : Continuous (Function.uncurry f)) (hdet : x₁ * y₂ - x₂ * y₁ ≠ 0)
    (hshort : ∀ m n : ℤ, (m, n) ≠ (0, 0) →
      x₁ ^ 2 + y₁ ^ 2 ≤ (m * x₁ + n * x₂) ^ 2 + (m * y₁ + n * y₂) ^ 2)
    (hL : 0 ≤ L)
    (hloop : ∀ s : ℝ, L ≤ √(x₁ ^ 2 + y₁ ^ 2) * ∫ t in (0 : ℝ)..1, f t s) :
    √3 / 2 * L ^ 2 ≤
      |x₁ * y₂ - x₂ * y₁| * ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, f t s ^ 2 := by
  have hA : 0 < x₁ ^ 2 + y₁ ^ 2 := by
    by_contra hc
    have hx : x₁ = 0 := by nlinarith [sq_nonneg x₁, sq_nonneg y₁]
    have hy : y₁ = 0 := by nlinarith [sq_nonneg x₁, sq_nonneg y₁]
    exact hdet (by simp [hx, hy])
  set ℓ := √(x₁ ^ 2 + y₁ ^ 2) with hℓ
  have hℓ2 : ℓ ^ 2 = x₁ ^ 2 + y₁ ^ 2 := Real.sq_sqrt hA.le
  have hℓpos : 0 < ℓ := Real.sqrt_pos.mpr hA
  have hlo := LoewnerTorus.loewner_flat_torus (s := ℓ) hdet
    (fun m n h => by rw [hℓ2]; exact hshort m n h)
  -- pointwise lower bound on the inner integral
  have hpt : ∀ s : ℝ, L ^ 2 / ℓ ^ 2 ≤ ∫ t in (0 : ℝ)..1, f t s ^ 2 := by
    intro s
    have hcs := sq_intervalIntegral_le (g := fun t => f t s)
      (hf.comp (Continuous.prodMk continuous_id continuous_const))
    have h1 : L / ℓ ≤ ∫ t in (0 : ℝ)..1, f t s := by
      rw [div_le_iff₀ hℓpos, mul_comm]; exact hloop s
    have h2 : (L / ℓ) ^ 2 ≤ (∫ t in (0 : ℝ)..1, f t s) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h1 2
    rw [div_pow] at h2
    exact h2.trans hcs
  have hcont : Continuous fun s => ∫ t in (0 : ℝ)..1, f t s ^ 2 := by
    have hF : Continuous (Function.uncurry fun s t => f t s ^ 2) :=
      (hf.comp continuous_swap).pow 2
    exact continuous_parametric_intervalIntegral_of_continuous' hF 0 1
  have hI : L ^ 2 / ℓ ^ 2 ≤ ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, f t s ^ 2 := by
    have := integral_mono_on zero_le_one
      (intervalIntegrable_const (μ := MeasureTheory.volume))
      (hcont.intervalIntegrable 0 1) (fun s _ => hpt s)
    simpa using this
  have hdet0 : 0 ≤ |x₁ * y₂ - x₂ * y₁| := abs_nonneg _
  have key : √3 / 2 * L ^ 2 = √3 / 2 * ℓ ^ 2 * (L ^ 2 / ℓ ^ 2) := by
    field_simp
  rw [key]
  have h3 : 0 ≤ √3 / 2 * ℓ ^ 2 := by positivity
  exact mul_le_mul hlo hI (by positivity) hdet0

/-- Distance on the circle of length `2π` between the opposite arcs `[π/2, π]` and
`[3π/2, 2π]` cut out by the branch points `0, π/2, π, 3π/2`. -/
theorem dist_opposite_arcs {x y : ℝ} (hx : Real.pi / 2 ≤ x ∧ x ≤ Real.pi)
    (hy : 3 * Real.pi / 2 ≤ y ∧ y ≤ 2 * Real.pi) :
    Real.pi / 2 ≤ dist (x : Circle2Pi) (y : Circle2Pi) := by
  have hπ := Real.pi_pos
  rw [dist_eq_norm, ← AddCircle.coe_sub, AddCircle.norm_eq]
  set k := round ((2 * Real.pi)⁻¹ * (x - y))
  have hr : |(2 * Real.pi)⁻¹ * (x - y) - (k : ℝ)| ≤ 1 / 2 := abs_sub_round _
  have e : (2 * Real.pi)⁻¹ * (x - y) * (2 * Real.pi) = x - y := by field_simp
  have hlo : -(3 : ℝ) / 4 ≤ (2 * Real.pi)⁻¹ * (x - y) := by
    rw [le_inv_mul_iff₀ (by positivity)]; linarith
  have hhi : (2 * Real.pi)⁻¹ * (x - y) ≤ -1 / 4 := by
    rw [inv_mul_le_iff₀ (by positivity)]; linarith
  have hk1 : (-2 : ℝ) < k := by
    have := (abs_le.mp hr).2; linarith
  have hk2 : (k : ℝ) < 1 := by
    have := (abs_le.mp hr).1; linarith
  have hk1' : (-2 : ℤ) < k := by exact_mod_cast hk1
  have hk2' : k < 1 := by exact_mod_cast hk2
  rcases (show k = -1 ∨ k = 0 by omega) with h | h
  · rw [h]; push_cast
    rw [abs_of_nonneg (by linarith)]; linarith
  · rw [h]; push_cast
    rw [abs_of_nonpos (by linarith)]; linarith

/-- In a filling without boundary shortcuts, the opposite arcs stay `π/2` apart in `M`;
hence a loop meeting both arcs twice has length `≥ π`. -/
theorem filling_dist_opposite_arcs {M : Type*} [MetricSpace M] [CompactSpace M]
    [MeasurableSpace M] [BorelSpace M] (F : IsometricFilling M) {x y : ℝ}
    (hx : Real.pi / 2 ≤ x ∧ x ≤ Real.pi) (hy : 3 * Real.pi / 2 ≤ y ∧ y ≤ 2 * Real.pi) :
    Real.pi / 2 ≤ dist (F.ι x) (F.ι y) := by
  rw [F.isometry_ι.dist_eq]; exact dist_opposite_arcs hx hy

/-- Conformal flat model of the 4-point branched double cover `T² → M ∪_{S¹} M` of a
filling `M`: lattice `ℤ v₁ + ℤ v₂` with `v₁` shortest, conformal factor `f`, and lifted
area `4 · Area(M)`. The field `loop_ge` records the systole bound `≥ π` coming from the
equatorial crossing lemma `filling_dist_opposite_arcs`. -/
structure BranchedTorusModel (areaM : ℝ) where
  x₁ : ℝ
  y₁ : ℝ
  x₂ : ℝ
  y₂ : ℝ
  f : ℝ → ℝ → ℝ
  cont : Continuous (Function.uncurry f)
  det_ne : x₁ * y₂ - x₂ * y₁ ≠ 0
  shortest : ∀ m n : ℤ, (m, n) ≠ (0, 0) →
    x₁ ^ 2 + y₁ ^ 2 ≤ (m * x₁ + n * x₂) ^ 2 + (m * y₁ + n * y₂) ^ 2
  loop_ge : ∀ s : ℝ, Real.pi ≤ √(x₁ ^ 2 + y₁ ^ 2) * ∫ t in (0 : ℝ)..1, f t s
  area_eq : 4 * areaM = |x₁ * y₂ - x₂ * y₁| * ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, f t s ^ 2

/-- **Branched-torus filling bound.** `Area(M) ≥ √3 π² / 8 ≈ 2.137`. -/
theorem branched_torus_area_bound {areaM : ℝ} (T : BranchedTorusModel areaM) :
    √3 * Real.pi ^ 2 / 8 ≤ areaM := by
  have h := conformal_loewner T.f T.cont T.det_ne T.shortest Real.pi_pos.le T.loop_ge
  rw [← T.area_eq] at h
  linarith

/-- Averaging the loop bound over the loop family: if every loop `t ↦ (t, s)` has
`ℓ ∫₀¹ f(t, s) dt ≥ L`, then `∫∫ f² ≥ L² / ℓ²`. -/
lemma averaged_sq_bound {ℓ L : ℝ} (f : ℝ → ℝ → ℝ) (hf : Continuous (Function.uncurry f))
    (hℓ : 0 < ℓ) (hL : 0 ≤ L) (hloop : ∀ s : ℝ, L ≤ ℓ * ∫ t in (0 : ℝ)..1, f t s) :
    L ^ 2 / ℓ ^ 2 ≤ ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, f t s ^ 2 := by
  have hpt : ∀ s : ℝ, L ^ 2 / ℓ ^ 2 ≤ ∫ t in (0 : ℝ)..1, f t s ^ 2 := by
    intro s
    have hcs := sq_intervalIntegral_le (g := fun t => f t s)
      (hf.comp (Continuous.prodMk continuous_id continuous_const))
    have h1 : L / ℓ ≤ ∫ t in (0 : ℝ)..1, f t s := by
      rw [div_le_iff₀ hℓ, mul_comm]; exact hloop s
    have h2 : (L / ℓ) ^ 2 ≤ (∫ t in (0 : ℝ)..1, f t s) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h1 2
    rw [div_pow] at h2
    exact h2.trans hcs
  have hcont : Continuous fun s => ∫ t in (0 : ℝ)..1, f t s ^ 2 := by
    have hF : Continuous (Function.uncurry fun s t => f t s ^ 2) :=
      (hf.comp continuous_swap).pow 2
    exact continuous_parametric_intervalIntegral_of_continuous' hF 0 1
  have := integral_mono_on zero_le_one
    (intervalIntegrable_const (μ := MeasureTheory.volume))
    (hcont.intervalIntegrable 0 1) (fun s _ => hpt s)
  simpa using this

/-- Fubini on the unit square for continuous integrands. -/
lemma iterated_swap (g : ℝ → ℝ → ℝ) (hg : Continuous (Function.uncurry g)) :
    ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, g t s
      = ∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1, g t s := by
  simp only [intervalIntegral.integral_of_le zero_le_one]
  have hint : MeasureTheory.Integrable (Function.uncurry fun s t => g t s)
      ((MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)).prod
        (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1))) := by
    rw [MeasureTheory.Measure.prod_restrict, ← MeasureTheory.Measure.volume_eq_prod]
    exact ((hg.comp continuous_swap).continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  exact MeasureTheory.integral_integral_swap hint

/-- **Rectangular conformal Loewner bound.** On the rectangular torus with sides `a, b`
and conformal factor `f` (lattice coordinates), if horizontal loops have length `≥ L₁`
and vertical loops length `≥ L₂`, then `Area = a b ∫∫ f² ≥ L₁ L₂`. -/
theorem rectangular_loewner {a b L₁ L₂ : ℝ} (f : ℝ → ℝ → ℝ)
    (hf : Continuous (Function.uncurry f)) (ha : 0 < a) (hb : 0 < b)
    (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂)
    (hh : ∀ s : ℝ, L₁ ≤ a * ∫ t in (0 : ℝ)..1, f t s)
    (hv : ∀ t : ℝ, L₂ ≤ b * ∫ s in (0 : ℝ)..1, f t s) :
    L₁ * L₂ ≤ a * b * ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, f t s ^ 2 := by
  set I := ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, f t s ^ 2
  have h1 : L₁ ^ 2 / a ^ 2 ≤ I := averaged_sq_bound f hf ha hL₁ hh
  have hswap : Continuous (Function.uncurry fun x y => f y x) := hf.comp continuous_swap
  have h2' := averaged_sq_bound (fun x y => f y x) hswap hb hL₂ hv
  have hsq : Continuous (Function.uncurry fun t s => f t s ^ 2) := hf.pow 2
  have h2 : L₂ ^ 2 / b ^ 2 ≤ I := by
    have e : I = ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, f s t ^ 2 :=
      iterated_swap (fun t s => f t s ^ 2) hsq
    rw [e]; exact h2'
  have hI : 0 ≤ I := (div_nonneg (sq_nonneg _) (sq_nonneg _)).trans h1
  have e1 : L₁ ^ 2 ≤ a ^ 2 * I := by rwa [div_le_iff₀ (by positivity), mul_comm] at h1
  have e2 : L₂ ^ 2 ≤ b ^ 2 * I := by rwa [div_le_iff₀ (by positivity), mul_comm] at h2
  have hp : (L₁ * L₂) ^ 2 ≤ (a * b * I) ^ 2 := by
    have := mul_le_mul e1 e2 (sq_nonneg _) (by positivity)
    nlinarith
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp hp

/-- Rectangular flat model of the branched torus (the equator is a real curve with real
points, so the conformal class is rectangular): both loop families have length `≥ π`. -/
structure RectBranchedTorusModel (areaM : ℝ) where
  a : ℝ
  b : ℝ
  a_pos : 0 < a
  b_pos : 0 < b
  f : ℝ → ℝ → ℝ
  cont : Continuous (Function.uncurry f)
  horiz_ge : ∀ s : ℝ, Real.pi ≤ a * ∫ t in (0 : ℝ)..1, f t s
  vert_ge : ∀ t : ℝ, Real.pi ≤ b * ∫ s in (0 : ℝ)..1, f t s
  area_eq : 4 * areaM = a * b * ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, f t s ^ 2

/-- **Rectangular branched-torus bound.** `Area(M) ≥ π² / 4 ≈ 2.467`. -/
theorem rect_branched_torus_area_bound {areaM : ℝ} (T : RectBranchedTorusModel areaM) :
    Real.pi ^ 2 / 4 ≤ areaM := by
  have h := rectangular_loewner T.f T.cont T.a_pos T.b_pos Real.pi_pos.le Real.pi_pos.le
    T.horiz_ge T.vert_ge
  rw [← T.area_eq] at h
  nlinarith

end BranchedTorus
