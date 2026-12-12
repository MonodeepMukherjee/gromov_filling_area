/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.PuCrofton
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.MeasureTheory.Integral.Lebesgue.Map
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Jenkins–Strebel cylinder decompositions and the Beurling area bound

A Jenkins–Strebel quadratic differential `q` on a filling `M` cuts `M` (up to the null critical
graph `Γ`) into flat cylinders `C_j ≅ (0, L_j) × (0, h_j)`, horizontal trajectories being the
segments `t ↦ (t, y)`. For a conformal metric `ρ² |q|` this module proves:

* `rect_area_ge` — Fubini + Cauchy–Schwarz on one cylinder: if every horizontal trajectory has
  `ρ`-length `≥ ℓ`, then `Area_ρ(C) ≥ ℓ² h / L`;
* `rect_area_eq_iff` — equality holds iff `ρ = ℓ / L` almost everywhere on the cylinder;
* `JenkinsStrebelDecomposition.area_eq` — `Area_{|q|}(M) = ∑ L_j h_j`;
* `extremal_area` — **Jenkins–Strebel extremal area theorem**
  `(∑ ℓ_j h_j)² ≤ Area_ρ(M) · ∑ L_j h_j`;
* `conformal_comparison` — with the normalisation `ℓ_j = L_j`, `Area_{|q|}(M) ≤ Area_ρ(M)`;
* `area_ge_hemisphere` — if moreover `Area_{|q|}(M) ≥ 2π`, then `Area_ρ(M)` is at least the
  area `PuCrofton.conformalArea 1 = 2π` of the round hemisphere.

## What this does *not* prove

The normalisation "every horizontal trajectory of `C_j` has `ρ`-length `≥ L_j`" is a
hypothesis. It does **not** follow from the filling condition `d_ρ ≥ d_{S¹}` on `∂M`: the round
hemisphere is `ρ² |q|` for `q = -(dz/z)²` (Mercator, `ρ = sech y`), and its horizontal
trajectories have length `2π sech y < 2π` (`mercator_trajectory_short`). Since no `|q|` metric
is round, the extremal case of the filling area conjecture lies outside the hypotheses, so this
module is a reduction lemma, not a proof of the conjecture. See
`scripts/jenkins_strebel_extremals.py` for the matching numerics.
-/

open MeasureTheory Set Real Function
open scoped ENNReal

@[expose] public section

namespace JenkinsStrebel

/-- The open flat cylinder chart `(0, L) × (0, h)`. -/
def rect (L h : ℝ) : Set (ℝ × ℝ) := Ioo 0 L ×ˢ Ioo 0 h

theorem measurableSet_rect (L h : ℝ) : MeasurableSet (rect L h) :=
  measurableSet_Ioo.prod measurableSet_Ioo

theorem volume_rect (L h : ℝ) :
    volume (rect L h) = ENNReal.ofReal L * ENNReal.ofReal h := by
  rw [rect, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo,
    sub_zero, sub_zero]

/-- Pointwise AM–GM `2ca ≤ a² + c²`, in `ℝ≥0∞`. -/
theorem amgm (a c : ℝ) :
    ENNReal.ofReal (2 * c * a) ≤ ENNReal.ofReal (a ^ 2) + ENNReal.ofReal (c ^ 2) := by
  rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (a - c)])

/-- Fubini over horizontal trajectories: a lower bound for every trajectory integral
integrates to a lower bound over the rectangle. -/
theorem fubini_lower {L h : ℝ} (g : ℝ × ℝ → ℝ≥0∞) (hg : Measurable g) (a : ℝ≥0∞)
    (hlen : ∀ y ∈ Ioo 0 h, a ≤ ∫⁻ t in Ioo 0 L, g (t, y)) :
    a * ENNReal.ofReal h ≤ ∫⁻ p in rect L h, g p := by
  rw [rect, Measure.volume_eq_prod, ← Measure.prod_restrict,
    lintegral_prod_symm _ hg.aemeasurable]
  calc a * ENNReal.ofReal h = ∫⁻ _y in Ioo 0 h, a := by
        rw [setLIntegral_const, Real.volume_Ioo, sub_zero]
    _ ≤ ∫⁻ y in Ioo 0 h, ∫⁻ t in Ioo 0 L, g (t, y) :=
        lintegral_mono_ae ((ae_restrict_iff' measurableSet_Ioo).2
          (Filter.Eventually.of_forall hlen))

/-- Arithmetic: `2(ℓ/L) · ℓ = 2 ℓ²/L`, split as a sum in `ℝ≥0∞`. -/
theorem ofReal_two_mul_split {L ℓ : ℝ} (hL : 0 < L) (hℓ : 0 ≤ ℓ) (k : ℝ) (hk : 0 ≤ k) :
    ENNReal.ofReal (2 * (ℓ / L)) * ENNReal.ofReal (ℓ * k) =
      ENNReal.ofReal (ℓ ^ 2 / L * k) + ENNReal.ofReal (ℓ ^ 2 / L * k) := by
  have h1 : 0 ≤ ℓ ^ 2 / L * k := by positivity
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add h1 h1]
  congr 1
  field_simp
  ring

/-- **Cauchy–Schwarz on one trajectory**: `ρ`-length `≥ ℓ` on `(0, L)` forces
`∫ ρ² ≥ ℓ² / L`. -/
theorem trajectory_sq_ge {L ℓ : ℝ} (hL : 0 < L) (hℓ : 0 ≤ ℓ) (f : ℝ → ℝ) (hf : Measurable f)
    (hlen : ENNReal.ofReal ℓ ≤ ∫⁻ t in Ioo 0 L, ENNReal.ofReal (f t)) :
    ENNReal.ofReal (ℓ ^ 2 / L) ≤ ∫⁻ t in Ioo 0 L, ENNReal.ofReal (f t ^ 2) := by
  set c := ℓ / L with hc
  have hc0 : 0 ≤ c := by positivity
  have hmf : Measurable fun t => ENNReal.ofReal (f t) := ENNReal.measurable_ofReal.comp hf
  have key : ENNReal.ofReal (2 * c) * ∫⁻ t in Ioo 0 L, ENNReal.ofReal (f t) ≤
      (∫⁻ t in Ioo 0 L, ENNReal.ofReal (f t ^ 2)) + ENNReal.ofReal (c ^ 2) * ENNReal.ofReal L := by
    rw [← lintegral_const_mul _ hmf]
    calc ∫⁻ t in Ioo 0 L, ENNReal.ofReal (2 * c) * ENNReal.ofReal (f t)
        ≤ ∫⁻ t in Ioo 0 L, (ENNReal.ofReal (f t ^ 2) + ENNReal.ofReal (c ^ 2)) := by
          refine lintegral_mono fun t => ?_
          rw [← ENNReal.ofReal_mul (by positivity)]
          exact amgm (f t) c
      _ = _ := by
          rw [lintegral_add_right _ measurable_const, setLIntegral_const, Real.volume_Ioo,
            sub_zero]
  have hlow := (mul_le_mul_right hlen (ENNReal.ofReal (2 * c))).trans key
  have e1 : ENNReal.ofReal (2 * c) * ENNReal.ofReal ℓ =
      ENNReal.ofReal (ℓ ^ 2 / L) + ENNReal.ofReal (ℓ ^ 2 / L) := by
    simpa using ofReal_two_mul_split hL hℓ 1 zero_le_one
  have e2 : ENNReal.ofReal (c ^ 2) * ENNReal.ofReal L = ENNReal.ofReal (ℓ ^ 2 / L) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [hc]
    field_simp
  rw [e1, e2] at hlow
  exact ENNReal.le_of_add_le_add_right ENNReal.ofReal_ne_top hlow

/-- **Beurling / Fubini–Cauchy–Schwarz on a flat cylinder**:
if every horizontal trajectory has `ρ`-length `≥ ℓ`, then `Area_ρ ≥ ℓ² h / L`. -/
theorem rect_area_ge {L h ℓ : ℝ} (hL : 0 < L) (_hh : 0 ≤ h) (hℓ : 0 ≤ ℓ) (ρ : ℝ × ℝ → ℝ)
    (hρ : Measurable ρ)
    (hlen : ∀ y ∈ Ioo 0 h, ENNReal.ofReal ℓ ≤ ∫⁻ t in Ioo 0 L, ENNReal.ofReal (ρ (t, y))) :
    ENNReal.ofReal (ℓ ^ 2 / L * h) ≤ ∫⁻ p in rect L h, ENNReal.ofReal (ρ p ^ 2) := by
  rw [ENNReal.ofReal_mul (by positivity)]
  refine fubini_lower _ (ENNReal.measurable_ofReal.comp (hρ.pow_const 2)) _ fun y hy => ?_
  exact trajectory_sq_ge hL hℓ (fun t => ρ (t, y)) (hρ.comp measurable_prodMk_right)
    (hlen y hy)

/-- The constant density `ρ = ℓ / L` attains the bound. -/
theorem rect_area_const {L h ℓ : ℝ} (hL : 0 < L) (_hh : 0 ≤ h) (_hℓ : 0 ≤ ℓ) :
    ∫⁻ _p in rect L h, ENNReal.ofReal ((ℓ / L) ^ 2) = ENNReal.ofReal (ℓ ^ 2 / L * h) := by
  rw [setLIntegral_const, volume_rect, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp

/-- **Equality case**: under the trajectory bound, `Area_ρ(C) = ℓ² h / L` iff `ρ = ℓ / L`
almost everywhere on the cylinder. -/
theorem rect_area_eq_iff {L h ℓ : ℝ} (hL : 0 < L) (hh : 0 ≤ h) (hℓ : 0 ≤ ℓ) (ρ : ℝ × ℝ → ℝ)
    (hρ : Measurable ρ) (hρ0 : ∀ p, 0 ≤ ρ p)
    (hlen : ∀ y ∈ Ioo 0 h, ENNReal.ofReal ℓ ≤ ∫⁻ t in Ioo 0 L, ENNReal.ofReal (ρ (t, y))) :
    ∫⁻ p in rect L h, ENNReal.ofReal (ρ p ^ 2) = ENNReal.ofReal (ℓ ^ 2 / L * h) ↔
      ∀ᵐ p ∂(volume.restrict (rect L h)), ρ p = ℓ / L := by
  set c := ℓ / L with hc
  constructor
  · intro heq
    -- `(ρ - c)² + 2cρ = ρ² + c²` pointwise
    have hpt : ∀ p, ENNReal.ofReal ((ρ p - c) ^ 2) + ENNReal.ofReal (2 * c) *
        ENNReal.ofReal (ρ p) = ENNReal.ofReal (ρ p ^ 2) + ENNReal.ofReal (c ^ 2) := by
      intro p
      have hc0 : 0 ≤ c := by positivity
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (sq_nonneg _)
        (by have := hρ0 p; positivity), ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
      congr 1
      ring
    have hm1 : Measurable fun p => ENNReal.ofReal ((ρ p - c) ^ 2) :=
      ENNReal.measurable_ofReal.comp ((hρ.sub_const c).pow_const 2)
    have hm2 : Measurable fun p => ENNReal.ofReal (ρ p) := ENNReal.measurable_ofReal.comp hρ
    have hint := congrArg (fun F => ∫⁻ p in rect L h, F p) (funext hpt)
    simp only at hint
    rw [lintegral_add_left hm1, lintegral_const_mul _ hm2, lintegral_add_right _
      measurable_const, heq, setLIntegral_const, volume_rect] at hint
    -- `∫ ρ ≥ ℓ h` by Fubini
    have hρint : ENNReal.ofReal (ℓ * h) ≤ ∫⁻ p in rect L h, ENNReal.ofReal (ρ p) := by
      rw [ENNReal.ofReal_mul hℓ]
      exact fubini_lower _ hm2 _ hlen
    have hsplit := ofReal_two_mul_split hL hℓ h hh
    have hcst : ENNReal.ofReal (c ^ 2) * (ENNReal.ofReal L * ENNReal.ofReal h) =
        ENNReal.ofReal (ℓ ^ 2 / L * h) := by
      rw [← rect_area_const hL hh hℓ, setLIntegral_const, volume_rect]
    rw [hcst, ← hsplit] at hint
    have hle : (∫⁻ p in rect L h, ENNReal.ofReal ((ρ p - c) ^ 2)) +
        ENNReal.ofReal (2 * c) * ENNReal.ofReal (ℓ * h) ≤
        0 + ENNReal.ofReal (2 * c) * ENNReal.ofReal (ℓ * h) := by
      calc _ ≤ (∫⁻ p in rect L h, ENNReal.ofReal ((ρ p - c) ^ 2)) +
            ENNReal.ofReal (2 * c) * ∫⁻ p in rect L h, ENNReal.ofReal (ρ p) := by
            gcongr
        _ = _ := by rw [hint, zero_add]
    have hzero := le_antisymm (ENNReal.le_of_add_le_add_right
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) hle) bot_le
    rw [lintegral_eq_zero_iff hm1] at hzero
    filter_upwards [hzero] with p hp
    have h2 : (ρ p - c) ^ 2 ≤ 0 := ENNReal.ofReal_eq_zero.1 hp
    nlinarith [sq_nonneg (ρ p - c)]
  · intro hae
    rw [← rect_area_const hL hh hℓ]
    refine lintegral_congr_ae ?_
    filter_upwards [hae] with p hp
    rw [hp]

/-! ### Jenkins–Strebel decompositions of a filling -/

/-- A Jenkins–Strebel cylinder decomposition of a measure space `(M, μ)` (`μ` = `|q|`-area):
finitely many disjoint open flat cylinders `C_j`, each the measure-preserving image of
`(0, L_j) × (0, h_j)`, whose complement (the critical graph `Γ`) is `μ`-null. -/
structure Decomposition (M : Type*) [MeasurableSpace M] (μ : Measure M) (ι : Type*)
    [Fintype ι] where
  /-- circumference of `C_j` -/
  L : ι → ℝ
  /-- height of `C_j` -/
  h : ι → ℝ
  L_pos : ∀ j, 0 < L j
  h_pos : ∀ j, 0 < h j
  /-- the open cylinders -/
  cyl : ι → Set M
  cyl_meas : ∀ j, MeasurableSet (cyl j)
  cyl_disj : Pairwise (Disjoint on cyl)
  /-- flat chart `(t, y) ↦ C_j`, horizontal trajectories are `t ↦ chart j (t, y)` -/
  chart : ι → ℝ × ℝ → M
  chart_meas : ∀ j, Measurable (chart j)
  chart_map : ∀ j, (volume.restrict (rect (L j) (h j))).map (chart j) = μ.restrict (cyl j)
  /-- the critical trajectory graph is null -/
  crit_null : μ (⋃ j, cyl j)ᶜ = 0

namespace Decomposition

variable {M : Type*} [MeasurableSpace M] {μ : Measure M} {ι : Type*} [Fintype ι]
  (D : Decomposition M μ ι)

/-- The critical graph `Γ = M \ ⋃ C_j`. -/
def crit : Set M := (⋃ j, D.cyl j)ᶜ

theorem measure_cyl (j : ι) :
    μ (D.cyl j) = ENNReal.ofReal (D.L j) * ENNReal.ofReal (D.h j) := by
  have := congrArg (fun ν : Measure M => ν univ) (D.chart_map j)
  simp only [Measure.map_apply (D.chart_meas j) MeasurableSet.univ, preimage_univ,
    Measure.restrict_apply_univ] at this
  rw [← this, volume_rect]

/-- **Area additivity**: `Area_{|q|}(M) = ∑ L_j h_j`. -/
theorem area_eq : μ univ = ∑ j, ENNReal.ofReal (D.L j * D.h j) := by
  have hU : μ univ = μ (⋃ j, D.cyl j) := by
    refine le_antisymm ?_ (measure_mono (subset_univ _))
    calc μ univ = μ ((⋃ j, D.cyl j) ∪ (⋃ j, D.cyl j)ᶜ) := by rw [union_compl_self]
      _ ≤ μ (⋃ j, D.cyl j) + μ (⋃ j, D.cyl j)ᶜ := measure_union_le _ _
      _ = μ (⋃ j, D.cyl j) := by rw [D.crit_null, add_zero]
  rw [hU, measure_iUnion D.cyl_disj D.cyl_meas, tsum_fintype]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [D.measure_cyl, ENNReal.ofReal_mul (D.L_pos j).le]

/-- `ρ`-area of `M` for the conformal metric `ρ² |q|`. -/
noncomputable def areaρ (_D : Decomposition M μ ι) (ρ : M → ℝ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (ρ x ^ 2) ∂μ

/-- `ρ`-length of the horizontal trajectory at height `y` of `C_j`. -/
noncomputable def trajLength (ρ : M → ℝ) (j : ι) (y : ℝ) : ℝ≥0∞ :=
  ∫⁻ t in Ioo 0 (D.L j), ENNReal.ofReal (ρ (D.chart j (t, y)))

theorem cyl_area_ge (ρ : M → ℝ) (hρ : Measurable ρ) (ℓ : ι → ℝ) (hℓ : ∀ j, 0 ≤ ℓ j)
    (hlen : ∀ j, ∀ y ∈ Ioo 0 (D.h j), ENNReal.ofReal (ℓ j) ≤ D.trajLength ρ j y) (j : ι) :
    ENNReal.ofReal (ℓ j ^ 2 / D.L j * D.h j) ≤ ∫⁻ x in D.cyl j, ENNReal.ofReal (ρ x ^ 2) ∂μ := by
  have hm : Measurable fun x => ENNReal.ofReal (ρ x ^ 2) :=
    ENNReal.measurable_ofReal.comp (hρ.pow_const 2)
  rw [← D.chart_map j, lintegral_map hm (D.chart_meas j)]
  exact rect_area_ge (D.L_pos j) (D.h_pos j).le (hℓ j) _ (hρ.comp (D.chart_meas j)) (hlen j)

/-- Summing the per-cylinder bounds over the disjoint cylinders. -/
theorem sum_cyl_le (ρ : M → ℝ) (hρ : Measurable ρ) (ℓ : ι → ℝ) (hℓ : ∀ j, 0 ≤ ℓ j)
    (hlen : ∀ j, ∀ y ∈ Ioo 0 (D.h j), ENNReal.ofReal (ℓ j) ≤ D.trajLength ρ j y) :
    ∑ j, ENNReal.ofReal (ℓ j ^ 2 / D.L j * D.h j) ≤ D.areaρ ρ := by
  calc ∑ j, ENNReal.ofReal (ℓ j ^ 2 / D.L j * D.h j)
      ≤ ∑ j, ∫⁻ x in D.cyl j, ENNReal.ofReal (ρ x ^ 2) ∂μ :=
        Finset.sum_le_sum fun j _ => D.cyl_area_ge ρ hρ ℓ hℓ hlen j
    _ = ∫⁻ x in ⋃ j, D.cyl j, ENNReal.ofReal (ρ x ^ 2) ∂μ := by
        rw [lintegral_iUnion D.cyl_meas D.cyl_disj, tsum_fintype]
    _ ≤ D.areaρ ρ := setLIntegral_le_lintegral _ _

/-- Real Cauchy–Schwarz (Sedrakyan): `(∑ ℓ h)² ≤ (∑ ℓ² h / L)(∑ L h)`. -/
theorem sum_cs (ℓ : ι → ℝ) :
    (∑ j, ℓ j * D.h j) ^ 2 ≤ (∑ j, ℓ j ^ 2 / D.L j * D.h j) * ∑ j, D.L j * D.h j := by
  have hg : ∀ j ∈ (Finset.univ : Finset ι), 0 < D.L j * D.h j :=
    fun j _ => mul_pos (D.L_pos j) (D.h_pos j)
  have hS := Finset.sq_sum_div_le_sum_sq_div Finset.univ (fun j => ℓ j * D.h j) hg
  have hterm : ∀ j, (ℓ j * D.h j) ^ 2 / (D.L j * D.h j) = ℓ j ^ 2 / D.L j * D.h j := by
    intro j
    have := (D.L_pos j).ne'
    have := (D.h_pos j).ne'
    field_simp
  simp only [hterm] at hS
  rcases (Finset.univ : Finset ι).eq_empty_or_nonempty with he | hne
  · simp [he]
  · have hpos : 0 < ∑ j, D.L j * D.h j := Finset.sum_pos hg hne
    exact (div_le_iff₀ hpos).1 hS

/-- **Jenkins–Strebel extremal area theorem**:
`(∑ ℓ_j h_j)² ≤ Area_ρ(M) · ∑ L_j h_j`. -/
theorem extremal_area (ρ : M → ℝ) (hρ : Measurable ρ) (ℓ : ι → ℝ) (hℓ : ∀ j, 0 ≤ ℓ j)
    (hlen : ∀ j, ∀ y ∈ Ioo 0 (D.h j), ENNReal.ofReal (ℓ j) ≤ D.trajLength ρ j y) :
    ENNReal.ofReal ((∑ j, ℓ j * D.h j) ^ 2) ≤
      D.areaρ ρ * ENNReal.ofReal (∑ j, D.L j * D.h j) := by
  have hnn : ∀ j ∈ (Finset.univ : Finset ι), 0 ≤ ℓ j ^ 2 / D.L j * D.h j :=
    fun j _ => by have := D.L_pos j; have := D.h_pos j; positivity
  calc ENNReal.ofReal ((∑ j, ℓ j * D.h j) ^ 2)
      ≤ ENNReal.ofReal ((∑ j, ℓ j ^ 2 / D.L j * D.h j) * ∑ j, D.L j * D.h j) :=
        ENNReal.ofReal_le_ofReal (D.sum_cs ℓ)
    _ = ENNReal.ofReal (∑ j, ℓ j ^ 2 / D.L j * D.h j) *
          ENNReal.ofReal (∑ j, D.L j * D.h j) :=
        ENNReal.ofReal_mul (Finset.sum_nonneg hnn)
    _ ≤ D.areaρ ρ * ENNReal.ofReal (∑ j, D.L j * D.h j) := by
        refine mul_le_mul_left ?_ _
        rw [ENNReal.ofReal_sum_of_nonneg hnn]
        exact D.sum_cyl_le ρ hρ ℓ hℓ hlen

/-- **Conformal comparison**: if every horizontal trajectory of `C_j` is at least as long for
`ρ² |q|` as for `|q|` (`ℓ_j = L_j`), then `Area_{|q|}(M) ≤ Area_ρ(M)`. -/
theorem conformal_comparison (ρ : M → ℝ) (hρ : Measurable ρ)
    (hlen : ∀ j, ∀ y ∈ Ioo 0 (D.h j), ENNReal.ofReal (D.L j) ≤ D.trajLength ρ j y) :
    μ univ ≤ D.areaρ ρ := by
  have h := D.sum_cyl_le ρ hρ D.L (fun j => (D.L_pos j).le) hlen
  rw [D.area_eq]
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_)) h
  congr 1
  have := (D.L_pos j).ne'
  field_simp

/-- **Hemisphere comparison**: under the normalisation `ℓ_j = L_j`, a Jenkins–Strebel flat
area `≥ 2π` gives `Area_ρ(M) ≥ 2π = PuCrofton.conformalArea 1` (the round hemisphere). -/
theorem area_ge_hemisphere (ρ : M → ℝ) (hρ : Measurable ρ)
    (hlen : ∀ j, ∀ y ∈ Ioo 0 (D.h j), ENNReal.ofReal (D.L j) ≤ D.trajLength ρ j y)
    (hq : ENNReal.ofReal (2 * π) ≤ μ univ) :
    PuCrofton.conformalArea 1 ≤ D.areaρ ρ := by
  rw [PuCrofton.conformalArea_one]
  exact hq.trans (D.conformal_comparison ρ hρ hlen)

end Decomposition

/-- Non-vacuity: the flat rectangle `(0, L) × (0, h)` is a one-cylinder decomposition. -/
def rectDecomposition (L h : ℝ) (hL : 0 < L) (hh : 0 < h) :
    Decomposition (ℝ × ℝ) (volume.restrict (rect L h)) Unit where
  L := fun _ => L
  h := fun _ => h
  L_pos := fun _ => hL
  h_pos := fun _ => hh
  cyl := fun _ => rect L h
  cyl_meas := fun _ => measurableSet_rect L h
  cyl_disj := fun a b hab => (hab (Subsingleton.elim a b)).elim
  chart := fun _ => id
  chart_meas := fun _ => measurable_id
  chart_map := fun _ => by
    rw [Measure.map_id, Measure.restrict_restrict (measurableSet_rect L h), inter_self]
  crit_null := by
    rw [Measure.restrict_apply (MeasurableSet.iUnion fun _ => measurableSet_rect L h).compl,
      iUnion_const, compl_inter_self, measure_empty]

/-- The rectangle model has `|q|`-area `L h`. -/
theorem rectDecomposition_area (L h : ℝ) (hL : 0 < L) (hh : 0 < h) :
    (volume.restrict (rect L h)) univ = ENNReal.ofReal (L * h) := by
  simpa [rectDecomposition] using (rectDecomposition L h hL hh).area_eq

/-- **Obstruction for the hemisphere.** In the Mercator picture the round hemisphere is
`ρ² |q|` on the half-infinite cylinder of circumference `2π`, `ρ = sech y`; every horizontal
trajectory above the boundary is strictly shorter than `L = 2π`, so the normalisation of
`conformal_comparison` fails for the extremal filling. -/
theorem mercator_trajectory_short {y : ℝ} (hy : y ≠ 0) : 2 * π / Real.cosh y < 2 * π := by
  have h1 : 1 < Real.cosh y := Real.one_lt_cosh.2 hy
  rw [div_lt_iff₀ (Real.cosh_pos y)]
  nlinarith [pi_pos]

end JenkinsStrebel
