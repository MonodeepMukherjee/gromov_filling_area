/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.AntipodalRadius
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Gromov's antipodal gluing `M / ~` of an isometric filling

Gromov's proof of the filling area conjecture for disks glues antipodal boundary points of the
filling, `F.ι θ ~ F.ι (θ + π)`. For a disk the result is a projective plane, and Pu's systolic
inequality applies to it. This module builds the glued metric space for an **arbitrary**
`F : IsometricFilling M` and proves the metric facts that the reduction uses.

## The quotient metric

Gluing the pairs `(ι θ, ι (θ + π))` gives the quotient pseudometric

`D(x, y) = min (d(x, y)) (inf_θ d(x, ι θ) + d(ι (θ + π), y))`.

A chain of jumps through the seam reduces to at most one jump. Two consecutive jumps around a
boundary arc can be removed because `ι` is isometric and the antipodal map is an isometry of the
circle, `d(ι (θ + π), ι φ) = d(ι θ, ι (φ + π))` (`dist_ι_add_halfTurn_comm`). That is the
fourth case of `antiDist_triangle`.

## Main results

* `antipodalRel F`: the equivalence relation `x = y ∨ ∃ θ, x = ι θ ∧ y = ι (θ + π)`.
* `antiDist`: the pseudometric `D` on `M`, with `antiDist_triangle`, `antiDist_comm` and
  `antiDist_eq_zero_iff` (`D x y = 0 ↔ x ~ y`; the infimum over `θ` is attained).
* `AntipodalQuotient F`: the quotient `Quotient (antipodalRel F)`, as a type synonym so that the
  metric topology does not clash with Mathlib's quotient-topology instance on `Quotient`. It
  carries `quotientDist` (`D` read on classes), a `MetricSpace` instance, `CompactSpace`, and the
  Borel structure for `μH[2]`.
* `lipschitzWith_proj`: the quotient map is `1`-Lipschitz. `isQuotientMap_proj`: it is a
  topological quotient map, so the metric realizes the topological gluing `M / ~`.
* `antiDist_eq_dist_of_le`: **local isometry**, `D(x, y) = d(x, y)` whenever `d(x, y) ≤ π/2`,
  at every point including the boundary.
* `hausdorffMeasure_quotient_eq`: **area is preserved**, `μH[2](M / ~) = μH[2](M)`. The quotient
  map is `1`-Lipschitz; conversely it does not shrink sets at distance `≥ r` from the boundary
  (`hausdorffMeasure_le_image_of_local_expand`), and the boundary is `μH[2]`-null because it has
  Hausdorff dimension `≤ 1`.
* `pi_le_eVariationOn_proj`: **systolic bound**. A path in `M` joining antipodal boundary points
  closes up to a loop in `M / ~` (`proj_ι_eq`) of length `≥ π`.
* `pi_le_sum_eVariationOn_of_odd_chain`: a loop of `M / ~` that crosses the seam an odd number
  `m + 1` of times lifts to paths in `M` of total length `≥ π`, because the boundary
  displacements add up to `(m + 1) π ≡ π (mod 2π)`.
* `antipodalQuotientRP2`: the summary statement.

These facts are what Gromov's reduction of the disk case to Pu's systolic inequality on `RP²`
needs from the gluing. What is **not** formalized here: that `M / ~` is a surface, that the loops
of the last two items are exactly the non-contractible ones, and Pu's systolic inequality for
arbitrary metrics on `RP²` (only its conformal case, `PuCrofton`, is in the repository).
-/

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal NNReal

@[expose] public section

noncomputable section

namespace AntipodalQuotientRP2

instance fact_two_pi_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-! ### The half turn of the circle -/

/-- The half turn `π` of `Circle2Pi`. -/
abbrev halfTurn : Circle2Pi := ((Real.pi : ℝ) : Circle2Pi)

theorem halfTurn_add_halfTurn : halfTurn + halfTurn = 0 := by
  rw [halfTurn, ← AddCircle.coe_add, show Real.pi + Real.pi = 2 * Real.pi by ring,
    AddCircle.coe_period]

theorem add_halfTurn_add_halfTurn (θ : Circle2Pi) : θ + halfTurn + halfTurn = θ := by
  rw [add_assoc, halfTurn_add_halfTurn, add_zero]

theorem norm_halfTurn : ‖halfTurn‖ = Real.pi := by
  have h := circle2Pi_dist_add_pi 0
  rwa [zero_add, dist_zero_left] at h

/-- The antipodal map is compatible with distances: `d(θ + π, φ) = d(θ, φ + π)`. -/
theorem dist_add_halfTurn_comm (θ φ : Circle2Pi) :
    dist (θ + halfTurn) φ = dist θ (φ + halfTurn) := by
  rw [dist_eq_norm, dist_eq_norm]
  congr 1
  calc θ + halfTurn - φ = θ - (φ + halfTurn) + (halfTurn + halfTurn) := by abel
    _ = θ - (φ + halfTurn) := by rw [halfTurn_add_halfTurn, add_zero]

/-- An odd multiple of the half turn is the half turn. -/
theorem nsmul_halfTurn_odd (t : ℕ) : (2 * t + 1) • halfTurn = halfTurn := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [show 2 * (t + 1) + 1 = (2 * t + 1) + 2 by ring, add_nsmul, ih, two_nsmul,
      halfTurn_add_halfTurn, add_zero]

variable {M : Type*} [MetricSpace M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
variable (F : IsometricFilling M)

/-! ### Boundary facts -/

theorem dist_ι_halfTurn (θ : Circle2Pi) : dist (F.ι θ) (F.ι (θ + halfTurn)) = Real.pi := by
  rw [F.isometry_ι.dist_eq]
  exact circle2Pi_dist_add_pi θ

theorem dist_ι_add_halfTurn_comm (θ φ : Circle2Pi) :
    dist (F.ι (θ + halfTurn)) (F.ι φ) = dist (F.ι θ) (F.ι (φ + halfTurn)) := by
  rw [F.isometry_ι.dist_eq, F.isometry_ι.dist_eq, dist_add_halfTurn_comm]

/-! ### The antipodal relation -/

/-- **Gromov's antipodal gluing**: `x ~ y` iff `x = y` or `(x, y) = (ι θ, ι (θ + π))`. -/
def antipodalRel : Setoid M where
  r x y := x = y ∨ ∃ θ, x = F.ι θ ∧ y = F.ι (θ + halfTurn)
  iseqv := by
    refine ⟨fun _ => Or.inl rfl, ?_, ?_⟩
    · rintro x y (rfl | ⟨θ, rfl, rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨θ + halfTurn, rfl, by rw [add_halfTurn_add_halfTurn]⟩
    · rintro x y z (rfl | ⟨θ, rfl, rfl⟩) (rfl | ⟨φ, hφ, rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨φ, hφ, rfl⟩
      · exact Or.inr ⟨θ, rfl, rfl⟩
      · have h := F.isometry_ι.injective hφ
        subst h
        left
        rw [add_halfTurn_add_halfTurn]

/-! ### The quotient pseudometric -/

/-- The jump term `inf_θ d(x, ι θ) + d(ι (θ + π), y)`: the shortest route from `x` to `y` that
passes through the glued seam once. -/
def jump (x y : M) : ℝ := ⨅ θ : Circle2Pi, dist x (F.ι θ) + dist (F.ι (θ + halfTurn)) y

theorem bddBelow_jump (x y : M) :
    BddBelow (range fun θ : Circle2Pi => dist x (F.ι θ) + dist (F.ι (θ + halfTurn)) y) :=
  ⟨0, by rintro _ ⟨θ, rfl⟩; exact add_nonneg dist_nonneg dist_nonneg⟩

theorem jump_le (x y : M) (θ : Circle2Pi) :
    jump F x y ≤ dist x (F.ι θ) + dist (F.ι (θ + halfTurn)) y :=
  ciInf_le (bddBelow_jump F x y) θ

theorem le_jump {x y : M} {c : ℝ} (h : ∀ θ, c ≤ dist x (F.ι θ) + dist (F.ι (θ + halfTurn)) y) :
    c ≤ jump F x y :=
  le_ciInf h

theorem jump_nonneg (x y : M) : 0 ≤ jump F x y :=
  le_jump F fun _ => add_nonneg dist_nonneg dist_nonneg

/-- The infimum defining `jump` is attained (the circle is compact). -/
theorem exists_jump_eq (x y : M) :
    ∃ θ, jump F x y = dist x (F.ι θ) + dist (F.ι (θ + halfTurn)) y := by
  have hι := F.isometry_ι.continuous
  have hc : Continuous fun θ : Circle2Pi => dist x (F.ι θ) + dist (F.ι (θ + halfTurn)) y :=
    (continuous_const.dist hι).add
      ((hι.comp (continuous_id.add continuous_const)).dist continuous_const)
  obtain ⟨θ, -, hθ⟩ := isCompact_univ.exists_isMinOn univ_nonempty hc.continuousOn
  exact ⟨θ, le_antisymm (jump_le F x y θ)
    (le_jump F fun φ => isMinOn_iff.1 hθ φ (mem_univ _))⟩

theorem jump_comm (x y : M) : jump F x y = jump F y x := by
  have key : ∀ x y : M, jump F y x ≤ jump F x y := by
    intro x y
    refine le_jump F fun θ => ?_
    have h := jump_le F y x (θ + halfTurn)
    rw [add_halfTurn_add_halfTurn, dist_comm y, dist_comm (F.ι θ)] at h
    linarith
  exact le_antisymm (key y x) (key x y)

theorem jump_le_dist_add_jump (x y z : M) : jump F x z ≤ dist x y + jump F y z := by
  have h : ∀ θ, jump F x z - dist x y ≤ dist y (F.ι θ) + dist (F.ι (θ + halfTurn)) z := by
    intro θ
    have h1 := jump_le F x z θ
    have h2 := dist_triangle x y (F.ι θ)
    linarith
  linarith [le_jump F h]

theorem jump_le_jump_add_dist (x y z : M) : jump F x z ≤ jump F x y + dist y z := by
  have h : ∀ θ, jump F x z - dist y z ≤ dist x (F.ι θ) + dist (F.ι (θ + halfTurn)) y := by
    intro θ
    have h1 := jump_le F x z θ
    have h2 := dist_triangle (F.ι (θ + halfTurn)) y z
    linarith
  linarith [le_jump F h]

/-- Two jumps cancel: `d(x, z) ≤ jump(x, y) + jump(y, z)`. -/
theorem dist_le_jump_add_jump (x y z : M) : dist x z ≤ jump F x y + jump F y z := by
  have h1 : ∀ θ φ, dist x z ≤ (dist x (F.ι θ) + dist (F.ι (θ + halfTurn)) y) +
      (dist y (F.ι φ) + dist (F.ι (φ + halfTurn)) z) := by
    intro θ φ
    have e := dist_ι_add_halfTurn_comm F θ φ
    have t1 := dist_triangle (F.ι (θ + halfTurn)) y (F.ι φ)
    have t2 := dist_triangle x (F.ι θ) (F.ι (φ + halfTurn))
    have t3 := dist_triangle x (F.ι (φ + halfTurn)) z
    linarith
  have h2 : ∀ φ, dist x z - (dist y (F.ι φ) + dist (F.ι (φ + halfTurn)) z) ≤ jump F x y :=
    fun φ => le_jump F fun θ => by linarith [h1 θ φ]
  have h3 : dist x z - jump F x y ≤ jump F y z := le_jump F fun φ => by linarith [h2 φ]
  linarith

/-- The quotient pseudometric `D(x, y) = min (d(x, y)) (jump(x, y))`. -/
def antiDist (x y : M) : ℝ := min (dist x y) (jump F x y)

theorem antiDist_le_dist (x y : M) : antiDist F x y ≤ dist x y := min_le_left _ _

theorem antiDist_le_jump (x y : M) : antiDist F x y ≤ jump F x y := min_le_right _ _

theorem antiDist_nonneg (x y : M) : 0 ≤ antiDist F x y := le_min dist_nonneg (jump_nonneg F x y)

theorem antiDist_self (x : M) : antiDist F x x = 0 :=
  le_antisymm ((antiDist_le_dist F x x).trans_eq (dist_self x)) (antiDist_nonneg F x x)

theorem antiDist_comm (x y : M) : antiDist F x y = antiDist F y x := by
  rw [antiDist, antiDist, dist_comm, jump_comm]

theorem antiDist_triangle (x y z : M) : antiDist F x z ≤ antiDist F x y + antiDist F y z := by
  unfold antiDist
  rcases min_choice (dist x y) (jump F x y) with h1 | h1 <;>
    rcases min_choice (dist y z) (jump F y z) with h2 | h2 <;> rw [h1, h2]
  · exact (min_le_left _ _).trans (dist_triangle x y z)
  · exact (min_le_right _ _).trans (jump_le_dist_add_jump F x y z)
  · exact (min_le_right _ _).trans (jump_le_jump_add_dist F x y z)
  · exact (min_le_left _ _).trans (dist_le_jump_add_jump F x y z)

/-- `D` vanishes exactly on glued pairs. -/
theorem antiDist_eq_zero_iff (x y : M) : antiDist F x y = 0 ↔ (antipodalRel F).r x y := by
  constructor
  · intro h
    rcases min_choice (dist x y) (jump F x y) with h1 | h1
    · left
      rw [antiDist, h1] at h
      exact dist_eq_zero.1 h
    · right
      obtain ⟨θ, hθ⟩ := exists_jump_eq F x y
      rw [antiDist, h1, hθ] at h
      have ha : 0 ≤ dist x (F.ι θ) := dist_nonneg
      have hb : 0 ≤ dist (F.ι (θ + halfTurn)) y := dist_nonneg
      exact ⟨θ, dist_eq_zero.1 (by linarith), (dist_eq_zero.1 (by linarith)).symm⟩
  · rintro (rfl | ⟨θ, rfl, rfl⟩)
    · exact antiDist_self F _
    · refine le_antisymm ((antiDist_le_jump F _ _).trans ((jump_le F _ _ θ).trans_eq ?_))
        (antiDist_nonneg F _ _)
      simp

theorem antiDist_congr_left {x x' y : M} (h : (antipodalRel F).r x x') :
    antiDist F x y = antiDist F x' y := by
  have h0 : antiDist F x x' = 0 := (antiDist_eq_zero_iff F x x').2 h
  have h1 := antiDist_triangle F x x' y
  have h2 := antiDist_triangle F x' x y
  rw [antiDist_comm F x' x, h0] at h2
  rw [h0] at h1
  linarith

/-! ### The glued space -/

/-- **Gromov's glued space `M / ~`.** A type synonym for `Quotient (antipodalRel F)`, so that
its metric topology does not clash with the quotient-topology instance on `Quotient`
(`isQuotientMap_proj` shows the two topologies agree). -/
def AntipodalQuotient : Type _ := Quotient (antipodalRel F)

/-- The quotient map `M → M / ~`. -/
def proj (x : M) : AntipodalQuotient F := Quotient.mk (antipodalRel F) x

theorem proj_surjective : Function.Surjective (proj F) := fun p => Quotient.exists_rep p

theorem proj_eq_proj_iff (x y : M) : proj F x = proj F y ↔ (antipodalRel F).r x y :=
  Quotient.eq

/-- Antipodal boundary points are glued. -/
theorem proj_ι_eq (θ : Circle2Pi) : proj F (F.ι θ) = proj F (F.ι (θ + halfTurn)) :=
  (proj_eq_proj_iff F _ _).2 (Or.inr ⟨θ, rfl, rfl⟩)

/-- The **quotient distance**: `D` read on classes. -/
def quotientDist (p q : AntipodalQuotient F) : ℝ :=
  Quotient.lift₂ (antiDist F) (fun x₁ y₁ x₂ y₂ hx hy => by
    rw [antiDist_congr_left F hx, antiDist_comm F x₂, antiDist_congr_left F hy, antiDist_comm])
    p q

theorem quotientDist_proj (x y : M) : quotientDist F (proj F x) (proj F y) = antiDist F x y :=
  rfl

instance instMetricSpace : MetricSpace (AntipodalQuotient F) where
  dist := quotientDist F
  dist_self p := by
    obtain ⟨x, rfl⟩ := proj_surjective F p
    exact antiDist_self F x
  dist_comm p q := by
    obtain ⟨x, rfl⟩ := proj_surjective F p
    obtain ⟨y, rfl⟩ := proj_surjective F q
    exact antiDist_comm F x y
  dist_triangle p q r := by
    obtain ⟨x, rfl⟩ := proj_surjective F p
    obtain ⟨y, rfl⟩ := proj_surjective F q
    obtain ⟨z, rfl⟩ := proj_surjective F r
    exact antiDist_triangle F x y z
  eq_of_dist_eq_zero {p q} h := by
    obtain ⟨x, rfl⟩ := proj_surjective F p
    obtain ⟨y, rfl⟩ := proj_surjective F q
    exact (proj_eq_proj_iff F x y).2 ((antiDist_eq_zero_iff F x y).1 h)

theorem dist_proj (x y : M) : dist (proj F x) (proj F y) = antiDist F x y := rfl

/-- The quotient map is `1`-Lipschitz. -/
theorem lipschitzWith_proj : LipschitzWith 1 (proj F) :=
  LipschitzWith.of_dist_le_mul fun x y => by
    rw [dist_proj, NNReal.coe_one, one_mul]
    exact antiDist_le_dist F x y

instance instCompactSpace : CompactSpace (AntipodalQuotient F) :=
  ⟨by rw [← (proj_surjective F).range_eq]; exact isCompact_range (lipschitzWith_proj F).continuous⟩

instance instMeasurableSpace : MeasurableSpace (AntipodalQuotient F) := borel _

instance instBorelSpace : BorelSpace (AntipodalQuotient F) := ⟨rfl⟩

/-- The metric quotient is the topological quotient: `proj` is a quotient map. -/
theorem isQuotientMap_proj : IsQuotientMap (proj F) :=
  (lipschitzWith_proj F).continuous.isClosedMap.isQuotientMap (lipschitzWith_proj F).continuous
    (proj_surjective F)

/-! ### Local isometry -/

theorem pi_sub_dist_le_jump (x y : M) : Real.pi - dist x y ≤ jump F x y :=
  le_jump F fun θ => by
    have h1 := dist_ι_halfTurn F θ
    have h2 := dist_triangle (F.ι θ) x (F.ι (θ + halfTurn))
    have h3 := dist_triangle x y (F.ι (θ + halfTurn))
    rw [dist_comm (F.ι θ) x] at h2
    rw [dist_comm (F.ι (θ + halfTurn)) y]
    linarith

/-- **Local isometry at scale `π/2`.** The gluing does not change distances `≤ π/2`, at any
point, boundary included. -/
theorem antiDist_eq_dist_of_le {x y : M} (h : dist x y ≤ Real.pi / 2) :
    antiDist F x y = dist x y := by
  have := pi_sub_dist_le_jump F x y
  exact min_eq_left (by linarith)

theorem dist_proj_eq_of_le {x y : M} (h : dist x y ≤ Real.pi / 2) :
    dist (proj F x) (proj F y) = dist x y :=
  antiDist_eq_dist_of_le F h

/-- Points at distance `≥ r` from the boundary circle. -/
def awayFrom (r : ℝ) : Set M := {x | r ≤ infDist x (range F.ι)}

theorem two_mul_le_jump {r : ℝ} {x y : M} (hx : x ∈ awayFrom F r) (hy : y ∈ awayFrom F r) :
    2 * r ≤ jump F x y :=
  le_jump F fun θ => by
    have h1 : infDist x (range F.ι) ≤ dist x (F.ι θ) := infDist_le_dist_of_mem (mem_range_self θ)
    have h2 : infDist y (range F.ι) ≤ dist y (F.ι (θ + halfTurn)) :=
      infDist_le_dist_of_mem (mem_range_self _)
    rw [dist_comm (F.ι (θ + halfTurn)) y]
    simp only [awayFrom, mem_setOf_eq] at hx hy
    linarith

/-- Away from the boundary the gluing does not change distances `< 2r`. -/
theorem antiDist_eq_dist_of_lt {r : ℝ} {x y : M} (hx : x ∈ awayFrom F r)
    (hy : y ∈ awayFrom F r) (h : antiDist F x y < 2 * r) : antiDist F x y = dist x y := by
  have hj := two_mul_le_jump F hx hy
  rcases min_choice (dist x y) (jump F x y) with h1 | h1
  · exact h1
  · rw [antiDist, h1] at h
    exact absurd h (not_lt.2 hj)

/-! ### Area -/

/-- **Scale-limited expansion does not decrease `μH[d]`.** If `edist x y ≤ edist (f x) (f y)` for
all `x, y ∈ s` whose images are closer than `R`, then `μH[d] s ≤ μH[d] (f '' s)`: preimages of a
fine cover of `f '' s` form a cover of `s` with no larger diameters. -/
theorem hausdorffMeasure_le_image_of_local_expand {X Y : Type*} [EMetricSpace X]
    [MeasurableSpace X] [BorelSpace X] [EMetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {f : X → Y} {s : Set X} {R : ℝ} (hR : 0 < R)
    (h : ∀ x ∈ s, ∀ y ∈ s, edist (f x) (f y) < ENNReal.ofReal R → edist x y ≤ edist (f x) (f y))
    {d : ℝ} (hd : 0 ≤ d) : μH[d] s ≤ μH[d] (f '' s) := by
  simp only [Measure.hausdorffMeasure_apply]
  refine iSup₂_le fun r hr => ?_
  have hR2 : (0 : ℝ≥0∞) < ENNReal.ofReal (R / 2) := ENNReal.ofReal_pos.2 (half_pos hR)
  have hRlt : ENNReal.ofReal (R / 2) < ENNReal.ofReal R :=
    (ENNReal.ofReal_lt_ofReal_iff hR).2 (half_lt_self hR)
  refine le_iSup₂_of_le (min r (ENNReal.ofReal (R / 2))) (lt_min hr hR2) ?_
  refine le_iInf₂ fun t hst => le_iInf fun ht => ?_
  have hdiam : ∀ n, ediam (s ∩ f ⁻¹' t n) ≤ ediam (t n) := by
    intro n
    refine ediam_le fun x hx y hy => ?_
    have hfxy : edist (f x) (f y) ≤ ediam (t n) := edist_le_ediam_of_mem hx.2 hy.2
    have hlt : edist (f x) (f y) < ENNReal.ofReal R :=
      lt_of_le_of_lt (hfxy.trans ((ht n).trans (min_le_right _ _))) hRlt
    exact (h x hx.1 y hy.1 hlt).trans hfxy
  refine iInf₂_le_of_le (fun n => s ∩ f ⁻¹' t n) ?_
    (iInf_le_of_le (fun n => (hdiam n).trans ((ht n).trans (min_le_left _ _))) ?_)
  · intro x hx
    obtain ⟨n, hn⟩ := mem_iUnion.1 (hst (mem_image_of_mem f hx))
    exact mem_iUnion.2 ⟨n, hx, hn⟩
  · refine ENNReal.tsum_le_tsum fun n => iSup_le fun hne => ?_
    obtain ⟨x, -, hx⟩ := hne
    exact le_iSup_of_le ⟨f x, hx⟩ (ENNReal.rpow_le_rpow (hdiam n) hd)

/-- The boundary circle is `μH[2]`-null: it is a Lipschitz image of `ℝ`, of dimension `1`. -/
theorem muH_range_ι : μH[2] (range F.ι) = 0 := by
  have hmk : LipschitzWith 1 (fun t : ℝ => (t : Circle2Pi)) := by
    refine LipschitzWith.of_dist_le_mul fun s t => ?_
    simp only [NNReal.coe_one, one_mul, dist_eq_norm]
    rw [← AddCircle.coe_sub]
    exact QuotientAddGroup.norm_mk_le_norm
  have hcomp : LipschitzWith 1 (F.ι ∘ fun t : ℝ => (t : Circle2Pi)) := by
    have := F.isometry_ι.lipschitz.comp hmk
    rwa [mul_one] at this
  have hrange : range (F.ι ∘ fun t : ℝ => (t : Circle2Pi)) = range F.ι := by
    refine Subset.antisymm (range_comp_subset_range _ _) ?_
    rintro _ ⟨θ, rfl⟩
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective θ
    exact ⟨t, rfl⟩
  have hdim : dimH (range F.ι) < ((2 : ℝ≥0) : ℝ≥0∞) := by
    rw [← hrange]
    calc dimH (range (F.ι ∘ fun t : ℝ => (t : Circle2Pi))) ≤ dimH (univ : Set ℝ) :=
          hcomp.dimH_range_le
      _ = 1 := Real.dimH_univ
      _ < ((2 : ℝ≥0) : ℝ≥0∞) := by
          rw [← ENNReal.coe_one]
          exact ENNReal.coe_lt_coe.2 one_lt_two
  have := hausdorffMeasure_of_dimH_lt hdim
  simpa using this

/-- The quotient map does not increase area. -/
theorem muH_quotient_le : μH[2] (univ : Set (AntipodalQuotient F)) ≤ μH[2] (univ : Set M) := by
  have h := (lipschitzWith_proj F).hausdorffMeasure_image_le (d := 2) (by norm_num) univ
  rw [image_univ, (proj_surjective F).range_eq] at h
  simpa using h

/-- The quotient map does not decrease area. -/
theorem muH_le_quotient : μH[2] (univ : Set M) ≤ μH[2] (univ : Set (AntipodalQuotient F)) := by
  have hclosed : IsClosed (range F.ι) := (isCompact_range F.isometry_ι.continuous).isClosed
  have hne : (range F.ι).Nonempty := ⟨_, mem_range_self 0⟩
  have hsplit : (univ : Set M) ⊆ (⋃ n : ℕ, awayFrom F (1 / ((n : ℝ) + 1))) ∪ range F.ι := by
    intro x _
    by_cases hx : x ∈ range F.ι
    · exact Or.inr hx
    · left
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt ((hclosed.notMem_iff_infDist_pos hne).1 hx)
      exact mem_iUnion.2 ⟨n, hn.le⟩
  have hmono : Monotone fun n : ℕ => awayFrom F (1 / ((n : ℝ) + 1)) := by
    intro m n hmn x hx
    simp only [awayFrom, mem_setOf_eq] at hx ⊢
    refine le_trans ?_ hx
    have : (m : ℝ) ≤ n := Nat.cast_le.2 hmn
    gcongr
  have hpiece : ∀ n : ℕ, μH[2] (awayFrom F (1 / ((n : ℝ) + 1))) ≤
      μH[2] (univ : Set (AntipodalQuotient F)) := by
    intro n
    have hr0 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    set r : ℝ := 1 / ((n : ℝ) + 1)
    refine (hausdorffMeasure_le_image_of_local_expand (f := proj F) (s := awayFrom F r)
      (R := 2 * r) (by positivity) ?_ (by norm_num)).trans (measure_mono (subset_univ _))
    intro x hx y hy hxy
    have hlt : antiDist F x y < 2 * r := by
      rw [edist_dist, dist_proj] at hxy
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).1 hxy
    have heq := antiDist_eq_dist_of_lt F hx hy hlt
    have : edist x y = edist (proj F x) (proj F y) := by
      rw [edist_dist, edist_dist, dist_proj, heq]
    exact this.le
  calc μH[2] (univ : Set M)
      ≤ μH[2] (⋃ n : ℕ, awayFrom F (1 / ((n : ℝ) + 1))) + μH[2] (range F.ι) :=
        (measure_mono hsplit).trans (measure_union_le _ _)
    _ = μH[2] (⋃ n : ℕ, awayFrom F (1 / ((n : ℝ) + 1))) := by rw [muH_range_ι F, add_zero]
    _ = ⨆ n : ℕ, μH[2] (awayFrom F (1 / ((n : ℝ) + 1))) := hmono.measure_iUnion
    _ ≤ μH[2] (univ : Set (AntipodalQuotient F)) := iSup_le hpiece

/-- **Gluing preserves area**: `μH[2](M / ~) = μH[2](M)`. -/
theorem hausdorffMeasure_quotient_eq :
    μH[2] (univ : Set (AntipodalQuotient F)) = μH[2] (univ : Set M) :=
  le_antisymm (muH_quotient_le F) (muH_le_quotient F)

/-! ### Systolic bounds -/

/-- A path in `M` joining antipodal boundary points has length `≥ π`. -/
theorem pi_le_eVariationOn_of_antipodal {γ : ℝ → M} {a b : ℝ} (hab : a ≤ b) {θ : Circle2Pi}
    (ha : γ a = F.ι θ) (hb : γ b = F.ι (θ + halfTurn)) :
    ENNReal.ofReal Real.pi ≤ eVariationOn γ (Icc a b) := by
  have h := eVariationOn.edist_le γ (left_mem_Icc.2 hab) (right_mem_Icc.2 hab)
  rwa [ha, hb, edist_dist, dist_ι_halfTurn] at h

/-- **Systolic bound in `M / ~`.** A continuous path in `M` joining antipodal boundary points
closes up to a loop of `M / ~` (`proj_ι_eq`), and that loop still has length `≥ π`: on a fine
partition every step is `≤ π/2`, where the gluing does not change distances. -/
theorem pi_le_eVariationOn_proj {γ : ℝ → M} {a b : ℝ} (hab : a ≤ b)
    (hγ : ContinuousOn γ (Icc a b)) {θ : Circle2Pi} (ha : γ a = F.ι θ)
    (hb : γ b = F.ι (θ + halfTurn)) :
    ENNReal.ofReal Real.pi ≤ eVariationOn (proj F ∘ γ) (Icc a b) := by
  obtain ⟨η, hη, hunif⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous hγ) (Real.pi / 2) (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_gt ((b - a) / η)
  have hN0 : (0 : ℝ) < N := lt_of_le_of_lt (div_nonneg (sub_nonneg.2 hab) hη.le) hN
  obtain ⟨h, h0, hhη, hNh⟩ : ∃ h : ℝ, 0 ≤ h ∧ h < η ∧ (N : ℝ) * h = b - a := by
    refine ⟨(b - a) / N, div_nonneg (sub_nonneg.2 hab) hN0.le, ?_, by field_simp [hN0.ne']⟩
    rw [div_lt_iff₀ hN0]
    rw [div_lt_iff₀ hη] at hN
    linarith [mul_comm η (N : ℝ)]
  obtain ⟨u, hu⟩ : ∃ u : ℕ → ℝ, ∀ i, u i = a + i * h := ⟨_, fun _ => rfl⟩
  have hmem : ∀ i ∈ Icc 0 N, u i ∈ Icc a b := by
    intro i hi
    have hi' : (i : ℝ) ≤ N := Nat.cast_le.2 hi.2
    have hih : (i : ℝ) * h ≤ N * h := mul_le_mul_of_nonneg_right hi' h0
    have hi0 : 0 ≤ (i : ℝ) * h := mul_nonneg (Nat.cast_nonneg i) h0
    rw [hu]
    exact ⟨by linarith, by linarith⟩
  have hmono : MonotoneOn u (Icc 0 N) := fun i _ j _ hij => by
    have : (i : ℝ) * h ≤ j * h := mul_le_mul_of_nonneg_right (Nat.cast_le.2 hij) h0
    rw [hu, hu]
    linarith
  have hstep : ∀ i ∈ Finset.range N, dist (γ (u i)) (γ (u (i + 1))) ≤ Real.pi / 2 := by
    intro i hi
    have hi' := Finset.mem_range.1 hi
    have hd : u i - u (i + 1) = -h := by rw [hu, hu]; push_cast; ring
    refine (hunif _ (hmem i ⟨Nat.zero_le _, hi'.le⟩) _
      (hmem (i + 1) ⟨Nat.zero_le _, Nat.succ_le_of_lt hi'⟩) ?_).le
    rw [Real.dist_eq, hd, abs_neg, abs_of_nonneg h0]
    exact hhη
  have hsum := eVariationOn.sum_le_of_monotoneOn_Icc (f := proj F ∘ γ) hmono hmem
  rw [Nat.Ico_zero_eq_range] at hsum
  have htel : edist (γ (u 0)) (γ (u N)) ≤
      ∑ i ∈ Finset.range N, edist (γ (u i)) (γ (u (i + 1))) :=
    edist_le_range_sum_edist (fun i => γ (u i)) N
  have hterm : ∀ i ∈ Finset.range N, edist (γ (u i)) (γ (u (i + 1))) =
      edist ((proj F ∘ γ) (u (i + 1))) ((proj F ∘ γ) (u i)) := by
    intro i hi
    have hle : dist (γ (u (i + 1))) (γ (u i)) ≤ Real.pi / 2 := by
      rw [dist_comm]
      exact hstep i hi
    rw [edist_comm, Function.comp_apply, Function.comp_apply, edist_dist, edist_dist,
      dist_proj, antiDist_eq_dist_of_le F hle]
  rw [Finset.sum_congr rfl hterm] at htel
  have hu0 : u 0 = a := by rw [hu]; simp
  have huN : u N = b := by rw [hu]; linarith
  calc ENNReal.ofReal Real.pi = edist (γ (u 0)) (γ (u N)) := by
        rw [hu0, huN, ha, hb, edist_dist, dist_ι_halfTurn]
    _ ≤ _ := htel
    _ ≤ _ := hsum

/-- The boundary displacement of a seam-crossing chain: if `α (j + 1) = β j + π` for `j < m` and
`α 0 = β m + π`, then `Σ_{j ≤ m} (α j - β j) = (m + 1) π`. -/
theorem sum_sub_eq_nsmul_halfTurn {m : ℕ} (α β : ℕ → Circle2Pi)
    (hstep : ∀ j, j < m → α (j + 1) = β j + halfTurn) (hclose : α 0 = β m + halfTurn) :
    ∑ j ∈ Finset.range (m + 1), (α j - β j) = (m + 1) • halfTurn := by
  have hα : ∑ j ∈ Finset.range (m + 1), α j =
      ∑ j ∈ Finset.range (m + 1), β j + (m + 1) • halfTurn := by
    rw [Finset.sum_range_succ', Finset.sum_range_succ β]
    have : ∑ j ∈ Finset.range m, α (j + 1) = ∑ j ∈ Finset.range m, (β j + halfTurn) :=
      Finset.sum_congr rfl fun j hj => hstep j (Finset.mem_range.1 hj)
    rw [this, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, hclose, succ_nsmul]
    abel
  rw [Finset.sum_sub_distrib, hα, add_sub_cancel_left]

/-- **Odd seam-crossing chains are long.** Boundary arcs `ι (α j) → ι (β j)`, `j ≤ m`, glued
cyclically (`β j ~ α (j + 1)`, `β m ~ α 0`), with an odd number `m + 1` of crossings, have
`Σ d(ι (α j), ι (β j)) ≥ π`. -/
theorem pi_le_sum_of_odd_chain {m : ℕ} (hm : Even m) (α β : ℕ → Circle2Pi)
    (hstep : ∀ j, j < m → α (j + 1) = β j + halfTurn) (hclose : α 0 = β m + halfTurn) :
    Real.pi ≤ ∑ j ∈ Finset.range (m + 1), dist (F.ι (α j)) (F.ι (β j)) := by
  have hsum := sum_sub_eq_nsmul_halfTurn α β hstep hclose
  obtain ⟨t, rfl⟩ := hm
  have hodd : (t + t + 1) • halfTurn = halfTurn := by
    rw [← two_mul]
    exact nsmul_halfTurn_odd t
  calc Real.pi = ‖halfTurn‖ := norm_halfTurn.symm
    _ = ‖∑ j ∈ Finset.range (t + t + 1), (α j - β j)‖ := by rw [hsum, hodd]
    _ ≤ ∑ j ∈ Finset.range (t + t + 1), ‖α j - β j‖ := norm_sum_le _ _
    _ = ∑ j ∈ Finset.range (t + t + 1), dist (F.ι (α j)) (F.ι (β j)) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [F.isometry_ι.dist_eq, dist_eq_norm]

/-- **Lifts of odd seam-crossing loops are long.** If paths `γ j` in `M` run from `ι (α j)` to
`ι (β j)`, glued cyclically through the seam an odd number `m + 1` of times, their total length
is `≥ π`. -/
theorem pi_le_sum_eVariationOn_of_odd_chain {m : ℕ} (hm : Even m) (α β : ℕ → Circle2Pi)
    (hstep : ∀ j, j < m → α (j + 1) = β j + halfTurn) (hclose : α 0 = β m + halfTurn)
    (γ : ℕ → ℝ → M) (a b : ℕ → ℝ) (hab : ∀ j, a j ≤ b j)
    (ha : ∀ j, γ j (a j) = F.ι (α j)) (hb : ∀ j, γ j (b j) = F.ι (β j)) :
    ENNReal.ofReal Real.pi ≤
      ∑ j ∈ Finset.range (m + 1), eVariationOn (γ j) (Icc (a j) (b j)) := by
  calc ENNReal.ofReal Real.pi
      ≤ ENNReal.ofReal (∑ j ∈ Finset.range (m + 1), dist (F.ι (α j)) (F.ι (β j))) :=
        ENNReal.ofReal_le_ofReal (pi_le_sum_of_odd_chain F hm α β hstep hclose)
    _ = ∑ j ∈ Finset.range (m + 1), edist (F.ι (α j)) (F.ι (β j)) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun j _ => dist_nonneg]
        simp only [edist_dist]
    _ ≤ ∑ j ∈ Finset.range (m + 1), eVariationOn (γ j) (Icc (a j) (b j)) := by
        refine Finset.sum_le_sum fun j _ => ?_
        have := eVariationOn.edist_le (γ j) (left_mem_Icc.2 (hab j)) (right_mem_Icc.2 (hab j))
        rwa [ha, hb] at this

/-! ### Summary -/

/-- **AntipodalQuotientRP2.** Gromov's antipodal gluing `M / ~` of an isometric filling is a
compact metric space; the quotient map is a `1`-Lipschitz topological quotient map and an
isometry on pairs at distance `≤ π/2`; gluing preserves `μH[2]`; and every path joining
antipodal boundary points closes up to a loop of `M / ~` of length `≥ π`. -/
theorem antipodalQuotientRP2 :
    LipschitzWith 1 (proj F) ∧ IsQuotientMap (proj F) ∧
      (∀ x y : M, dist x y ≤ Real.pi / 2 → dist (proj F x) (proj F y) = dist x y) ∧
      μH[2] (univ : Set (AntipodalQuotient F)) = μH[2] (univ : Set M) ∧
      ∀ (γ : ℝ → M) (a b : ℝ), a ≤ b → ContinuousOn γ (Icc a b) → ∀ θ : Circle2Pi,
        γ a = F.ι θ → γ b = F.ι (θ + halfTurn) →
          proj F (γ a) = proj F (γ b) ∧
            ENNReal.ofReal Real.pi ≤ eVariationOn (proj F ∘ γ) (Icc a b) :=
  ⟨lipschitzWith_proj F, isQuotientMap_proj F, fun _ _ h => dist_proj_eq_of_le F h,
    hausdorffMeasure_quotient_eq F, fun _ _ _ hab hγ θ ha hb =>
      ⟨by rw [ha, hb]; exact proj_ι_eq F θ, pi_le_eVariationOn_proj F hab hγ ha hb⟩⟩

end AntipodalQuotientRP2
