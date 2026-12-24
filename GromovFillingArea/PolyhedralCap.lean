/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.BoundaryProfile
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The pyramid in `ℓ∞³` is not a counterexample

A proposed counterexample fills the square with corners `(±π/4, ±π/4, 0)` in `ℓ∞³` by the pyramid
with apex `(0, 0, π/4)`. It claims that the rim is an isometric circle of length `2π` and that the
Busemann–Hausdorff area is `π³ / 8 < 2π`. Both claims are false.

* `not_isometry_circle`: no finite-dimensional real normed space contains an isometric copy of the
  circle of length `2π`. So neither another curve nor another norm (such as `ℓp³`) repairs the
  first claim; `isEmpty_isometricFilling` is the consequence for fillings.
* `capMap_isometry`: the pyramid is isometric to a flat square in `ℓ∞²`. The square is convex, so
  its distance is already the path distance, and the same holds on the pyramid.
* `dist_le_of_mem_cap`: two points of the pyramid are at most `π / 2` apart, not `π`.
* `busemann_area_cap`: the area is `π³ / 16`, half of the claimed value.
* `eight_lt_of_no_shortcut`: a pyramid large enough to have no shortcuts has more area than the
  hemisphere.

**Not proved.** Surfaces with their own path distance, other than this pyramid, are not covered.
-/

open MeasureTheory Metric Set Filter Topology

@[expose] public section

noncomputable section

namespace PolyhedralCap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A functional of norm at most one that sees the full distance `π` between `t` and its antipode
sees every distance from `t`. -/
theorem functional_eq_dist {f : Circle2Pi → E} (hf : Isometry f) {φ : StrongDual ℝ E}
    (hφ : ‖φ‖ ≤ 1) {t : Circle2Pi}
    (ht : φ (f (t + (Real.pi : Circle2Pi)) - f t) = Real.pi) (s : Circle2Pi) :
    φ (f s - f t) = dist s t := by
  have key : ∀ a b, φ (f a - f b) ≤ dist a b := fun a b =>
    calc φ (f a - f b) ≤ ‖φ (f a - f b)‖ := le_abs_self _
      _ ≤ 1 * ‖f a - f b‖ := φ.le_of_opNorm_le hφ _
      _ = dist a b := by rw [one_mul, ← dist_eq_norm, hf.dist_eq]
  have h1 := key s t
  have h2 := key (t + (Real.pi : Circle2Pi)) s
  have h3 := circle2Pi_dist_add_antipodal s t
  have h4 : φ (f (t + (Real.pi : Circle2Pi)) - f t) =
      φ (f (t + (Real.pi : Circle2Pi)) - f s) + φ (f s - f t) := by
    rw [← map_add, sub_add_sub_cancel]
  rw [dist_comm] at h2
  linarith

/-- For representatives at most `π` apart, the circle distance is `|s - t|`. -/
theorem dist_coe {s t : ℝ} (h : |s - t| ≤ Real.pi) :
    dist (s : Circle2Pi) (t : Circle2Pi) = |s - t| := by
  rw [dist_eq_norm, ← AddCircle.coe_sub, circle2Pi_norm_coe_of_abs_le _ h]

/-- The distance to `t` has no kink at `u` if `u` is neither `t` nor its antipode. -/
theorem dist_second_difference {t u ε : ℝ} (hε : 0 ≤ ε) (h1 : ε ≤ |u - t|)
    (h2 : ε ≤ Real.pi - |u - t|) :
    dist ((u + ε : ℝ) : Circle2Pi) t + dist ((u - ε : ℝ) : Circle2Pi) t =
      2 * dist (u : Circle2Pi) t := by
  have hu : |u - t| ≤ Real.pi := by linarith
  rcases le_total 0 (u - t) with h | h
  · rw [abs_of_nonneg h] at h1 h2
    rw [dist_coe (abs_le.2 ⟨by linarith, by linarith⟩),
      dist_coe (abs_le.2 ⟨by linarith, by linarith⟩), dist_coe hu, abs_of_nonneg h,
      abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    ring
  · rw [abs_of_nonpos h] at h1 h2
    rw [dist_coe (abs_le.2 ⟨by linarith, by linarith⟩),
      dist_coe (abs_le.2 ⟨by linarith, by linarith⟩), dist_coe hu, abs_of_nonpos h,
      abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    ring

/-- **The circle does not embed in finite dimensions.** No finite-dimensional real normed space
contains an isometric copy of the circle of length `2π`. -/
theorem not_isometry_circle [FiniteDimensional ℝ E] (f : Circle2Pi → E) : ¬ Isometry f := by
  intro hf
  have hπ := Real.pi_pos
  have hex : ∀ t : Ioo 0 Real.pi, ∃ φ : StrongDual ℝ E, ‖φ‖ ≤ 1 ∧
      φ (f (((t : ℝ) : Circle2Pi) + (Real.pi : Circle2Pi)) - f ((t : ℝ) : Circle2Pi)) =
        Real.pi := by
    intro t
    obtain ⟨φ, h1, h2⟩ := exists_dual_vector'' ℝ
      (f (((t : ℝ) : Circle2Pi) + (Real.pi : Circle2Pi)) - f ((t : ℝ) : Circle2Pi))
    refine ⟨φ, h1, h2.trans ?_⟩
    have h3 := circle2Pi_dist_add_antipodal ((t : ℝ) : Circle2Pi) ((t : ℝ) : Circle2Pi)
    rw [dist_self, zero_add, dist_comm] at h3
    rw [← dist_eq_norm, hf.dist_eq, h3]
    rfl
  choose φ hφ1 hφ2 using hex
  have hφ : ∀ (t : Ioo 0 Real.pi) (s : Circle2Pi),
      φ t (f s - f ((t : ℝ) : Circle2Pi)) = dist s ((t : ℝ) : Circle2Pi) :=
    fun t => functional_eq_dist hf (hφ1 t) (hφ2 t)
  have hli : LinearIndependent ℝ φ := by
    rw [linearIndependent_iff']
    intro S g hg u hu
    have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i ∈ S, i ≠ u →
        ε ≤ |(u : ℝ) - i| ∧ ε ≤ Real.pi - |(u : ℝ) - i| := by
      refine (eventually_all_finset S).2 fun i _ => ?_
      by_cases hiu : i = u
      · exact Eventually.of_forall fun _ h => absurd hiu h
      have h1 : 0 < |(u : ℝ) - i| :=
        abs_pos.2 (sub_ne_zero.2 fun h => hiu (Subtype.ext h.symm))
      have h2 : 0 < Real.pi - |(u : ℝ) - i| := sub_pos.2
        (abs_lt.2 ⟨by linarith [u.2.1, i.2.2], by linarith [u.2.2, i.2.1]⟩)
      filter_upwards [Ioo_mem_nhdsGT (lt_min h1 h2)] with ε hε _
      exact ⟨hε.2.le.trans (min_le_left _ _), hε.2.le.trans (min_le_right _ _)⟩
    obtain ⟨ε, hε, hε0, hεπ⟩ := (hev.and (Ioo_mem_nhdsGT hπ)).exists
    have hval : ∀ i : Ioo 0 Real.pi,
        φ i ((f (((u : ℝ) + ε : ℝ) : Circle2Pi) - f ((u : ℝ) : Circle2Pi)) +
          (f (((u : ℝ) - ε : ℝ) : Circle2Pi) - f ((u : ℝ) : Circle2Pi))) =
        dist (((u : ℝ) + ε : ℝ) : Circle2Pi) ((i : ℝ) : Circle2Pi) +
          dist (((u : ℝ) - ε : ℝ) : Circle2Pi) ((i : ℝ) : Circle2Pi) -
          2 * dist ((u : ℝ) : Circle2Pi) ((i : ℝ) : Circle2Pi) := by
      intro i
      rw [← hφ i, ← hφ i, ← hφ i]
      simp only [map_add, map_sub]
      ring
    have h0 := congrArg (fun ψ : StrongDual ℝ E =>
      ψ ((f (((u : ℝ) + ε : ℝ) : Circle2Pi) - f ((u : ℝ) : Circle2Pi)) +
        (f (((u : ℝ) - ε : ℝ) : Circle2Pi) - f ((u : ℝ) : Circle2Pi)))) hg
    simp only [sum_apply, smul_apply, smul_eq_mul,
      zero_apply] at h0
    rw [Finset.sum_eq_single_of_mem u hu fun i hi hiu => by
      rw [hval, dist_second_difference hε0.le (hε i hi hiu).1 (hε i hi hiu).2, sub_self,
        mul_zero], hval, dist_self,
      dist_coe (by rw [add_sub_cancel_left, abs_of_pos hε0]; exact hεπ.le),
      dist_coe (by rw [sub_sub_cancel_left, abs_neg, abs_of_pos hε0]; exact hεπ.le),
      add_sub_cancel_left, sub_sub_cancel_left, abs_neg, abs_of_pos hε0] at h0
    have h5 : g u * (2 * ε) = 0 := by linarith
    exact (mul_eq_zero.1 h5).resolve_right (by positivity)
  have hfin : Finite (Ioo 0 Real.pi) := hli.finite_of_isNoetherian
  exact Ioo_infinite hπ (toFinite _)

/-- No compact subset of a finite-dimensional normed space, with the distance of that space, is
an isometric filling. -/
theorem isEmpty_isometricFilling [FiniteDimensional ℝ E] (K : Set E) [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] : IsEmpty (IsometricFilling K) :=
  ⟨fun F => not_isometry_circle _ (isometry_subtype_coe.comp F.isometry_ι)⟩

/-! ### The pyramid -/

/-- The pyramid with base corners `(±r, ±r, 0)` and apex `(0, 0, r)`, as a graph over the plane:
`(x, y) ↦ (x, y, r - max |x| |y|)`. The proposal takes `r = π / 4`. -/
def capMap (r : ℝ) (p : Fin 2 → ℝ) : Fin 3 → ℝ := ![p 0, p 1, r - ‖p‖]

/-- The pyramid as a subset of `ℓ∞³`. -/
def cap (r : ℝ) : Set (Fin 3 → ℝ) := capMap r '' closedBall 0 r

/-- **The pyramid is a flat square.** Dropping the height is an isometry onto a square in
`ℓ∞²`, because the sup norm is `1`-Lipschitz. -/
theorem capMap_isometry (r : ℝ) : Isometry (capMap r) := by
  refine Isometry.of_dist_eq fun p q => le_antisymm ?_ ?_
  · refine (dist_pi_le_iff dist_nonneg).2 fun i => ?_
    fin_cases i
    · exact dist_le_pi_dist p q 0
    · exact dist_le_pi_dist p q 1
    · change dist (r - ‖p‖) (r - ‖q‖) ≤ dist p q
      rw [dist_sub_left, Real.dist_eq, dist_eq_norm]
      exact abs_norm_sub_norm_le p q
  · refine (dist_pi_le_iff dist_nonneg).2 fun i => ?_
    fin_cases i
    · exact dist_le_pi_dist (capMap r p) (capMap r q) 0
    · exact dist_le_pi_dist (capMap r p) (capMap r q) 1

/-- The face of the proposal with corners `(r, r, 0)`, `(-r, r, 0)` and apex `(0, 0, r)`, in
barycentric coordinates, lies in `cap r`. The other faces are its images under the symmetries. -/
theorem face_mem_cap {r a b c : ℝ} (hr : 0 ≤ r) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : a + b + c = 1) :
    a • ![r, r, 0] + b • ![-r, r, 0] + c • ![0, 0, r] ∈ cap r := by
  have h0 : 0 ≤ (a + b) * r := mul_nonneg (add_nonneg ha hb) hr
  have hn : ‖(![(a - b) * r, (a + b) * r] : Fin 2 → ℝ)‖ = (a + b) * r := by
    apply le_antisymm
    · refine (pi_norm_le_iff_of_nonneg h0).2 fun i => ?_
      fin_cases i
      · change |(a - b) * r| ≤ _
        rw [abs_le]
        constructor <;> nlinarith [mul_nonneg ha hr, mul_nonneg hb hr]
      · exact (abs_of_nonneg h0).le
    · exact (le_abs_self _).trans (norm_le_pi_norm (![(a - b) * r, (a + b) * r] : Fin 2 → ℝ) 1)
  refine ⟨![(a - b) * r, (a + b) * r], ?_, ?_⟩
  · rw [mem_closedBall_zero_iff, hn]
    nlinarith [mul_nonneg hc hr]
  · obtain rfl : c = 1 - a - b := by linarith
    rw [capMap, hn]
    funext i
    fin_cases i <;> simp <;> ring

instance compactSpace_cap (r : ℝ) : CompactSpace (cap r) :=
  isCompact_iff_compactSpace.1
    ((isCompact_closedBall 0 r).image (capMap_isometry r).continuous)

/-- **The proposal is not a filling**, at any size `r`. -/
theorem isEmpty_isometricFilling_cap (r : ℝ) : IsEmpty (IsometricFilling (cap r)) :=
  isEmpty_isometricFilling (cap r)

/-- Two points of the pyramid are at most `2r` apart. For `r = π / 4` this is `π / 2`, but
opposite points of the circle are `π` apart. -/
theorem dist_le_of_mem_cap {r : ℝ} {x y : Fin 3 → ℝ} (hx : x ∈ cap r) (hy : y ∈ cap r) :
    dist x y ≤ 2 * r := by
  obtain ⟨p, hp, rfl⟩ := hx
  obtain ⟨q, hq, rfl⟩ := hy
  rw [(capMap_isometry r).dist_eq]
  linarith [dist_triangle_right p q 0, mem_closedBall.1 hp, mem_closedBall.1 hq]

/-- The area of the pyramid is that of the flat square. -/
theorem hausdorffMeasure_cap {r : ℝ} (hr : 0 ≤ r) :
    Measure.hausdorffMeasure 2 (cap r) = ENNReal.ofReal ((2 * r) ^ 2) := by
  have h : (Measure.hausdorffMeasure 2 : Measure (Fin 2 → ℝ)) = volume := by
    simpa using hausdorffMeasure_pi_real (ι := Fin 2)
  rw [cap, (capMap_isometry r).hausdorffMeasure_image (Or.inl zero_le_two), h,
    Real.volume_pi_closedBall _ hr, Fintype.card_fin]

/-- **Corrected area.** The Busemann–Hausdorff area `(π / 4) μH[2]` of the proposed pyramid is
`π³ / 16`, half of the claimed `π³ / 8`. -/
theorem busemann_area_cap :
    Real.pi / 4 * (Measure.hausdorffMeasure 2 (cap (Real.pi / 4))).toReal =
      Real.pi ^ 3 / 16 := by
  rw [hausdorffMeasure_cap (by positivity), ENNReal.toReal_ofReal (by positivity)]
  ring

/-- **No rescaling helps.** If the pyramid of some size `r` carries a circle of length `2π`
without shortcuts, then `μH[2]` exceeds `8`, the value of the hemisphere. -/
theorem eight_lt_of_no_shortcut {r : ℝ} (γ : Circle2Pi → Fin 3 → ℝ) (hγ : ∀ t, γ t ∈ cap r)
    (h : ∀ s t, dist s t ≤ dist (γ s) (γ t)) :
    8 < Measure.hausdorffMeasure 2 (cap r) := by
  have h1 : Real.pi ≤ 2 * r := by
    have h2 := circle2Pi_dist_add_antipodal 0 0
    rw [dist_self, zero_add] at h2
    exact h2.symm.le.trans ((h _ _).trans (dist_le_of_mem_cap (hγ _) (hγ _)))
  have h3 := Real.pi_gt_three
  rw [hausdorffMeasure_cap (by linarith), show (8 : ENNReal) = ENNReal.ofReal 8 by norm_num]
  exact (ENNReal.ofReal_lt_ofReal_iff (pow_pos (by linarith) 2)).2 (by nlinarith)

end PolyhedralCap

end

end
