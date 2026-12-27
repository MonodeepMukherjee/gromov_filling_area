/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.CategoricalFilling
public import GromovFillingArea.RiemannianArea

/-!
# `δ`-Lipschitz fillings: the constant scales exactly like `δ²`

A `δ`-Lipschitz filling of the circle of length `2π` is a compact space `M` with a rim
`ι : Circle2Pi → M` that is allowed shortcuts, but only by a factor `δ`:
`δ d(a, b) ≤ d(ι a, ι b) ≤ d(a, b)`. For `δ = 1` it is an isometric filling.

* `profile`: the McShane extension `x ↦ (a ↦ inf_b (d(a, b) + δ⁻¹ d(x, ι b)))` to `C(S¹)`. It is
  `δ⁻¹`-Lipschitz, and on the rim it is the Kuratowski embedding: it repairs all shortcuts.
* `exists_isometricFilling`: hence every `δ`-filling `M` has an isometric filling `N` with
  `δ² μH²(N) ≤ μH²(M)`.
* `conjecture_iff`: for **each** `δ ∈ (0, 1]`, Gromov's conjecture is equivalent to
  `8 δ² ≤ μH²(M)` for all `δ`-fillings. So relaxing the rim neither helps nor hurts.
* `pi_sq_div_two_le`: `δ² π² / 2 ≤ μH²(M)` for every `δ`-filling, no other hypothesis.
* `pi_cube_div_six_le`: Riemannian area at least `δ² π³ / 6` for `C¹` Riemannian surfaces.

None of this proves the conjecture: `conjecture_iff` says that the `δ` problem is as hard.
-/

open MeasureTheory Metric Set
open scoped ENNReal NNReal BoundedContinuousFunction

@[expose] public section

noncomputable section

namespace DeltaLipschitzFilling

/-- The rim `ι` is a `δ`-Lipschitz filling of the circle of length `2π` by `M`. -/
structure IsDeltaFilling {M : Type*} [MetricSpace M] (δ : ℝ) (ι : Circle2Pi → M) : Prop where
  /-- The rim is not longer than the circle. -/
  le_dist : ∀ a b, dist (ι a) (ι b) ≤ dist a b
  /-- Shortcuts save at most the factor `δ`. -/
  dist_le : ∀ a b, δ * dist a b ≤ dist (ι a) (ι b)
  /-- The rim is not a retract of `M`. -/
  no_retraction : ¬ ∃ r : M → Circle2Pi, Continuous r ∧ ∀ θ, r (ι θ) = θ

section Profile

variable {M : Type*} [MetricSpace M] {δ : ℝ} {ι : Circle2Pi → M}

theorem bddBelow_profile (hδ : 0 < δ) (ι : Circle2Pi → M) (x : M) (a : Circle2Pi) :
    BddBelow (range fun b => dist a b + δ⁻¹ * dist x (ι b)) :=
  ⟨0, by rintro _ ⟨b, rfl⟩; positivity⟩

/-- The repaired distance from `x` to the rim point `a`. -/
def profileFun (δ : ℝ) (ι : Circle2Pi → M) (x : M) (a : Circle2Pi) : ℝ :=
  ⨅ b, (dist a b + δ⁻¹ * dist x (ι b))

theorem profileFun_le_add_left (hδ : 0 < δ) (x : M) (a a' : Circle2Pi) :
    profileFun δ ι x a ≤ profileFun δ ι x a' + dist a a' := by
  rw [← sub_le_iff_le_add]
  refine le_ciInf fun b => ?_
  have h := ciInf_le (bddBelow_profile hδ ι x a) b
  have h' := dist_triangle a a' b
  unfold profileFun
  linarith

theorem profileFun_le_add_right (hδ : 0 < δ) (x y : M) (a : Circle2Pi) :
    profileFun δ ι x a ≤ profileFun δ ι y a + δ⁻¹ * dist x y := by
  rw [← sub_le_iff_le_add]
  refine le_ciInf fun b => ?_
  have h := ciInf_le (bddBelow_profile hδ ι x a) b
  have h' := mul_le_mul_of_nonneg_left (dist_triangle x y (ι b)) (inv_pos.2 hδ).le
  unfold profileFun
  linarith

/-- **On the rim the shortcuts are repaired:** the profile of `ι c` is the distance to `c`. -/
theorem profileFun_rim (hδ : 0 < δ) (h : ∀ a b, δ * dist a b ≤ dist (ι a) (ι b))
    (a c : Circle2Pi) : profileFun δ ι (ι c) a = dist a c := by
  refine le_antisymm ?_ (le_ciInf fun b => ?_)
  · have h1 := ciInf_le (bddBelow_profile hδ ι (ι c) a) c
    rwa [dist_self, mul_zero, add_zero] at h1
  · have h1 : dist c b ≤ δ⁻¹ * dist (ι c) (ι b) := by
      rw [le_inv_mul_iff₀ hδ]
      exact h c b
    have h2 := dist_triangle a b c
    rw [dist_comm b c] at h2
    linarith

theorem continuous_profileFun (hδ : 0 < δ) (x : M) : Continuous (profileFun δ ι x) := by
  refine (LipschitzWith.of_dist_le_mul (K := 1) fun a a' => ?_).continuous
  rw [NNReal.coe_one, one_mul, Real.dist_eq, abs_sub_le_iff]
  have h1 := profileFun_le_add_left (ι := ι) hδ x a a'
  have h2 := profileFun_le_add_left (ι := ι) hδ x a' a
  rw [dist_comm a' a] at h2
  constructor <;> linarith

/-- The profile of a point, as a function on the circle. -/
def profile (hδ : 0 < δ) (ι : Circle2Pi → M) (x : M) : Circle2Pi →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfCompact ⟨profileFun δ ι x, continuous_profileFun hδ x⟩

theorem profile_apply (hδ : 0 < δ) (x : M) (a : Circle2Pi) :
    profile hδ ι x a = profileFun δ ι x a := rfl

theorem lipschitzWith_profile (hδ : 0 < δ) :
    LipschitzWith (Real.toNNReal δ⁻¹) (profile hδ ι) := by
  have h0 : 0 ≤ δ⁻¹ := (inv_pos.2 hδ).le
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [Real.coe_toNNReal _ h0]
  refine (BoundedContinuousFunction.dist_le (by positivity)).2 fun a => ?_
  rw [profile_apply, profile_apply, Real.dist_eq, abs_sub_le_iff]
  have h1 := profileFun_le_add_right (ι := ι) hδ x y a
  have h2 := profileFun_le_add_right (ι := ι) hδ y x a
  rw [dist_comm y x] at h2
  constructor <;> linarith

/-- The profile map is isometric on the rim. -/
theorem dist_profile_rim (hδ : 0 < δ) (h : ∀ a b, δ * dist a b ≤ dist (ι a) (ι b))
    (b c : Circle2Pi) : dist (profile hδ ι (ι b)) (profile hδ ι (ι c)) = dist b c := by
  refine le_antisymm ((BoundedContinuousFunction.dist_le dist_nonneg).2 fun a => ?_) ?_
  · rw [profile_apply, profile_apply, profileFun_rim hδ h, profileFun_rim hδ h, dist_comm a b,
      dist_comm a c]
    exact dist_dist_dist_le_left b c a
  · have h1 := BoundedContinuousFunction.dist_coe_le_dist
      (f := profile hδ ι (ι b)) (g := profile hδ ι (ι c)) c
    rw [profile_apply, profile_apply, profileFun_rim hδ h, profileFun_rim hδ h, dist_self,
      Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg, dist_comm] at h1
    exact h1

end Profile

/-! ### The repaired filling -/

section Repair

variable {M : Type*} [MetricSpace M] [CompactSpace M] {δ : ℝ} {ι : Circle2Pi → M}

/-- The repaired space: all profiles of points of `M`. -/
abbrev Repaired (hδ : 0 < δ) (ι : Circle2Pi → M) : Type := range (profile hδ ι)

instance (hδ : 0 < δ) : CompactSpace (Repaired hδ ι) :=
  isCompact_iff_compactSpace.1 (isCompact_range (lipschitzWith_profile hδ).continuous)

/-- The projection of `M` to the repaired space. -/
def toRepaired (hδ : 0 < δ) (ι : Circle2Pi → M) (x : M) : Repaired hδ ι :=
  ⟨profile hδ ι x, mem_range_self x⟩

omit [CompactSpace M] in
theorem lipschitzWith_toRepaired (hδ : 0 < δ) :
    LipschitzWith (Real.toNNReal δ⁻¹) (toRepaired hδ ι) :=
  LipschitzWith.of_dist_le_mul fun x y => (lipschitzWith_profile hδ).dist_le_mul x y

omit [CompactSpace M] in
theorem range_toRepaired (hδ : 0 < δ) : range (toRepaired hδ ι) = univ := by
  refine range_eq_univ.2 ?_
  rintro ⟨_, x, rfl⟩
  exact ⟨x, rfl⟩

/-- **The repaired space is an isometric filling.** -/
def repairedFilling (hδ : 0 < δ) (h : ∀ a b, δ * dist a b ≤ dist (ι a) (ι b))
    (hr : ¬ ∃ r : M → Circle2Pi, Continuous r ∧ ∀ θ, r (ι θ) = θ) :
    IsometricFilling (Repaired hδ ι) where
  ι θ := toRepaired hδ ι (ι θ)
  isometry_ι := Isometry.of_dist_eq fun b c => dist_profile_rim hδ h b c
  is_orientable_surface := True
  valid_topology := trivial
  no_boundary_retraction := by
    rintro ⟨r, hrc, hb⟩
    exact hr ⟨r ∘ toRepaired hδ ι, hrc.comp (lipschitzWith_toRepaired hδ).continuous, hb⟩

variable [MeasurableSpace M] [BorelSpace M]

omit [CompactSpace M] in
/-- **Repairing the rim costs at most the factor `δ⁻²` in area.** -/
theorem sq_mul_muH_repaired_le (hδ : 0 < δ) :
    ENNReal.ofReal (δ ^ 2) * μH[2] (univ : Set (Repaired hδ ι)) ≤ μH[2] (univ : Set M) := by
  have h := (lipschitzWith_toRepaired (ι := ι) hδ).hausdorffMeasure_image_le
    (d := 2) (by norm_num) univ
  rw [image_univ, range_toRepaired] at h
  have h1 : ENNReal.ofReal (δ ^ 2) * ((Real.toNNReal δ⁻¹ : ℝ≥0) : ℝ≥0∞) ^ (2 : ℝ) = 1 := by
    rw [ENNReal.rpow_two, ← ENNReal.ofReal, ← ENNReal.ofReal_pow (inv_pos.2 hδ).le,
      ← ENNReal.ofReal_mul (by positivity), ← mul_pow, mul_inv_cancel₀ hδ.ne', one_pow,
      ENNReal.ofReal_one]
  calc _ ≤ ENNReal.ofReal (δ ^ 2) * (((Real.toNNReal δ⁻¹ : ℝ≥0) : ℝ≥0∞) ^ (2 : ℝ) *
        μH[2] (univ : Set M)) := by gcongr
    _ = _ := by rw [← mul_assoc, h1, one_mul]

/-- **Reduction.** Every `δ`-Lipschitz filling `M` gives an isometric filling `N` with
`δ² μH²(N) ≤ μH²(M)`. -/
theorem exists_isometricFilling (hδ : 0 < δ) (h : IsDeltaFilling δ ι) :
    ∃ (N : Type) (_ : MetricSpace N) (_ : CompactSpace N) (_ : MeasurableSpace N)
      (_ : BorelSpace N), Nonempty (IsometricFilling N) ∧
      ENNReal.ofReal (δ ^ 2) * μH[2] (univ : Set N) ≤ μH[2] (univ : Set M) :=
  ⟨Repaired hδ ι, inferInstance, inferInstance, inferInstance, inferInstance,
    ⟨repairedFilling hδ h.dist_le h.no_retraction⟩, sq_mul_muH_repaired_le hδ⟩

/-- **Every `δ`-Lipschitz filling, any metric:** `δ² π² / 2 ≤ μH²(M)`. -/
theorem pi_sq_div_two_le (hδ : 0 < δ) (h : IsDeltaFilling δ ι) :
    ENNReal.ofReal (δ ^ 2 * (Real.pi ^ 2 / 2)) ≤ μH[2] (univ : Set M) := by
  rw [ENNReal.ofReal_mul (by positivity)]
  refine le_trans ?_ (sq_mul_muH_repaired_le (ι := ι) hδ)
  gcongr
  exact gromov_universal_pi_sq_div_two_bound (repairedFilling hδ h.dist_le h.no_retraction)

end Repair

/-! ### The scaled model: an isometric filling shrunk by `δ` -/

section Shrink

variable {M : Type*} [MetricSpace M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] {δ : ℝ}

/-- The rim profiles of an isometric filling, multiplied by `δ`. -/
abbrev Shrunk (δ : ℝ) (F : IsometricFilling M) : Type := range fun x => δ • kuratowskiBanach F x

/-- The projection of `M` to its shrunk copy. -/
def toShrunk (δ : ℝ) (F : IsometricFilling M) (x : M) : Shrunk δ F :=
  ⟨δ • kuratowskiBanach F x, mem_range_self x⟩

theorem dist_toShrunk (hδ : 0 < δ) (F : IsometricFilling M) (x y : M) :
    dist (toShrunk δ F x) (toShrunk δ F y) =
      δ * dist (kuratowskiBanach F x) (kuratowskiBanach F y) := by
  rw [Subtype.dist_eq, toShrunk, toShrunk, dist_smul₀, Real.norm_of_nonneg hδ.le]

theorem lipschitzWith_toShrunk (hδ : 0 < δ) (F : IsometricFilling M) :
    LipschitzWith (Real.toNNReal δ) (toShrunk δ F) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [dist_toShrunk hδ, Real.coe_toNNReal _ hδ.le]
  have h := (kuratowskiBanach_lipschitzWith F).dist_le_mul x y
  rw [NNReal.coe_one, one_mul] at h
  gcongr

theorem range_toShrunk (F : IsometricFilling M) : range (toShrunk δ F) = univ := by
  refine range_eq_univ.2 ?_
  rintro ⟨_, x, rfl⟩
  exact ⟨x, rfl⟩

theorem isDeltaFilling_toShrunk (hδ : 0 < δ) (hδ1 : δ ≤ 1) (F : IsometricFilling M) :
    IsDeltaFilling δ fun θ => toShrunk δ F (F.ι θ) where
  le_dist a b := by
    rw [dist_toShrunk hδ, kuratowskiBanach_boundary_isometry]
    exact mul_le_of_le_one_left dist_nonneg hδ1
  dist_le a b := by rw [dist_toShrunk hδ, kuratowskiBanach_boundary_isometry]
  no_retraction := by
    rintro ⟨r, hrc, hb⟩
    exact F.no_boundary_retraction
      ⟨r ∘ toShrunk δ F, hrc.comp (lipschitzWith_toShrunk hδ F).continuous, hb⟩

theorem isCompact_shrunk (hδ : 0 < δ) (F : IsometricFilling M) :
    CompactSpace (Shrunk δ F) :=
  ⟨by
    rw [← range_toShrunk F]
    exact isCompact_range (lipschitzWith_toShrunk hδ F).continuous⟩

/-- **Converse.** Every isometric filling `M` gives a `δ`-Lipschitz filling `N` with
`μH²(N) ≤ δ² μH²(M)`. -/
theorem exists_isDeltaFilling (hδ : 0 < δ) (hδ1 : δ ≤ 1) (F : IsometricFilling M) :
    ∃ (N : Type) (_ : MetricSpace N) (_ : CompactSpace N) (_ : MeasurableSpace N)
      (_ : BorelSpace N) (ι : Circle2Pi → N), IsDeltaFilling δ ι ∧
      μH[2] (univ : Set N) ≤ ENNReal.ofReal (δ ^ 2) * μH[2] (univ : Set M) := by
  refine ⟨Shrunk δ F, inferInstance, isCompact_shrunk hδ F, inferInstance, inferInstance, _,
    isDeltaFilling_toShrunk hδ hδ1 F, ?_⟩
  have h := (lipschitzWith_toShrunk hδ F).hausdorffMeasure_image_le (d := 2) (by norm_num) univ
  rw [image_univ, range_toShrunk] at h
  rwa [ENNReal.rpow_two, ← ENNReal.ofReal, ← ENNReal.ofReal_pow hδ.le] at h

end Shrink

/-! ### The conjecture at every `δ` -/

/-- Gromov's conjecture for rims with shortcuts of factor `δ`. -/
def DeltaConjecture (δ : ℝ) : Prop :=
  ∀ (M : Type) [MetricSpace M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    (ι : Circle2Pi → M), IsDeltaFilling δ ι →
    ENNReal.ofReal (δ ^ 2) * 8 ≤ μH[2] (univ : Set M)

/-- **The `δ`-problem is exactly as hard as Gromov's**, for each single `δ ∈ (0, 1]`. -/
theorem conjecture_iff {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    GromovFillingAreaConjecture ↔ DeltaConjecture δ := by
  constructor
  · intro H M _ _ _ _ ι h
    obtain ⟨N, _, _, _, _, hN, hle⟩ := exists_isometricFilling hδ h
    exact (by gcongr; exact H N hN : _ ≤ _).trans hle
  · rintro H M _ _ _ _ ⟨F⟩
    obtain ⟨N, _, _, _, _, ι, hι, hle⟩ := exists_isDeltaFilling hδ hδ1 F
    have h0 : ENNReal.ofReal (δ ^ 2) ≠ 0 := by
      rw [Ne, ENNReal.ofReal_eq_zero, not_le]
      positivity
    exact (ENNReal.mul_le_mul_iff_right h0 ENNReal.ofReal_ne_top).1 ((H N ι hι).trans hle)

/-- **A cheap `δ`-filling is a counterexample.** One `δ`-filling with `μH² < 8 δ²`, for one `δ`,
refutes the conjecture. -/
theorem not_conjecture_of_lt {δ : ℝ} (hδ : 0 < δ) {M : Type} [MetricSpace M] [CompactSpace M]
    [MeasurableSpace M] [BorelSpace M] {ι : Circle2Pi → M} (h : IsDeltaFilling δ ι)
    (hlt : μH[2] (univ : Set M) < ENNReal.ofReal (δ ^ 2) * 8) :
    ¬ GromovFillingAreaConjecture := by
  intro H
  obtain ⟨N, _, _, _, _, hN, hle⟩ := exists_isometricFilling hδ h
  exact absurd ((by gcongr; exact H N hN : _ ≤ _).trans hle) (not_le.2 hlt)

/-! ### Riemannian surfaces -/

section Riemannian

open Bundle Manifold RiemannianArea

variable {M : Type*} [MetricSpace M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ 2) x)]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2))
    (fun x : M ↦ TangentSpace (𝓡∂ 2) x)]
  [IsRiemannianManifold (𝓡∂ 2) M] {δ : ℝ} {ι : Circle2Pi → M}

omit [MeasurableSpace M] [BorelSpace M] in
/-- The repaired space of a Riemannian surface is a Lipschitz image of a compact planar set. -/
theorem nonempty_lipschitzParamFilling (hδ : 0 < δ) (h : IsDeltaFilling δ ι) :
    Nonempty (LipschitzParamFilling (Repaired hδ ι)) := by
  have : Nonempty M := ⟨ι 0⟩
  obtain ⟨D, p, K, hD, hp, hs⟩ := RiemannianSurfaceFilling.lipParam_univ (M := M)
  exact ⟨{ repairedFilling hδ h.dist_le h.no_retraction with
    param_dom := D
    isCompact_param_dom := hD
    param := toRepaired hδ ι ∘ p
    lipschitz_param := ⟨_, (lipschitzWith_toRepaired hδ).comp_lipschitzOnWith hp⟩
    param_surj := by rw [image_comp, hs, image_univ, range_toRepaired] }⟩

/-- `δ² · 2π² / 3 ≤ μH²(M)` for `δ`-Lipschitz fillings by compact `C¹` Riemannian surfaces. -/
theorem two_pi_sq_div_three_le (hδ : 0 < δ) (h : IsDeltaFilling δ ι) :
    ENNReal.ofReal (δ ^ 2 * (2 * Real.pi ^ 2 / 3)) ≤ μH[2] (univ : Set M) := by
  obtain ⟨F⟩ := nonempty_lipschitzParamFilling hδ h
  rw [ENNReal.ofReal_mul (by positivity)]
  refine le_trans ?_ (sq_mul_muH_repaired_le (ι := ι) hδ)
  gcongr
  exact NAnchor.gromov_lipschitz_two_pi_sq_div_three F

/-- **Riemannian area at least `δ² π³ / 6`** for every `δ`-Lipschitz filling by a compact `C¹`
Riemannian surface, of any genus, orientable or not. -/
theorem pi_cube_div_six_le (hδ : 0 < δ) (h : IsDeltaFilling δ ι) :
    ENNReal.ofReal (δ ^ 2 * (Real.pi ^ 3 / 6)) ≤ riemannianArea M := by
  rw [riemannianArea_eq, ← le_muH_iff, show 4 / Real.pi * (δ ^ 2 * (Real.pi ^ 3 / 6)) =
    δ ^ 2 * (2 * Real.pi ^ 2 / 3) by field_simp; norm_num]
  exact two_pi_sq_div_three_le hδ h

end Riemannian

end DeltaLipschitzFilling

end
