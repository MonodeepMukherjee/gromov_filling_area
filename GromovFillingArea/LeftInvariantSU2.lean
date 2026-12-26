/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.SphereArcLength
public import Mathlib.Analysis.Quaternion
public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Geometry.Manifold.Riemannian.Basic

/-!
# Left-invariant Riemannian metrics on `SU(2)`

`SU(2)` is the group of unit quaternions. `SU2 A` is this group with the left-invariant metric
`⟪v, w⟫_q = ⟪A (q⁻¹ v), A (q⁻¹ w)⟫`, where `A` is a linear automorphism of the Lie algebra,
written as `ℝ³` in the basis `i, j, k`. Every left-invariant metric has this form
(`exists_forall_inner_eq`). The diagonal map `A = diag (l₀, l₁, l₂)` gives the squashed metric
`l₀² ω₀² + l₁² ω₁² + l₂² ω₂²`, where `ω₀, ω₁, ω₂` are the components of `q⁻¹ dq`.

## The space

* `metric A` is an analytic Riemannian metric in Mathlib's sense on the manifold `SU2 A`, the unit
  sphere of `ℍ`, and `dist` is its Riemannian distance (`IsRiemannianManifold`).
* `edist_eq_iInf` says the same without manifolds: `edist x y` is the infimum of
  `∫₀¹ ‖A (c⁻¹ c')‖ dt` over the `C¹` curves `c` of unit quaternions from `x` to `y`.
* `equivMatrix` identifies `SU2 A` with `Matrix.specialUnitaryGroup (Fin 2) ℂ`.
* Left translations are isometries (the instance `IsIsometricSMul (SU2 A) (SU2 A)`).
* For `A = 1` the distance is the angle, so this is the round sphere (`dist_eq_angle`).

## Estimates

* `mul_angle_le_dist`: if `k ‖v‖ ≤ ‖A v‖` for all `v`, then `k * angle x y ≤ dist x y`.
* `dist_greatLine_le`: `dist x (x exp (s u)) ≤ s ‖A u‖` for a unit vector `u` and `s ≥ 0`.
* `mul_norm_le_of_mul_pi_le_dist_antipode`: the point `-x` lies on every great circle through `x`,
  at parameter `π`. So `m π ≤ dist x (-x)` forces `m ‖v‖ ≤ ‖A v‖` for all `v`.
* `norm_le_one_of_dist_greatLine_le`: if `‖v‖ ≤ ‖A v‖` for all `v`, and
  `dist x (x exp (s u)) ≤ s` for small `s > 0`, then `‖A u‖ ≤ 1`.
-/

@[expose] public section

noncomputable section

namespace LeftInvariantSU2

open Metric Module Set Manifold MeasureTheory InnerProductGeometry Topology
open scoped Quaternion ContDiff Bundle

/-! ### Quaternions and `ℝ³` -/

/-- `ℝ³`, standing for the Lie algebra of `SU(2)` in the basis `i, j, k`. -/
abbrev V3 := EuclideanSpace ℝ (Fin 3)

instance finrank_quaternion : Fact (finrank ℝ ℍ = 3 + 1) :=
  ⟨by rw [Quaternion.finrank_eq_four]⟩

/-- The imaginary part of a quaternion, as a vector. -/
def imVec : ℍ →L[ℝ] V3 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun a => !₂[a.imI, a.imJ, a.imK]
      map_add' := fun a b => by ext i; fin_cases i <;> simp
      map_smul' := fun c a => by ext i; fin_cases i <;> simp }

@[simp] theorem imVec_apply (a : ℍ) : imVec a = !₂[a.imI, a.imJ, a.imK] := rfl

/-- The purely imaginary quaternion `x₀ i + x₁ j + x₂ k`. -/
def ofVec : V3 →L[ℝ] ℍ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => ⟨0, x 0, x 1, x 2⟩
      map_add' := fun a b => by ext <;> simp
      map_smul' := fun c a => by ext <;> simp }

@[simp] theorem ofVec_re (x : V3) : (ofVec x).re = 0 := rfl
@[simp] theorem ofVec_imI (x : V3) : (ofVec x).imI = x 0 := rfl
@[simp] theorem ofVec_imJ (x : V3) : (ofVec x).imJ = x 1 := rfl
@[simp] theorem ofVec_imK (x : V3) : (ofVec x).imK = x 2 := rfl

theorem imVec_ofVec (x : V3) : imVec (ofVec x) = x := by
  ext i; fin_cases i <;> simp

/-- Conjugation of quaternions as a continuous linear map. -/
def conjL : ℍ →L[ℝ] ℍ :=
  LinearMap.toContinuousLinearMap
    { toFun := star
      map_add' := star_add
      map_smul' := fun c a => by ext <;> simp }

/-- The Euclidean inner product as a continuous bilinear map. -/
def dot : V3 →L[ℝ] V3 →L[ℝ] ℝ := innerSL ℝ

@[simp] theorem dot_apply (v w : V3) : dot v w = inner ℝ v w := rfl

theorem norm_sq_quaternion (a : ℍ) :
    ‖a‖ ^ 2 = a.re ^ 2 + a.imI ^ 2 + a.imJ ^ 2 + a.imK ^ 2 := by
  rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']

theorem norm_imVec_sq (a : ℍ) : ‖imVec a‖ ^ 2 = ‖a‖ ^ 2 - a.re ^ 2 := by
  rw [norm_sq_quaternion, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp
  ring

theorem norm_imVec_le (a : ℍ) : ‖imVec a‖ ≤ ‖a‖ :=
  le_of_sq_le_sq (by rw [norm_imVec_sq]; linarith [sq_nonneg a.re]) (norm_nonneg _)

theorem norm_imVec {a : ℍ} (ha : a.re = 0) : ‖imVec a‖ = ‖a‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by rw [norm_imVec_sq, ha]; ring)

theorem re_star_mul (a b : ℍ) : (star a * b).re = inner ℝ a b := by
  rw [Quaternion.inner_def]
  simp

/-! ### The group `SU(2)` -/

/-- `SU(2)`, as the group of unit quaternions. The linear automorphism `A` of the Lie algebra does
not change the set; it records the left-invariant metric `⟪A (q⁻¹ v), A (q⁻¹ w)⟫`. -/
def SU2 (_A : V3 ≃L[ℝ] V3) : Type := sphere (0 : ℍ) 1

namespace SU2

variable {A : V3 ≃L[ℝ] V3}

instance : TopologicalSpace (SU2 A) := inferInstanceAs (TopologicalSpace (sphere (0 : ℍ) 1))
instance : T3Space (SU2 A) := inferInstanceAs (T3Space (sphere (0 : ℍ) 1))
instance : CompactSpace (SU2 A) := inferInstanceAs (CompactSpace (sphere (0 : ℍ) 1))
instance : ChartedSpace (EuclideanSpace ℝ (Fin 3)) (SU2 A) :=
  inferInstanceAs (ChartedSpace (EuclideanSpace ℝ (Fin 3)) (sphere (0 : ℍ) 1))
instance : IsManifold (𝓡 3) ω (SU2 A) :=
  inferInstanceAs (IsManifold (𝓡 3) ω (sphere (0 : ℍ) 1))
instance : Group (SU2 A) := inferInstanceAs (Group (sphere (0 : ℍ) 1))
instance : IsTopologicalGroup (SU2 A) :=
  inferInstanceAs (IsTopologicalGroup (sphere (0 : ℍ) 1))

/-- The underlying unit quaternion. -/
@[coe] def val (q : SU2 A) : ℍ := Subtype.val q

instance : CoeOut (SU2 A) ℍ := ⟨val⟩

/-- A unit quaternion as an element of `SU(2)`. -/
def mk (a : ℍ) (ha : ‖a‖ = 1) : SU2 A := ⟨a, by simpa using ha⟩

@[simp] theorem val_mk (a : ℍ) (ha : ‖a‖ = 1) : ((mk a ha : SU2 A) : ℍ) = a := rfl
@[simp] theorem val_mul (p q : SU2 A) : ((p * q : SU2 A) : ℍ) = p * q := rfl
@[simp] theorem val_one : ((1 : SU2 A) : ℍ) = 1 := rfl

theorem val_injective : Function.Injective (val : SU2 A → ℍ) := Subtype.val_injective

theorem continuous_val : Continuous (val : SU2 A → ℍ) := continuous_subtype_val

theorem norm_val (q : SU2 A) : ‖(q : ℍ)‖ = 1 := mem_sphere_zero_iff_norm.1 q.2

theorem star_val_mul_val (q : SU2 A) : star (q : ℍ) * q = 1 := by
  rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, norm_val]
  simp

theorem val_mul_star_val (q : SU2 A) : (q : ℍ) * star (q : ℍ) = 1 := by
  rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, norm_val]
  simp

theorem contMDiff_val {n : ℕ∞ω} : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ) n (val : SU2 A → ℍ) :=
  contMDiff_coe_sphere (E := ℍ) (n := 3)

/-! ### `SU(2)` as a group of matrices -/

/-- `w + x i + y j + z k ↦ !![w + x i, y + z i; -y + z i, w - x i]`. -/
def toMat (q : ℍ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![⟨q.re, q.imI⟩, ⟨q.imJ, q.imK⟩; ⟨-q.imJ, q.imK⟩, ⟨q.re, -q.imI⟩]

theorem toMat_mul (p q : ℍ) : toMat (p * q) = toMat p * toMat q := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [toMat, Matrix.mul_apply, Fin.sum_univ_two, Complex.ext_iff] <;>
    constructor <;> ring

theorem toMat_one : toMat 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [toMat, Complex.ext_iff]

theorem toMat_star (q : ℍ) : toMat (star q) = star (toMat q) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [toMat, Complex.ext_iff, Matrix.star_apply]

theorem det_toMat (q : ℍ) : (toMat q).det = ((‖q‖ ^ 2 : ℝ) : ℂ) := by
  rw [norm_sq_quaternion, Matrix.det_fin_two]
  simp [toMat, Complex.ext_iff, sq]
  constructor <;> ring

theorem toMat_injective : Function.Injective toMat := fun p q h => by
  have h0 := congrFun (congrFun h 0) 0
  have h1 := congrFun (congrFun h 0) 1
  simp [toMat] at h0 h1
  ext <;> simp [h0, h1]

theorem continuous_toMat : Continuous toMat := by
  have h : ∀ {f g : ℍ → ℝ}, Continuous f → Continuous g →
      Continuous fun q => (⟨f q, g q⟩ : ℂ) := fun hf hg =>
    Complex.equivRealProdCLM.symm.continuous.comp (hf.prodMk hg)
  refine continuous_matrix fun i j => ?_
  fin_cases i <;> fin_cases j
  · exact h Quaternion.continuous_re Quaternion.continuous_imI
  · exact h Quaternion.continuous_imJ Quaternion.continuous_imK
  · exact h Quaternion.continuous_imJ.neg Quaternion.continuous_imK
  · exact h Quaternion.continuous_re Quaternion.continuous_imI.neg

theorem toMat_mem (q : SU2 A) : toMat q ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_specialUnitaryGroup_iff]
  refine ⟨?_, by rw [det_toMat, norm_val]; simp⟩
  rw [Matrix.mem_unitaryGroup_iff', ← toMat_star, ← toMat_mul, star_val_mul_val, toMat_one]

theorem exists_toMat_eq {U : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : U ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) : ∃ q : SU2 A, toMat q = U := by
  obtain ⟨hU1, hdet⟩ := Matrix.mem_specialUnitaryGroup_iff.1 hU
  have h1 : star U = U.adjugate := by
    have h2 : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.1 hU1
    have h3 : U * U.adjugate = 1 := by rw [Matrix.mul_adjugate, hdet, one_smul]
    calc star U = star U * (U * U.adjugate) := by rw [h3, mul_one]
      _ = U.adjugate := by rw [← mul_assoc, h2, one_mul]
  rw [Matrix.adjugate_fin_two] at h1
  have h00 : starRingEnd ℂ (U 0 0) = U 1 1 := by
    simpa [Matrix.star_apply] using congrFun (congrFun h1 0) 0
  have h10 : starRingEnd ℂ (U 0 1) = -U 1 0 := by
    simpa [Matrix.star_apply] using congrFun (congrFun h1 1) 0
  have h11 : U 1 1 = starRingEnd ℂ (U 0 0) := h00.symm
  have h12 : U 1 0 = -starRingEnd ℂ (U 0 1) := by rw [h10, neg_neg]
  have h4 : toMat ⟨(U 0 0).re, (U 0 0).im, (U 0 1).re, (U 0 1).im⟩ = U := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [toMat, Complex.ext_iff, h11, h12]
  have h5 : ‖(⟨(U 0 0).re, (U 0 0).im, (U 0 1).re, (U 0 1).im⟩ : ℍ)‖ = 1 := by
    refine (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 ?_
    have h6 := det_toMat ⟨(U 0 0).re, (U 0 0).im, (U 0 1).re, (U 0 1).im⟩
    rw [h4, hdet] at h6
    exact_mod_cast h6.symm
  exact ⟨mk _ h5, h4⟩

/-- The homomorphism from unit quaternions to matrices. -/
def toMatHom : SU2 A →* Matrix.specialUnitaryGroup (Fin 2) ℂ where
  toFun q := ⟨toMat q, toMat_mem q⟩
  map_one' := Subtype.ext toMat_one
  map_mul' p q := Subtype.ext (toMat_mul p q)

theorem toMatHom_bijective : Function.Bijective (toMatHom : SU2 A →* _) :=
  ⟨fun _ _ h => val_injective (toMat_injective (congrArg Subtype.val h)), fun U => by
    obtain ⟨q, hq⟩ := exists_toMat_eq (A := A) U.2
    exact ⟨q, Subtype.ext hq⟩⟩

/-- **`SU2 A` is the matrix group `SU(2)`**, as a topological group. -/
def equivMatrix : SU2 A ≃ₜ* Matrix.specialUnitaryGroup (Fin 2) ℂ :=
  { MulEquiv.ofBijective toMatHom toMatHom_bijective with
    continuous_toFun := (continuous_toMat.comp continuous_val).subtype_mk _
    continuous_invFun := Continuous.continuous_symm_of_equiv_compact_to_t2
      (f := (MulEquiv.ofBijective toMatHom toMatHom_bijective).toEquiv)
      ((continuous_toMat.comp continuous_val).subtype_mk _) }

theorem coe_equivMatrix (q : SU2 A) :
    (equivMatrix q : Matrix (Fin 2) (Fin 2) ℂ) = toMat q := rfl

/-! ### The Maurer-Cartan form and the metric -/

/-- Tangent vectors at `q` are orthogonal to `q`. -/
theorem inner_mvfderiv_val (q : SU2 A) (v : TangentSpace (𝓡 3) q) :
    inner ℝ (q : ℍ) (mvfderiv (𝓡 3) (val : SU2 A → ℍ) q v) = 0 := by
  have h : mvfderiv (𝓡 3) (val : SU2 A → ℍ) q v ∈ (ℝ ∙ (q : ℍ))ᗮ :=
    (range_mvfderiv_subtypeVal (E := ℍ) (n := 3) (show sphere (0 : ℍ) 1 from q)).le ⟨v, rfl⟩
  exact Submodule.mem_orthogonal_singleton_iff_inner_right.1 h

theorem mvfderiv_val_injective (q : SU2 A) :
    Function.Injective (mvfderiv (𝓡 3) (val : SU2 A → ℍ) q) :=
  injective_mvfderiv_subtypeVal_sphere (E := ℍ) (n := 3) q

/-- The Maurer-Cartan form `v ↦ q⁻¹ v`, with values in the Lie algebra `ℝ³`. Its components are
the left-invariant one-forms `ω₀, ω₁, ω₂`. -/
def mc (q : SU2 A) : TangentSpace (𝓡 3) q →L[ℝ] V3 :=
  imVec ∘L (ContinuousLinearMap.mul ℝ ℍ (star (q : ℍ))) ∘L mvfderiv (𝓡 3) (val : SU2 A → ℍ) q

theorem mc_apply (q : SU2 A) (v : TangentSpace (𝓡 3) q) :
    mc q v = imVec (star (q : ℍ) * mvfderiv (𝓡 3) (val : SU2 A → ℍ) q v) := rfl

theorem norm_mc (q : SU2 A) (v : TangentSpace (𝓡 3) q) :
    ‖mc q v‖ = ‖mvfderiv (𝓡 3) (val : SU2 A → ℍ) q v‖ := by
  rw [mc_apply, norm_imVec (by rw [re_star_mul, inner_mvfderiv_val]), norm_mul, norm_star,
    norm_val, one_mul]

theorem mc_injective (q : SU2 A) : Function.Injective (mc q) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  have h : mvfderiv (𝓡 3) (val : SU2 A → ℍ) q v = 0 := by
    rw [← norm_eq_zero, ← norm_mc, hv, norm_zero]
  exact (injective_iff_map_eq_zero _).1 (mvfderiv_val_injective q) v h

/-- The coframe `v ↦ A (q⁻¹ v)`. The metric is the pullback of the Euclidean inner product. -/
def coframe (q : SU2 A) : TangentSpace (𝓡 3) q →L[ℝ] V3 := (A : V3 →L[ℝ] V3) ∘L mc q

theorem coframe_apply (q : SU2 A) (v : TangentSpace (𝓡 3) q) : coframe q v = A (mc q v) := rfl

theorem coframe_injective (q : SU2 A) : Function.Injective (coframe q) :=
  A.injective.comp (mc_injective q)

instance (q : SU2 A) : FiniteDimensional ℝ (TangentSpace (𝓡 3) q) :=
  inferInstanceAs (FiniteDimensional ℝ V3)

theorem finrank_tangentSpace (q : SU2 A) : finrank ℝ (TangentSpace (𝓡 3) q) = finrank ℝ V3 := rfl

/-- The coframe as a linear equivalence. -/
def coframeEquiv (q : SU2 A) : TangentSpace (𝓡 3) q ≃L[ℝ] V3 :=
  (LinearMap.linearEquivOfInjective (coframe q : TangentSpace (𝓡 3) q →ₗ[ℝ] V3)
    (coframe_injective q) (finrank_tangentSpace q)).toContinuousLinearEquiv

theorem coframeEquiv_apply (q : SU2 A) (v : TangentSpace (𝓡 3) q) :
    coframeEquiv q v = coframe q v := rfl

/-- The unit ball of the metric is bounded, as Mathlib asks of a Riemannian metric. -/
theorem isVonNBounded_coframe (q : SU2 A) :
    Bornology.IsVonNBounded ℝ
      {v : TangentSpace (𝓡 3) q | inner ℝ (coframe q v) (coframe q v) < 1} := by
  have h := (NormedSpace.isVonNBounded_ball ℝ V3 1).image
    ((coframeEquiv q).symm : V3 →L[ℝ] TangentSpace (𝓡 3) q)
  refine h.subset fun v hv => ?_
  refine (Set.mem_image _ _ _).2 ⟨coframe q v, ?_, (coframeEquiv q).symm_apply_apply v⟩
  have h1 : inner ℝ (coframe q v) (coframe q v) < 1 := hv
  rw [real_inner_self_eq_norm_sq] at h1
  rw [mem_ball_zero_iff]
  nlinarith [norm_nonneg (coframe q v)]

open Bundle in
/-- The derivative of the inclusion is analytic, read in a trivialisation of the tangent bundle. -/
theorem contMDiffAt_mvfderiv_val (q₀ : SU2 A) :
    ContMDiffAt (𝓡 3) 𝓘(ℝ, V3 →L[ℝ] ℍ) ω
      (fun q : SU2 A => (mvfderiv (𝓡 3) (val : SU2 A → ℍ) q ∘L
        (trivializationAt V3 (TangentSpace (𝓡 3)) q₀).symmL ℝ q : V3 →L[ℝ] ℍ)) q₀ := by
  have h := ContMDiffAt.mfderiv_const (m := ω) (contMDiff_val (A := A) (n := ω) q₀) le_top
  refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q => ?_)
  simp only [inTangentCoordinates, ContinuousLinearMap.inCoordinates]
  erw [TangentBundle.continuousLinearMapAt_model_space]
  rfl

open Bundle in
/-- The coframe is analytic, read in a trivialisation of the tangent bundle. -/
theorem contMDiffAt_coframe (q₀ : SU2 A) :
    ContMDiffAt (𝓡 3) 𝓘(ℝ, V3 →L[ℝ] V3) ω
      (fun q : SU2 A => (coframe q ∘L
        (trivializationAt V3 (TangentSpace (𝓡 3)) q₀).symmL ℝ q : V3 →L[ℝ] V3)) q₀ := by
  have h1 : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℍ →L[ℝ] ℍ) ω
      (fun q : SU2 A => ContinuousLinearMap.mul ℝ ℍ (star (q : ℍ))) q₀ := by
    have h2 : ContDiff ℝ ω (fun a : ℍ => ContinuousLinearMap.mul ℝ ℍ (star a)) :=
      (ContinuousLinearMap.mul ℝ ℍ).contDiff.comp conjL.contDiff
    exact h2.contMDiff.contMDiffAt.comp q₀ (contMDiff_val q₀)
  exact (contMDiffAt_const (c := (A : V3 →L[ℝ] V3) ∘L imVec)).clm_comp
    (h1.clm_comp (contMDiffAt_mvfderiv_val q₀))

open Bundle in
/-- The pullback `⟪A (q⁻¹ v), A (q⁻¹ w)⟫` depends analytically on `q`. -/
theorem contMDiff_pullbackInner :
    ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, V3 →L[ℝ] V3 →L[ℝ] ℝ)) ω (fun q : SU2 A =>
      TotalSpace.mk' (V3 →L[ℝ] V3 →L[ℝ] ℝ)
        (E := fun q : SU2 A => TangentSpace (𝓡 3) q →L[ℝ] TangentSpace (𝓡 3) q →L[ℝ] ℝ) q
        ((ContinuousLinearMap.precomp ℝ (coframe q)) ∘L dot ∘L coframe q)) := by
  intro q₀
  rw [contMDiffAt_hom_bundle]
  refine ⟨contMDiffAt_id, ?_⟩
  have hB := contMDiffAt_coframe q₀
  have h := (hB.clm_precomp (F₃ := ℝ)).clm_comp
    ((contMDiffAt_const (c := dot)).clm_comp hB)
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [(trivializationAt V3 (TangentSpace (𝓡 3)) q₀).open_baseSet.mem_nhds
    (mem_baseSet_trivializationAt V3 (TangentSpace (𝓡 3)) q₀)] with q hq
  ext v w
  rw [inCoordinates_apply_eq₂ hq hq (mem_univ _)]
  simp only [Bundle.Trivial.linearMapAt_trivialization, LinearMap.id_coe, id_eq,
    Bundle.Trivial.fiberBundle_trivializationAt', ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.precomp_apply, dot_apply]
  rw [(trivializationAt V3 (TangentSpace (𝓡 3)) q₀).symmL_apply hq v,
    (trivializationAt V3 (TangentSpace (𝓡 3)) q₀).symmL_apply hq w]

/-- **The left-invariant metric** `⟪v, w⟫_q = ⟪A (q⁻¹ v), A (q⁻¹ w)⟫`, as an analytic Riemannian
metric in the sense of Mathlib. -/
def metric (A : V3 ≃L[ℝ] V3) :
    Bundle.ContMDiffRiemannianMetric (𝓡 3) ω V3 (fun q : SU2 A => TangentSpace (𝓡 3) q) where
  inner q := (ContinuousLinearMap.precomp ℝ (coframe q)) ∘L dot ∘L coframe q
  symm q v w := real_inner_comm (coframe q w) (coframe q v)
  pos q v hv := real_inner_self_pos.2 fun h => hv ((injective_iff_map_eq_zero _).1
    (coframe_injective q) v h)
  isVonNBounded q := isVonNBounded_coframe q
  contMDiff := contMDiff_pullbackInner

instance : Bundle.RiemannianBundle (fun q : SU2 A => TangentSpace (𝓡 3) q) :=
  ⟨(metric A).toRiemannianMetric⟩

theorem inner_def (q : SU2 A) (v w : TangentSpace (𝓡 3) q) :
    inner ℝ v w = inner ℝ (A (mc q v)) (A (mc q w)) := rfl

theorem norm_def (q : SU2 A) (v : TangentSpace (𝓡 3) q) : ‖v‖ = ‖A (mc q v)‖ := by
  rw [@norm_eq_sqrt_real_inner, inner_def, real_inner_self_eq_norm_sq,
    Real.sqrt_sq (norm_nonneg _)]

instance : IsContMDiffRiemannianBundle (𝓡 3) ω V3 (fun q : SU2 A => TangentSpace (𝓡 3) q) :=
  Bundle.instIsContMDiffRiemannianBundle (metric A)

instance : IsContinuousRiemannianBundle V3 (fun q : SU2 A => TangentSpace (𝓡 3) q) :=
  ⟨(metric A).inner, (metric A).contMDiff.continuous, fun _ _ _ => rfl⟩

/-! ### The length of a curve -/

/-- The velocity of a curve in the manifold is its velocity as a curve of quaternions. -/
theorem mvfderiv_val_mfderivWithin {γ : ℝ → SU2 A} {s : Set ℝ} {t : ℝ}
    (hγ : MDifferentiableWithinAt 𝓘(ℝ) (𝓡 3) γ s t) (hs : UniqueDiffWithinAt ℝ s t) :
    mvfderiv (𝓡 3) (val : SU2 A → ℍ) (γ t) (mfderivWithin 𝓘(ℝ) (𝓡 3) γ s t 1) =
      derivWithin (fun r => (γ r : ℍ)) s t := by
  have h := mvfderiv_comp_mfderivWithin (I := 𝓡 3) (g := (val : SU2 A → ℍ)) t
    ((contMDiff_val (n := 1) (γ t)).mdifferentiableAt one_ne_zero) hγ
    (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 hs)
  have h1 := congrArg (fun L => L 1) h
  simp only [mvfderivWithin_eq_fderivWithin] at h1
  rw [← fderivWithin_derivWithin]
  exact h1.symm

theorem norm_mfderivWithin {γ : ℝ → SU2 A} {s : Set ℝ} {t : ℝ}
    (hγ : MDifferentiableWithinAt 𝓘(ℝ) (𝓡 3) γ s t) (hs : UniqueDiffWithinAt ℝ s t) :
    ‖mfderivWithin 𝓘(ℝ) (𝓡 3) γ s t 1‖ =
      ‖A (imVec (star (γ t : ℍ) * derivWithin (fun r => (γ r : ℍ)) s t))‖ := by
  rw [norm_def, mc_apply, mvfderiv_val_mfderivWithin hγ hs]

/-- **The length of a `C¹` curve is `∫ ‖A (γ⁻¹ γ')‖ dt`.** -/
theorem pathELength_eq {γ : ℝ → SU2 A} {a b : ℝ} (hab : a < b)
    (hγ : ContMDiffOn 𝓘(ℝ) (𝓡 3) 1 γ (Icc a b)) :
    pathELength (𝓡 3) γ a b = ∫⁻ t in Icc a b,
      ‖A (imVec (star (γ t : ℍ) * derivWithin (fun r => (γ r : ℍ)) (Icc a b) t))‖ₑ := by
  rw [pathELength_eq_lintegral_mfderivWithin_Icc]
  refine setLIntegral_congr_fun measurableSet_Icc fun t ht => ?_
  rw [← ofReal_norm, ← ofReal_norm, norm_mfderivWithin (hγ.mdifferentiableOn one_ne_zero t ht)
    (uniqueDiffOn_Icc hab t ht)]

theorem contDiffOn_val {γ : ℝ → SU2 A} {s : Set ℝ} (hγ : ContMDiffOn 𝓘(ℝ) (𝓡 3) 1 γ s) :
    ContDiffOn ℝ 1 (fun r => (γ r : ℍ)) s :=
  contMDiffOn_iff_contDiffOn.1 (contMDiff_val.comp_contMDiffOn hγ)

theorem norm_imVec_star_mul_derivWithin {γ : ℝ → SU2 A} {s : Set ℝ} {t : ℝ}
    (hγ : MDifferentiableWithinAt 𝓘(ℝ) (𝓡 3) γ s t) (hs : UniqueDiffWithinAt ℝ s t) :
    ‖imVec (star (γ t : ℍ) * derivWithin (fun r => (γ r : ℍ)) s t)‖ =
      ‖derivWithin (fun r => (γ r : ℍ)) s t‖ := by
  rw [← mvfderiv_val_mfderivWithin hγ hs, ← mc_apply, norm_mc]

/-! ### Lower bound for the distance -/

/-- **Lower bound.** If the metric is at least `k²` times the round metric, then the distance is at
least `k` times the angle. -/
theorem ofReal_mul_angle_le_riemannianEDist {k : ℝ} (hk : 0 ≤ k) (h : ∀ v : V3, k * ‖v‖ ≤ ‖A v‖)
    (x y : SU2 A) :
    ENNReal.ofReal (k * angle (x : ℍ) (y : ℍ)) ≤ riemannianEDist (𝓡 3) x y := by
  refine le_of_forall_gt fun r hr => ?_
  obtain ⟨γ, h0, h1, hγ, hlen⟩ := exists_lt_of_riemannianEDist_lt hr
  refine lt_of_le_of_lt ?_ hlen
  rw [pathELength_eq zero_lt_one hγ]
  have hS := SphereArcLength.ofReal_angle_le_lintegral zero_le_one (contDiffOn_val hγ)
    (fun t _ => norm_val (γ t))
  rw [h0, h1] at hS
  rw [ENNReal.ofReal_mul hk]
  calc ENNReal.ofReal k * ENNReal.ofReal (angle (x : ℍ) (y : ℍ))
      ≤ ENNReal.ofReal k *
          ∫⁻ t in Icc (0 : ℝ) 1, ‖derivWithin (fun r => (γ r : ℍ)) (Icc 0 1) t‖ₑ := by gcongr
    _ = ∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal k *
          ‖derivWithin (fun r => (γ r : ℍ)) (Icc 0 1) t‖ₑ :=
        (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
    _ ≤ _ := by
        refine setLIntegral_mono' measurableSet_Icc fun t ht => ?_
        rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul hk,
          ← norm_imVec_star_mul_derivWithin (hγ.mdifferentiableOn one_ne_zero t ht)
            (uniqueDiffOn_Icc zero_lt_one t ht)]
        exact ENNReal.ofReal_le_ofReal (h _)

/-! ### One-parameter subgroups -/

theorem sum_sq_eq_one {u : V3} (hu : ‖u‖ = 1) : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 := by
  have := EuclideanSpace.norm_sq_eq u
  rw [hu, Fin.sum_univ_three] at this
  simpa using this.symm

theorem ofVec_mul_self {u : V3} (hu : ‖u‖ = 1) : ofVec u * ofVec u = -1 := by
  have h := sum_sq_eq_one hu
  ext <;> simp <;> linarith

/-- `cos t + sin t u` for a unit vector `u`: the one-parameter subgroup `exp (t u)`. -/
def expQ (u : V3) (t : ℝ) : ℍ := (Real.cos t : ℍ) + Real.sin t • ofVec u

theorem norm_expQ {u : V3} (hu : ‖u‖ = 1) (t : ℝ) : ‖expQ u t‖ = 1 := by
  refine (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 ?_
  rw [norm_sq_quaternion]
  simp [expQ]
  linear_combination Real.sin t ^ 2 * sum_sq_eq_one hu + Real.sin_sq_add_cos_sq t

theorem hasDerivAt_expQ {u : V3} (hu : ‖u‖ = 1) (t : ℝ) :
    HasDerivAt (expQ u) (expQ u t * ofVec u) t := by
  have h1 : HasDerivAt (fun t : ℝ => ((Real.cos t : ℝ) : ℍ)) ((-Real.sin t : ℝ) : ℍ) t :=
    ((Algebra.linearMap ℝ ℍ).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
      (Real.hasDerivAt_cos t))
  have h2 : HasDerivAt (expQ u) (((-Real.sin t : ℝ) : ℍ) + Real.cos t • ofVec u) t :=
    h1.add ((Real.hasDerivAt_sin t).smul_const (ofVec u))
  convert h2 using 1
  simp only [expQ]
  rw [add_mul, smul_mul_assoc, ofVec_mul_self hu, add_comm, Quaternion.coe_mul_eq_smul]
  ext <;> simp

theorem contDiff_expQ {u : V3} {n : ℕ∞ω} : ContDiff ℝ n (expQ u) := by
  have h : ContDiff ℝ n (fun t : ℝ => ((Real.cos t : ℝ) : ℍ)) :=
    (Algebra.linearMap ℝ ℍ).toContinuousLinearMap.contDiff.comp Real.contDiff_cos
  exact h.add (Real.contDiff_sin.smul contDiff_const)

/-- The great circle `t ↦ x exp (t u)`, a left translate of a one-parameter subgroup. -/
def greatLine (x : SU2 A) {u : V3} (hu : ‖u‖ = 1) (t : ℝ) : SU2 A :=
  mk (x * expQ u t) (by rw [norm_mul, norm_val, norm_expQ hu, one_mul])

@[simp] theorem val_greatLine (x : SU2 A) {u : V3} (hu : ‖u‖ = 1) (t : ℝ) :
    (greatLine x hu t : ℍ) = x * expQ u t := rfl

theorem greatLine_zero (x : SU2 A) {u : V3} (hu : ‖u‖ = 1) : greatLine x hu 0 = x :=
  val_injective (by simp [expQ])

theorem contMDiff_greatLine (x : SU2 A) {u : V3} (hu : ‖u‖ = 1) {n : ℕ∞ω} :
    ContMDiff 𝓘(ℝ) (𝓡 3) n (greatLine x hu) := by
  have h : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℍ) n (fun t => (x : ℍ) * expQ u t) :=
    (contDiff_const.mul contDiff_expQ).contMDiff
  exact h.codRestrict_sphere (n := 3) (E := ℍ) fun t => (greatLine x hu t).2

theorem hasDerivAt_val_greatLine (x : SU2 A) {u : V3} (hu : ‖u‖ = 1) (t : ℝ) :
    HasDerivAt (fun t => (greatLine x hu t : ℍ)) (greatLine x hu t * ofVec u) t := by
  have h := (hasDerivAt_expQ hu t).const_mul (x : ℍ)
  rwa [← mul_assoc] at h

/-- The curve `t ↦ x exp (t u)` has constant speed `‖A u‖`. -/
theorem pathELength_greatLine (x : SU2 A) {u : V3} (hu : ‖u‖ = 1) {s : ℝ} (hs : 0 ≤ s) :
    pathELength (𝓡 3) (greatLine x hu) 0 s = ENNReal.ofReal (s * ‖A u‖) := by
  rcases hs.eq_or_lt with rfl | hs'
  · simp
  rw [pathELength_eq hs' (contMDiff_greatLine x hu).contMDiffOn]
  have h : ∀ t ∈ Icc 0 s, ‖A (imVec (star (greatLine x hu t : ℍ) *
      derivWithin (fun r => (greatLine x hu r : ℍ)) (Icc 0 s) t))‖ₑ = ‖A u‖ₑ := fun t ht => by
    rw [(hasDerivAt_val_greatLine x hu t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hs' t ht),
      ← mul_assoc, star_val_mul_val, one_mul, imVec_ofVec]
  rw [setLIntegral_congr_fun measurableSet_Icc h, setLIntegral_const, Real.volume_Icc, sub_zero,
    ← ofReal_norm, mul_comm, ENNReal.ofReal_mul hs]

/-- **Upper bound along a great circle.** -/
theorem riemannianEDist_greatLine_le (x : SU2 A) {u : V3} (hu : ‖u‖ = 1) {s : ℝ} (hs : 0 ≤ s) :
    riemannianEDist (𝓡 3) x (greatLine x hu s) ≤ ENNReal.ofReal (s * ‖A u‖) := by
  rw [← pathELength_greatLine x hu hs]
  exact riemannianEDist_le_pathELength (contMDiff_greatLine x hu).contMDiffOn
    (greatLine_zero x hu) rfl hs

/-- Every unit quaternion is `exp (θ u)`, with `θ ∈ [0, π]` its angle to `1`. -/
theorem exists_eq_expQ {z : ℍ} (hz : ‖z‖ = 1) :
    ∃ u : V3, ‖u‖ = 1 ∧ z = expQ u (Real.arccos z.re) := by
  have h1 : z.re ^ 2 + ‖imVec z‖ ^ 2 = 1 := by rw [norm_imVec_sq, hz]; ring
  have hs : Real.sin (Real.arccos z.re) = ‖imVec z‖ := by
    rw [Real.sin_arccos, ← Real.sqrt_sq (norm_nonneg (imVec z))]
    congr 1
    linarith
  have hc : Real.cos (Real.arccos z.re) = z.re :=
    Real.cos_arccos (by nlinarith [sq_nonneg ‖imVec z‖]) (by nlinarith [sq_nonneg ‖imVec z‖])
  rcases eq_or_ne (imVec z) 0 with h0 | h0
  · refine ⟨EuclideanSpace.single 0 1, by simp, ?_⟩
    have h2 : z.imI = 0 ∧ z.imJ = 0 ∧ z.imK = 0 := by
      refine ⟨?_, ?_, ?_⟩
      · simpa using congrArg (fun v : V3 => v 0) h0
      · simpa using congrArg (fun v : V3 => v 1) h0
      · simpa using congrArg (fun v : V3 => v 2) h0
    rw [h0, norm_zero] at hs
    simp only [expQ]
    rw [hs, hc, zero_smul, add_zero]
    ext <;> simp [h2]
  · refine ⟨‖imVec z‖⁻¹ • imVec z, ?_, ?_⟩
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h0)]
    · simp only [expQ]
      rw [hs, hc, map_smul, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 h0), one_smul]
      ext <;> simp

/-- **Upper bound for all points.** Two points at angle `θ` are joined by an arc of a great circle,
so their distance is at most `θ ‖A u‖` for some unit vector `u`. -/
theorem exists_riemannianEDist_le (x y : SU2 A) :
    ∃ u : V3, ‖u‖ = 1 ∧
      riemannianEDist (𝓡 3) x y ≤ ENNReal.ofReal (angle (x : ℍ) (y : ℍ) * ‖A u‖) := by
  have hz : ‖star (x : ℍ) * y‖ = 1 := by rw [norm_mul, norm_star, norm_val, norm_val, one_mul]
  obtain ⟨u, hu, h⟩ := exists_eq_expQ hz
  refine ⟨u, hu, ?_⟩
  have hang : Real.arccos (star (x : ℍ) * y).re = angle (x : ℍ) (y : ℍ) := by
    rw [re_star_mul, angle, norm_val, norm_val]
    simp
  rw [hang] at h
  have hy : greatLine x hu (angle (x : ℍ) (y : ℍ)) = y := val_injective (by
    rw [val_greatLine, ← h, ← mul_assoc, val_mul_star_val, one_mul])
  have := riemannianEDist_greatLine_le x hu (angle_nonneg (x : ℍ) (y : ℍ))
  rwa [hy] at this

theorem riemannianEDist_ne_top (x y : SU2 A) : riemannianEDist (𝓡 3) x y ≠ ⊤ := by
  obtain ⟨u, -, h⟩ := exists_riemannianEDist_le x y
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top h

/-- **`SU(2)` with the Riemannian distance** of the left-invariant metric. The topology of this
metric space is the usual one, by `rfl`. -/
instance : MetricSpace (SU2 A) :=
  letI := EMetricSpace.ofRiemannianMetric (𝓡 3) (SU2 A)
  EMetricSpace.toMetricSpace fun x y => riemannianEDist_ne_top x y

instance : IsRiemannianManifold (𝓡 3) (SU2 A) := ⟨fun _ _ => rfl⟩

theorem edist_eq (x y : SU2 A) : edist x y = riemannianEDist (𝓡 3) x y := rfl

theorem mul_angle_le_dist {k : ℝ} (hk : 0 ≤ k) (h : ∀ v : V3, k * ‖v‖ ≤ ‖A v‖) (x y : SU2 A) :
    k * angle (x : ℍ) (y : ℍ) ≤ dist x y := by
  have h1 := ofReal_mul_angle_le_riemannianEDist hk h x y
  rw [← edist_eq, edist_dist] at h1
  exact (ENNReal.ofReal_le_ofReal_iff dist_nonneg).1 h1

theorem dist_greatLine_le (x : SU2 A) {u : V3} (hu : ‖u‖ = 1) {s : ℝ} (hs : 0 ≤ s) :
    dist x (greatLine x hu s) ≤ s * ‖A u‖ := by
  have h1 := riemannianEDist_greatLine_le x hu hs
  rw [← edist_eq, edist_dist] at h1
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h1

/-! ### Left invariance -/

theorem contMDiff_mul_left (g : SU2 A) {n : ℕ∞ω} :
    ContMDiff (𝓡 3) (𝓡 3) n (fun q : SU2 A => g * q) := by
  have h : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ) n (fun q : SU2 A => (g : ℍ) * q) :=
    (contDiff_const.mul contDiff_id).contMDiff.comp contMDiff_val
  exact h.codRestrict_sphere (n := 3) (E := ℍ) fun q => (g * q).2

/-- The Maurer-Cartan form is left-invariant. -/
theorem mc_mul_left (g q : SU2 A) (v : TangentSpace (𝓡 3) q) :
    mc (g * q) (mfderiv (𝓡 3) (𝓡 3) (fun q : SU2 A => g * q) q v) = mc q v := by
  have h1 := mvfderiv_comp_apply (I := 𝓡 3) (I' := 𝓡 3) (g := (val : SU2 A → ℍ))
    (f := fun q : SU2 A => g * q) q
    ((contMDiff_val (n := 1) (g * q)).mdifferentiableAt one_ne_zero)
    ((contMDiff_mul_left g (n := 1) q).mdifferentiableAt one_ne_zero) v
  have h2 := mvfderiv_comp_apply (I := 𝓘(ℝ, ℍ)) (I' := 𝓡 3) (g := fun a : ℍ => (g : ℍ) * a)
    (f := (val : SU2 A → ℍ)) q
    (((contDiff_const.mul contDiff_id).contMDiff (n := 1) _).mdifferentiableAt one_ne_zero)
    ((contMDiff_val (n := 1) q).mdifferentiableAt one_ne_zero) v
  have h3 : mvfderiv (𝓡 3) (val : SU2 A → ℍ) (g * q)
      (mfderiv (𝓡 3) (𝓡 3) (fun q : SU2 A => g * q) q v) =
      (g : ℍ) * mvfderiv (𝓡 3) (val : SU2 A → ℍ) q v := by
    refine h1.symm.trans (h2.trans ?_)
    have h4 : HasFDerivAt (fun a : ℍ => (g : ℍ) * a) (ContinuousLinearMap.mul ℝ ℍ (g : ℍ)) q :=
      (ContinuousLinearMap.mul ℝ ℍ (g : ℍ)).hasFDerivAt
    rw [mvfderiv_eq_fderiv, h4.fderiv]
    rfl
  rw [mc_apply, mc_apply, h3, val_mul, star_mul, mul_assoc, ← mul_assoc (star (g : ℍ)),
    star_val_mul_val, one_mul]

/-- **The metric is left-invariant.** -/
theorem inner_mfderiv_mul_left (g q : SU2 A) (v w : TangentSpace (𝓡 3) q) :
    inner ℝ (mfderiv (𝓡 3) (𝓡 3) (fun q : SU2 A => g * q) q v)
      (mfderiv (𝓡 3) (𝓡 3) (fun q : SU2 A => g * q) q w) = inner ℝ v w := by
  rw [inner_def, inner_def, mc_mul_left, mc_mul_left]

/-- An inner product on a real vector space of dimension `n` is Euclidean in suitable
coordinates. -/
theorem exists_linearEquiv_of_core {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (c : InnerProductSpace.Core ℝ V) {n : ℕ} (hn : finrank ℝ V = n) :
    ∃ e : V ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n), ∀ v w, c.inner v w = inner ℝ (e v) (e w) := by
  let _ : NormedAddCommGroup V := c.toNormedAddCommGroup
  let _ : InnerProductSpace ℝ V := InnerProductSpace.ofCore c.toCore
  exact ⟨((stdOrthonormalBasis ℝ V).reindex (finCongr hn)).repr.toLinearEquiv, fun v w =>
    (((stdOrthonormalBasis ℝ V).reindex (finCongr hn)).repr.inner_map_map v w).symm⟩

/-- **Every left-invariant Riemannian metric on `SU(2)` is one of these:** it is
`⟪B (q⁻¹ v), B (q⁻¹ w)⟫` for some linear automorphism `B` of `ℝ³`, as in `inner_def`. -/
theorem exists_forall_inner_eq
    (g : Bundle.RiemannianMetric (fun q : SU2 A => TangentSpace (𝓡 3) q))
    (hg : ∀ (h q : SU2 A) (v w : TangentSpace (𝓡 3) q),
      g.inner (h * q) (mfderiv (𝓡 3) (𝓡 3) (fun q : SU2 A => h * q) q v)
        (mfderiv (𝓡 3) (𝓡 3) (fun q : SU2 A => h * q) q w) = g.inner q v w) :
    ∃ B : V3 ≃L[ℝ] V3, ∀ (q : SU2 A) (v w : TangentSpace (𝓡 3) q),
      g.inner q v w = inner ℝ (B (mc q v)) (B (mc q w)) := by
  obtain ⟨e, he⟩ := exists_linearEquiv_of_core (n := 3) (g.toCore 1)
    ((finrank_tangentSpace (1 : SU2 A)).trans (by simp))
  let mcEquiv : TangentSpace (𝓡 3) (1 : SU2 A) ≃L[ℝ] V3 := (coframeEquiv 1).trans A.symm
  have hmc : ∀ v, mcEquiv.symm (mc 1 v) = v := fun v => by
    rw [ContinuousLinearEquiv.symm_apply_eq]
    simp [mcEquiv, coframeEquiv_apply, coframe_apply]
  refine ⟨(mcEquiv.symm.toLinearEquiv.trans e).toContinuousLinearEquiv, fun q v w => ?_⟩
  have key : ∀ (p : SU2 A) (hp : p = 1) (v w : TangentSpace (𝓡 3) p),
      g.inner p v w = inner ℝ (e (mcEquiv.symm (mc p v))) (e (mcEquiv.symm (mc p w))) := by
    rintro p rfl v w
    rw [hmc, hmc]
    exact he v w
  have h := key (q⁻¹ * q) (inv_mul_cancel q)
    (mfderiv (𝓡 3) (𝓡 3) (fun p : SU2 A => q⁻¹ * p) q v)
    (mfderiv (𝓡 3) (𝓡 3) (fun p : SU2 A => q⁻¹ * p) q w)
  rw [hg, mc_mul_left, mc_mul_left] at h
  exact h

theorem riemannianEDist_mul_left_le (g x y : SU2 A) :
    riemannianEDist (𝓡 3) (g * x) (g * y) ≤ riemannianEDist (𝓡 3) x y := by
  refine le_of_forall_gt fun r hr => ?_
  obtain ⟨γ, h0, h1, hγ, hlen⟩ := exists_lt_of_riemannianEDist_lt hr
  have hgγ : ContMDiffOn 𝓘(ℝ) (𝓡 3) 1 (fun t => g * γ t) (Icc 0 1) :=
    (contMDiff_mul_left g).comp_contMDiffOn hγ
  refine (riemannianEDist_le_pathELength hgγ (by rw [h0]) (by rw [h1]) zero_le_one).trans_lt ?_
  convert hlen using 1
  rw [pathELength_eq zero_lt_one hgγ, pathELength_eq zero_lt_one hγ]
  refine setLIntegral_congr_fun measurableSet_Icc fun t ht => ?_
  have hd : derivWithin (fun r => ((g * γ r : SU2 A) : ℍ)) (Icc 0 1) t =
      g * derivWithin (fun r => (γ r : ℍ)) (Icc 0 1) t :=
    derivWithin_const_mul (g : ℍ) ((contDiffOn_val hγ).differentiableOn one_ne_zero t ht)
  simp only [hd]
  rw [val_mul, star_mul, mul_assoc, ← mul_assoc (star (g : ℍ)), star_val_mul_val, one_mul]

/-- Left translations are isometries of `(SU(2), d)`. -/
instance : IsIsometricSMul (SU2 A) (SU2 A) where
  isometry_smul g x y := by
    refine le_antisymm (riemannianEDist_mul_left_le g x y) ?_
    have h := riemannianEDist_mul_left_le g⁻¹ (g * x) (g * y)
    rwa [inv_mul_cancel_left, inv_mul_cancel_left] at h

/-! ### Antipodes -/

theorem expQ_pi (u : V3) : expQ u Real.pi = -1 := by
  simp [expQ]

theorem periodic_expQ (u : V3) : Function.Periodic (expQ u) (2 * Real.pi) := fun t => by
  simp [expQ]

/-- **Antipodes are close.** They are joined by every one-parameter subgroup, so their distance is
at most `π ‖A u‖` for every unit vector `u`. -/
theorem dist_antipode_le {x y : SU2 A} (hxy : (y : ℍ) = -x) {u : V3} (hu : ‖u‖ = 1) :
    dist x y ≤ Real.pi * ‖A u‖ := by
  have hy : greatLine x hu Real.pi = y := val_injective (by rw [val_greatLine, expQ_pi, hxy]; simp)
  exact hy ▸ dist_greatLine_le x hu Real.pi_pos.le

/-- **Rigidity.** If one pair of antipodes is at distance at least `m π`, then the metric is at
least `m²` times the round metric, in every direction. -/
theorem mul_norm_le_of_mul_pi_le_dist_antipode {x y : SU2 A} (hxy : (y : ℍ) = -x) {m : ℝ}
    (h : m * Real.pi ≤ dist x y) (v : V3) : m * ‖v‖ ≤ ‖A v‖ := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  have hv' : 0 < ‖v‖ := norm_pos_iff.2 hv
  have hu : ‖‖v‖⁻¹ • v‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hv'.ne']
  have h1 := h.trans (dist_antipode_le hxy hu)
  have h2 : m ≤ ‖A (‖v‖⁻¹ • v)‖ := by
    rw [mul_comm m] at h1
    exact le_of_mul_le_mul_left h1 Real.pi_pos
  rwa [map_smul, norm_smul, norm_inv, norm_norm, inv_mul_eq_div, le_div_iff₀ hv'] at h2

/-! ### The round metric -/

/-- For `A = 1` the distance is the angle: this is the round unit sphere. -/
theorem dist_eq_angle (x y : SU2 (ContinuousLinearEquiv.refl ℝ V3)) :
    dist x y = angle (x : ℍ) (y : ℍ) := by
  refine le_antisymm ?_ ?_
  · obtain ⟨u, hu, h⟩ := exists_riemannianEDist_le x y
    rw [← edist_eq, edist_dist] at h
    have h1 := (ENNReal.ofReal_le_ofReal_iff (by positivity [angle_nonneg (x : ℍ) (y : ℍ)])).1 h
    simpa [hu] using h1
  · simpa using mul_angle_le_dist (A := ContinuousLinearEquiv.refl ℝ V3) zero_le_one
      (fun v => by simp) x y

/-! ### The speed of a one-parameter subgroup is seen by the distance -/

/-- If the metric is at least the round metric, then the distance is at least the chord. -/
theorem norm_val_sub_le_dist (h : ∀ v : V3, ‖v‖ ≤ ‖A v‖) (x y : SU2 A) :
    ‖(x : ℍ) - y‖ ≤ dist x y := by
  have h1 := mul_angle_le_dist zero_le_one (fun v => by rw [one_mul]; exact h v) x y
  rw [one_mul] at h1
  refine le_trans ?_ h1
  rw [SphereArcLength.norm_sub_eq_two_mul_sin (norm_val x) (norm_val y)]
  linarith [Real.sin_le (x := angle (x : ℍ) (y : ℍ) / 2)
    (by linarith [angle_nonneg (x : ℍ) (y : ℍ)])]

/-- Near `x`, a velocity `q W` read in the frame at `x` is almost `W`, which is the same velocity
read in the frame at `q`. -/
theorem norm_frame_le (h : ∀ v : V3, ‖v‖ ≤ ‖A v‖) (x q : SU2 A) {W : ℍ} (hW : W.re = 0) :
    ‖A (imVec (star (x : ℍ) * (q * W)))‖ ≤
      (1 + ‖(A : V3 →L[ℝ] V3)‖ * dist x q) * ‖A (imVec W)‖ := by
  have h1 : star (x : ℍ) * (q * W) = W + (star (x : ℍ) * (q - x)) * W := by
    rw [mul_sub, star_val_mul_val]
    noncomm_ring
  have h2 : ‖(star (x : ℍ) * (q - x)) * W‖ ≤ dist x q * ‖A (imVec W)‖ := by
    rw [norm_mul, norm_mul, norm_star, norm_val, one_mul, norm_sub_rev]
    exact mul_le_mul (norm_val_sub_le_dist h x q) ((norm_imVec hW).symm.trans_le (h _))
      (norm_nonneg _) dist_nonneg
  calc ‖A (imVec (star (x : ℍ) * (q * W)))‖
      ≤ ‖A (imVec W)‖ + ‖A (imVec ((star (x : ℍ) * (q - x)) * W))‖ := by
        rw [h1, map_add, map_add]
        exact norm_add_le _ _
    _ ≤ ‖A (imVec W)‖ + ‖(A : V3 →L[ℝ] V3)‖ * (dist x q * ‖A (imVec W)‖) := by
        gcongr
        refine ((A : V3 →L[ℝ] V3).le_opNorm _).trans ?_
        gcongr
        exact (norm_imVec_le _).trans h2
    _ = _ := by ring

theorem imVec_expQ (u : V3) (t : ℝ) : imVec (expQ u t) = Real.sin t • u := by
  have h : imVec ((Real.cos t : ℝ) : ℍ) = 0 := by
    ext i; fin_cases i <;> simp
  rw [expQ, map_add, map_smul, imVec_ofVec, h, zero_add]

theorem re_star_mul_derivWithin {γ : ℝ → SU2 A} {s : Set ℝ} {t : ℝ}
    (hγ : MDifferentiableWithinAt 𝓘(ℝ) (𝓡 3) γ s t) (hs : UniqueDiffWithinAt ℝ s t) :
    (star (γ t : ℍ) * derivWithin (fun r => (γ r : ℍ)) s t).re = 0 := by
  rw [re_star_mul, ← mvfderiv_val_mfderivWithin hγ hs, inner_mvfderiv_val]

/-- The map `q ↦ A (imVec (x⁻¹ q))` sends `x exp (s u)` to `sin s • A u`. It stretches lengths by a
factor `1 + ‖A‖ L` at most in the ball of radius `L` about `x`. This bounds `sin s ‖A u‖`. -/
theorem sin_mul_norm_le_of_dist_lt (h : ∀ v : V3, ‖v‖ ≤ ‖A v‖) (x : SU2 A) {u : V3}
    (hu : ‖u‖ = 1) (s : ℝ) {L : ℝ} (hL : dist x (greatLine x hu s) < L) :
    Real.sin s * ‖A u‖ ≤ (1 + ‖(A : V3 →L[ℝ] V3)‖ * L) * L := by
  set K := ‖(A : V3 →L[ℝ] V3)‖ with hK
  have hL0 : 0 < L := dist_nonneg.trans_lt hL
  have hK0 : 0 ≤ 1 + K * L := by positivity
  have hr : riemannianEDist (𝓡 3) x (greatLine x hu s) < ENNReal.ofReal L := by
    rw [← edist_eq, edist_dist]
    exact (ENNReal.ofReal_lt_ofReal_iff hL0).2 hL
  obtain ⟨γ, h0, h1, hγ, hlen⟩ := exists_lt_of_riemannianEDist_lt hr
  have hdist : ∀ t ∈ Icc (0 : ℝ) 1, dist x (γ t) ≤ L := by
    intro t ht
    have h2 : edist x (γ t) ≤ ENNReal.ofReal L :=
      (riemannianEDist_le_pathELength (hγ.mono (Icc_subset_Icc le_rfl ht.2)) h0 rfl ht.1).trans
        ((pathELength_mono le_rfl ht.2).trans hlen.le)
    rw [edist_dist] at h2
    exact (ENNReal.ofReal_le_ofReal_iff hL0.le).1 h2
  let Φ : ℍ →L[ℝ] V3 :=
    (A : V3 →L[ℝ] V3) ∘L imVec ∘L ContinuousLinearMap.mul ℝ ℍ (star (x : ℍ))
  have hΦ : ∀ a, Φ a = A (imVec (star (x : ℍ) * a)) := fun a => rfl
  have hc := contDiffOn_val hγ
  have hb := eNorm_sub_le_lintegral_derivWithin_Icc_of_contDiffOn_Icc
    (Φ.contDiff.comp_contDiffOn hc) zero_le_one
  have hends : ‖Φ (γ 1) - Φ (γ 0)‖ₑ = ENNReal.ofReal (|Real.sin s| * ‖A u‖) := by
    have h2 : Φ (γ 0) = 0 := by
      rw [hΦ, h0, star_val_mul_val]
      have : imVec (1 : ℍ) = 0 := by ext i; fin_cases i <;> simp
      rw [this, map_zero]
    have h3 : Φ (γ 1) = Real.sin s • A u := by
      rw [hΦ, h1, val_greatLine, ← mul_assoc, star_val_mul_val, one_mul, imVec_expQ, map_smul]
    rw [h2, h3, sub_zero, ← ofReal_norm, norm_smul, Real.norm_eq_abs]
  have hder : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖derivWithin (fun r => Φ (γ r)) (Icc 0 1) t‖ₑ ≤ ENNReal.ofReal (1 + K * L) *
        ‖A (imVec (star (γ t : ℍ) * derivWithin (fun r => (γ r : ℍ)) (Icc 0 1) t))‖ₑ := by
    intro t ht
    have hu1 := uniqueDiffOn_Icc (zero_lt_one' ℝ) t ht
    have hmd := hγ.mdifferentiableOn one_ne_zero t ht
    have h2 : derivWithin (fun r => Φ (γ r)) (Icc 0 1) t =
        Φ (derivWithin (fun r => (γ r : ℍ)) (Icc 0 1) t) :=
      (Φ.hasFDerivAt.comp_hasDerivWithinAt t
        (hc.differentiableOn one_ne_zero t ht).hasDerivWithinAt).derivWithin hu1
    have h3 := norm_frame_le h x (γ t) (re_star_mul_derivWithin hmd hu1)
    rw [← mul_assoc (γ t : ℍ), val_mul_star_val, one_mul] at h3
    rw [h2, hΦ, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul hK0]
    refine ENNReal.ofReal_le_ofReal (h3.trans ?_)
    gcongr
    exact hdist t ht
  have hfin : ENNReal.ofReal (|Real.sin s| * ‖A u‖) ≤ ENNReal.ofReal ((1 + K * L) * L) := by
    calc ENNReal.ofReal (|Real.sin s| * ‖A u‖) = ‖Φ (γ 1) - Φ (γ 0)‖ₑ := hends.symm
      _ ≤ ∫⁻ t in Icc (0 : ℝ) 1, ‖derivWithin (fun r => Φ (γ r)) (Icc 0 1) t‖ₑ := hb
      _ ≤ ∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal (1 + K * L) *
          ‖A (imVec (star (γ t : ℍ) * derivWithin (fun r => (γ r : ℍ)) (Icc 0 1) t))‖ₑ :=
        setLIntegral_mono' measurableSet_Icc hder
      _ = ENNReal.ofReal (1 + K * L) * pathELength (𝓡 3) γ 0 1 := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, pathELength_eq zero_lt_one hγ]
      _ ≤ ENNReal.ofReal (1 + K * L) * ENNReal.ofReal L := by gcongr
      _ = _ := (ENNReal.ofReal_mul hK0).symm
  refine le_trans ?_ ((ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hfin)
  gcongr
  exact le_abs_self _

/-- **The distance sees the speed.** If the metric is at least the round one and
`dist x (x exp (s u)) ≤ s` for small `s > 0`, then `‖A u‖ ≤ 1`. -/
theorem norm_le_one_of_dist_greatLine_le (h : ∀ v : V3, ‖v‖ ≤ ‖A v‖) (x : SU2 A) {u : V3}
    (hu : ‖u‖ = 1) (hs : ∀ s, 0 < s → s < 1 → dist x (greatLine x hu s) ≤ s) : ‖A u‖ ≤ 1 := by
  set K := ‖(A : V3 →L[ℝ] V3)‖ with hK
  have hf : Filter.Tendsto (fun s : ℝ => (1 - s ^ 2 / 6) * ‖A u‖) (𝓝[>] 0) (𝓝 ‖A u‖) := by
    have h1 : Continuous fun s : ℝ => (1 - s ^ 2 / 6) * ‖A u‖ := by fun_prop
    have h2 := (h1.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa using h2
  have hg : Filter.Tendsto (fun s : ℝ => (1 + K * (s * (1 + s))) * (1 + s)) (𝓝[>] 0) (𝓝 1) := by
    have h1 : Continuous fun s : ℝ => (1 + K * (s * (1 + s))) * (1 + s) := by fun_prop
    have h2 := (h1.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa using h2
  refine le_of_tendsto_of_tendsto hf hg ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with s ⟨hs0, hs1⟩
  have h1 := sin_mul_norm_le_of_dist_lt h x hu s (L := s * (1 + s))
    ((hs s hs0 hs1).trans_lt (by nlinarith))
  have h2 := Real.sin_gt_sub_cube hs0
  have h3 : s * ((1 - s ^ 2 / 6) * ‖A u‖) ≤ s * ((1 + K * (s * (1 + s))) * (1 + s)) := by
    calc s * ((1 - s ^ 2 / 6) * ‖A u‖) = (s - s ^ 3 / 6) * ‖A u‖ := by ring
      _ ≤ Real.sin s * ‖A u‖ := by gcongr
      _ ≤ _ := h1
      _ = _ := by ring
  exact le_of_mul_le_mul_left h3 hs0

/-! ### The distance in elementary terms -/

/-- A `C¹` curve of unit quaternions is a `C¹` curve in the manifold. -/
theorem exists_lift {c : ℝ → ℍ} (hc : ContDiffOn ℝ 1 c (Icc 0 1))
    (hS : ∀ t ∈ Icc (0 : ℝ) 1, ‖c t‖ = 1) :
    ∃ γ : ℝ → SU2 A, ContMDiffOn 𝓘(ℝ) (𝓡 3) 1 γ (Icc 0 1) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, (γ t : ℍ) = c t := by
  have h1 : ContMDiff (𝓡∂ 1) 𝓘(ℝ, ℍ) 1 (fun t : Icc (0 : ℝ) 1 => c t) := by
    rw [← contMDiffOn_comp_projIcc_iff]
    refine (contMDiffOn_iff_contDiffOn.2 hc).congr fun t ht => ?_
    simp only [Function.comp_apply, projIcc_of_mem _ ht]
  have hS' : ∀ t : Icc (0 : ℝ) 1, c t ∈ sphere (0 : ℍ) 1 := fun t => by simpa using hS t t.2
  have h2 := h1.codRestrict_sphere (n := 3) (E := ℍ) hS'
  rw [← contMDiffOn_comp_projIcc_iff] at h2
  refine ⟨_, h2, fun t ht => ?_⟩
  change c (projIcc 0 1 _ t) = c t
  rw [projIcc_of_mem _ ht]

/-- **The distance in elementary terms.** `edist x y` is the infimum of the lengths
`∫₀¹ ‖A (c⁻¹ c')‖ dt` over the `C¹` curves `c` of unit quaternions from `x` to `y`. -/
theorem edist_eq_iInf (x y : SU2 A) :
    edist x y = ⨅ (c : ℝ → ℍ) (_ : ContDiffOn ℝ 1 c (Icc 0 1))
      (_ : ∀ t ∈ Icc (0 : ℝ) 1, ‖c t‖ = 1) (_ : c 0 = x) (_ : c 1 = y),
      ∫⁻ t in Icc (0 : ℝ) 1, ‖A (imVec (star (c t) * derivWithin c (Icc 0 1) t))‖ₑ := by
  refine le_antisymm ?_ ?_
  · refine le_iInf fun c => le_iInf fun hc => le_iInf fun hS => le_iInf fun h0 =>
      le_iInf fun h1 => ?_
    obtain ⟨γ, hγ, hγc⟩ := exists_lift (A := A) hc hS
    have h2 : riemannianEDist (𝓡 3) x y ≤ pathELength (𝓡 3) γ 0 1 :=
      riemannianEDist_le_pathELength hγ
        (val_injective ((hγc 0 (left_mem_Icc.2 zero_le_one)).trans h0))
        (val_injective ((hγc 1 (right_mem_Icc.2 zero_le_one)).trans h1)) zero_le_one
    refine h2.trans_eq ?_
    rw [pathELength_eq zero_lt_one hγ]
    refine setLIntegral_congr_fun measurableSet_Icc fun t ht => ?_
    simp only [derivWithin_congr (fun r hr => hγc r hr) (hγc t ht), hγc t ht]
  · refine le_of_forall_gt fun r hr => ?_
    obtain ⟨γ, h0, h1, hγ, hlen⟩ := exists_lt_of_riemannianEDist_lt hr
    rw [pathELength_eq zero_lt_one hγ] at hlen
    refine lt_of_le_of_lt ?_ hlen
    exact iInf_le_of_le (fun t => (γ t : ℍ)) (iInf_le_of_le (contDiffOn_val hγ)
      (iInf_le_of_le (fun t _ => norm_val (γ t)) (iInf_le_of_le (congrArg val h0)
        (iInf_le_of_le (congrArg val h1) le_rfl))))

/-- `t ↦ exp (t u)` is a one-parameter subgroup. -/
theorem expQ_add {u : V3} (hu : ‖u‖ = 1) (s t : ℝ) : expQ u (s + t) = expQ u s * expQ u t := by
  have h := sum_sq_eq_one hu
  ext <;> simp [expQ, Real.cos_add, Real.sin_add]
  · linear_combination Real.sin s * Real.sin t * h
  · ring
  · ring
  · ring

end SU2

end LeftInvariantSU2

end

end
