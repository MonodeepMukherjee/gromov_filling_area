/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.AreaContraction
public import Mathlib.Analysis.Normed.Lp.lpSpace

/-!
# McShane–Whitney extension into `ℓ^∞` and Gromov's Banach-space filling formulation

Gromov (1983) defines the filling area of the circle inside the Banach space `L^∞(S¹)`. What
makes `L^∞` the right ambient space is its **injectivity**: every `1`-Lipschitz map from a
subset of a metric space into it extends to a `1`-Lipschitz map on the whole space.

## The ambient space

`Linf ι = lp (fun _ : ι => ℝ) ∞` is the space of *all* bounded functions `ι → ℝ` with the sup
norm. The space `Circle2Pi →ᵇ ℝ` of `KuratowskiEmbedding` is `C(S¹)`, and it is **not**
injective. A space `C(K)` is `1`-injective only when `K` is extremally disconnected
(Nachbin–Goodner–Kelley–Hasumi), and the circle is not. The McShane formula below gives
bounded but in general *discontinuous* functions of `θ`. So the extension theorem is stated
for `ℓ^∞`, and `C(S¹)` sits inside it isometrically (`bcfToLinf`).

## Main results

* `mcShane f x θ = ⨆ a, (f a θ - dist x a)`, with `mcShane_self` (it extends `f`),
  `abs_mcShane_sub_le` (it is `1`-Lipschitz coordinatewise) and `abs_mcShane_le` (it is
  bounded).
* `exists_lipschitz_extension`: **McShane–Whitney in `ℓ^∞(ι)`.** Every `1`-Lipschitz
  `f : A → Linf ι`, for any `A : Set X`, has a `1`-Lipschitz extension `F : X → Linf ι`.
* `bcfToLinf`, `dist_bcfToLinf`: `C(S¹) → ℓ^∞(S¹)` is an isometric embedding.
* `kuratowskiLinf`: the Kuratowski map of a filling, into `ℓ^∞(S¹)`. It is `1`-Lipschitz and
  isometric on the boundary.
* `exists_linf_filling`: **every `IsometricFilling M` gives a filling in `ℓ^∞(S¹)` of no larger
  area.** For any isometric circle `c : Circle2Pi → ℓ^∞(S¹)` there is a `1`-Lipschitz
  `Φ : M → ℓ^∞(S¹)` with `Φ ∘ ι = c` and `μH[2] (range Φ) ≤ μH[2] M`. So Gromov's `L^∞` filling
  area is at most the infimum over `IsometricFilling`s. The reverse inequality depends on which
  subsets of `ℓ^∞` count as fillings (compact surfaces whose boundary is `c`); it is a matter of
  definitions and is not stated here.
-/

open Set Metric
open scoped ENNReal BoundedContinuousFunction

@[expose] public section

noncomputable section

namespace BanachFillingExtension

/-- `ℓ^∞(ι)`: all bounded functions `ι → ℝ` with the sup norm. -/
abbrev Linf (ι : Type*) := lp (fun _ : ι => ℝ) ∞

/-- The Borel σ-algebra on `ℓ^∞(ι)`, for Hausdorff measures. -/
instance (ι : Type*) : MeasurableSpace (Linf ι) := borel _

instance (ι : Type*) : BorelSpace (Linf ι) := ⟨rfl⟩

/-! ### Coordinates in `ℓ^∞` -/

section Linf

variable {ι : Type*}

/-- A function with `|g θ| ≤ C` for all `θ`, as an element of `ℓ^∞(ι)`. -/
def ofBounded (g : ι → ℝ) (C : ℝ) (hg : ∀ θ, |g θ| ≤ C) : Linf ι :=
  ⟨g, memℓp_infty ⟨C, forall_mem_range.2 fun θ => by rw [Real.norm_eq_abs]; exact hg θ⟩⟩

@[simp] theorem ofBounded_apply (g : ι → ℝ) (C : ℝ) (hg : ∀ θ, |g θ| ≤ C) (θ : ι) :
    ofBounded g C hg θ = g θ := rfl

/-- A coordinate difference is at most the sup distance. -/
theorem abs_sub_le_dist (u v : Linf ι) (θ : ι) : |u θ - v θ| ≤ dist u v := by
  have h := lp.norm_apply_le_norm ENNReal.top_ne_zero (u - v) θ
  rwa [lp.coeFn_sub, Pi.sub_apply, Real.norm_eq_abs, ← dist_eq_norm] at h

/-- The sup distance is at most any uniform bound on coordinate differences. -/
theorem dist_le_of_forall {u v : Linf ι} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ θ, |u θ - v θ| ≤ C) : dist u v ≤ C := by
  rw [dist_eq_norm]
  refine lp.norm_le_of_forall_le hC fun θ => ?_
  rw [lp.coeFn_sub, Pi.sub_apply, Real.norm_eq_abs]
  exact h θ

theorem abs_apply_le_norm (u : Linf ι) (θ : ι) : |u θ| ≤ ‖u‖ := by
  rw [← Real.norm_eq_abs]
  exact lp.norm_apply_le_norm ENNReal.top_ne_zero u θ

end Linf

/-! ### The McShane formula -/

section McShane

variable {X : Type*} [PseudoMetricSpace X] {ι : Type*} {A : Set X}

/-- The McShane extension `x ↦ (θ ↦ ⨆ a ∈ A, f a θ - dist x a)`. -/
def mcShane (f : A → ι → ℝ) (x : X) (θ : ι) : ℝ := ⨆ a : A, (f a θ - dist x a)

variable {f : A → ι → ℝ} (hf : ∀ a b : A, ∀ θ, |f a θ - f b θ| ≤ dist (a : X) b)
include hf

/-- Every term is at most `f a₀ θ + dist x a₀`. -/
theorem term_le (x : X) (θ : ι) (a₀ a : A) :
    f a θ - dist x a ≤ f a₀ θ + dist x a₀ := by
  have h1 := (abs_le.1 (hf a a₀ θ)).2
  have h2 := dist_triangle (a : X) x a₀
  rw [dist_comm (a : X) x] at h2
  linarith

theorem bddAbove_terms (x : X) (θ : ι) (a₀ : A) :
    BddAbove (range fun a : A => f a θ - dist x a) :=
  ⟨_, forall_mem_range.2 (term_le hf x θ a₀)⟩

theorem le_mcShane (x : X) (θ : ι) (a : A) : f a θ - dist x a ≤ mcShane f x θ :=
  le_ciSup (bddAbove_terms hf x θ a) a

omit hf in
theorem mcShane_le [Nonempty A] (x : X) (θ : ι) {C : ℝ}
    (h : ∀ a : A, f a θ - dist x a ≤ C) : mcShane f x θ ≤ C :=
  ciSup_le h

/-- **It extends `f`.** -/
theorem mcShane_self (b : A) (θ : ι) : mcShane f b θ = f b θ := by
  have : Nonempty A := ⟨b⟩
  refine le_antisymm (mcShane_le _ θ fun a => ?_) ?_
  · have h := term_le hf (b : X) θ b a
    rwa [dist_self, add_zero] at h
  · have h := le_mcShane hf (b : X) θ b
    rwa [dist_self, sub_zero] at h

/-- One-sided Lipschitz bound. -/
theorem mcShane_le_add [Nonempty A] (x y : X) (θ : ι) :
    mcShane f x θ ≤ mcShane f y θ + dist x y := by
  refine mcShane_le x θ fun a => ?_
  have h1 := le_mcShane hf y θ a
  have h2 := dist_triangle y x (a : X)
  rw [dist_comm y x] at h2
  linarith

/-- **It is `1`-Lipschitz in each coordinate.** -/
theorem abs_mcShane_sub_le [Nonempty A] (x y : X) (θ : ι) :
    |mcShane f x θ - mcShane f y θ| ≤ dist x y := by
  have h1 := mcShane_le_add hf x y θ
  have h2 := mcShane_le_add hf y x θ
  rw [dist_comm y x] at h2
  rw [abs_le]
  constructor <;> linarith

/-- **It is bounded**, by `|f a₀ θ| + dist x a₀`. -/
theorem abs_mcShane_le (x : X) (θ : ι) (a₀ : A) :
    |mcShane f x θ| ≤ |f a₀ θ| + dist x a₀ := by
  have : Nonempty A := ⟨a₀⟩
  have h1 := le_mcShane hf x θ a₀
  have h2 := mcShane_le x θ (term_le hf x θ a₀)
  rw [abs_le]
  constructor <;> linarith [neg_abs_le (f a₀ θ), le_abs_self (f a₀ θ)]

end McShane

/-! ### McShane–Whitney in `ℓ^∞` -/

/-- A `1`-Lipschitz map into `ℓ^∞` has coordinatewise `1`-Lipschitz coordinates. -/
theorem abs_sub_le_of_lipschitz {X : Type*} [PseudoMetricSpace X] {ι : Type*} {A : Set X}
    {f : A → Linf ι} (hf : LipschitzWith 1 f) (a b : A) (θ : ι) :
    |f a θ - f b θ| ≤ dist (a : X) b := by
  have h := hf.dist_le_mul a b
  rw [NNReal.coe_one, one_mul, Subtype.dist_eq] at h
  exact (abs_sub_le_dist _ _ θ).trans h

/-- **McShane–Whitney extension into `ℓ^∞(ι)`.** Every `1`-Lipschitz map from a subset `A` of
a metric space into `ℓ^∞(ι)` extends to a `1`-Lipschitz map on the whole space. -/
theorem exists_lipschitz_extension {X : Type*} [PseudoMetricSpace X] {ι : Type*}
    (A : Set X) (f : A → Linf ι) (hf : LipschitzWith 1 f) :
    ∃ F : X → Linf ι, LipschitzWith 1 F ∧ ∀ a : A, F a = f a := by
  rcases isEmpty_or_nonempty A with hA | hA
  · exact ⟨fun _ => 0, (LipschitzWith.const 0).weaken zero_le_one,
      fun a => (hA.false a).elim⟩
  obtain ⟨a₀⟩ := id hA
  have hf' := abs_sub_le_of_lipschitz hf
  set g : A → ι → ℝ := fun a θ => f a θ
  have hbound : ∀ x θ, |mcShane g x θ| ≤ ‖f a₀‖ + dist x a₀ := fun x θ =>
    (abs_mcShane_le hf' x θ a₀).trans (by linarith [abs_apply_le_norm (f a₀) θ])
  refine ⟨fun x => ofBounded (mcShane g x) _ (hbound x), ?_, fun a => ?_⟩
  · refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [NNReal.coe_one, one_mul]
    exact dist_le_of_forall dist_nonneg fun θ => abs_mcShane_sub_le hf' x y θ
  · exact lp.ext (funext fun θ => mcShane_self hf' a θ)

/-! ### `C(S¹)` inside `ℓ^∞(S¹)` and the Kuratowski map -/

/-- The isometric inclusion `C(S¹) → ℓ^∞(S¹)`. -/
def bcfToLinf (g : Circle2Pi →ᵇ ℝ) : Linf Circle2Pi :=
  ofBounded g ‖g‖ fun θ => by rw [← Real.norm_eq_abs]; exact g.norm_coe_le_norm θ

theorem dist_bcfToLinf (g h : Circle2Pi →ᵇ ℝ) : dist (bcfToLinf g) (bcfToLinf h) = dist g h := by
  refine le_antisymm (dist_le_of_forall dist_nonneg fun θ => ?_) ?_
  · rw [bcfToLinf, bcfToLinf, ofBounded_apply, ofBounded_apply, ← Real.dist_eq]
    exact BoundedContinuousFunction.dist_coe_le_dist θ
  · refine (BoundedContinuousFunction.dist_le dist_nonneg).2 fun θ => ?_
    rw [Real.dist_eq]
    exact abs_sub_le_dist (bcfToLinf g) (bcfToLinf h) θ

theorem isometry_bcfToLinf : Isometry bcfToLinf :=
  Isometry.of_dist_eq dist_bcfToLinf

variable {M : Type*} [MetricSpace M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]

/-- The Kuratowski map `x ↦ (θ ↦ dist x (ι θ))` into `ℓ^∞(S¹)`. -/
def kuratowskiLinf (F : IsometricFilling M) (x : M) : Linf Circle2Pi :=
  bcfToLinf (kuratowskiBanach F x)

theorem kuratowskiLinf_lipschitzWith (F : IsometricFilling M) :
    LipschitzWith 1 (kuratowskiLinf F) :=
  isometry_bcfToLinf.lipschitzWith.comp (kuratowskiBanach_lipschitzWith F) |>.weaken (by simp)

/-- The Kuratowski map is isometric on the boundary circle. -/
theorem kuratowskiLinf_boundary_isometry (F : IsometricFilling M) :
    Isometry fun θ => kuratowskiLinf F (F.ι θ) :=
  Isometry.of_dist_eq fun θ₁ θ₂ => by
    rw [kuratowskiLinf, kuratowskiLinf, dist_bcfToLinf, kuratowskiBanach_boundary_isometry]

/-! ### Fillings in `ℓ^∞(S¹)` -/

/-- **Every isometric filling yields a filling in `ℓ^∞(S¹)` of no larger area.** For every
isometric circle `c` in `ℓ^∞(S¹)` there is a `1`-Lipschitz `Φ : M → ℓ^∞(S¹)` extending `c`
along the boundary, with `μH[2] (range Φ) ≤ μH[2] M`. -/
theorem exists_linf_filling (F : IsometricFilling M) (c : Circle2Pi → Linf Circle2Pi)
    (hc : Isometry c) :
    ∃ Φ : M → Linf Circle2Pi, LipschitzWith 1 Φ ∧ (∀ θ, Φ (F.ι θ) = c θ) ∧
      MeasureTheory.Measure.hausdorffMeasure 2 (range Φ) ≤
        MeasureTheory.Measure.hausdorffMeasure 2 (univ : Set M) := by
  have hinv : ∀ θ, Function.invFun F.ι (F.ι θ) = θ :=
    Function.leftInverse_invFun F.isometry_ι.injective
  set f : range F.ι → Linf Circle2Pi := fun a => c (Function.invFun F.ι a)
  have hf : LipschitzWith 1 f := by
    refine LipschitzWith.of_dist_le_mul fun a b => ?_
    obtain ⟨_, θ, rfl⟩ := a
    obtain ⟨_, φ, rfl⟩ := b
    rw [NNReal.coe_one, one_mul, Subtype.dist_eq, F.isometry_ι.dist_eq]
    simp only [f, hinv, hc.dist_eq, le_refl]
  obtain ⟨Φ, hΦ, hext⟩ := exists_lipschitz_extension (range F.ι) f hf
  refine ⟨Φ, hΦ, fun θ => ?_, lipschitzWith_one_hausdorffMeasure_range_le Φ hΦ⟩
  have h := hext ⟨F.ι θ, mem_range_self θ⟩
  simp only [f, hinv] at h
  exact h

/-- In particular the Kuratowski circle of `F` itself is filled in `ℓ^∞(S¹)` within area
`μH[2] M`. -/
theorem exists_linf_filling_kuratowski (F : IsometricFilling M) :
    ∃ Φ : M → Linf Circle2Pi, LipschitzWith 1 Φ ∧
      (∀ θ, Φ (F.ι θ) = kuratowskiLinf F (F.ι θ)) ∧
      MeasureTheory.Measure.hausdorffMeasure 2 (range Φ) ≤
        MeasureTheory.Measure.hausdorffMeasure 2 (univ : Set M) :=
  exists_linf_filling F _ (kuratowskiLinf_boundary_isometry F)

end BanachFillingExtension
