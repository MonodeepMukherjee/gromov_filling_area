/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.AreaContraction
public import GromovFillingArea.DiamondAreaBound
public import Mathlib.CategoryTheory.Category.Basic

/-!
# Category theory of isometric fillings

A metric space is a category enriched over `([0, ∞], ≥, +)` (Lawvere). In that dictionary a
`1`-Lipschitz map is a functor, the Kuratowski map `x ↦ dist x (ι ·)` is the Yoneda embedding
restricted to the boundary, and the McShane–Whitney formulas are Kan extensions.

## Main results

* `FillObj`: the category of isometric fillings of the circle. Morphisms are `1`-Lipschitz maps
  commuting with the boundary.
* `area_le_of_surjective`: area is monotone along surjective morphisms.
* `yonedaImage`, `toYoneda`: every filling maps onto its Yoneda image, a filling inside
  `C(S¹)`, of no larger area.
* `dist_toYoneda_boundary`: the Yoneda lemma, `dist (y x) (y (ι θ)) = dist x (ι θ)`.
* `kuratowski_yonedaImage`: the construction is idempotent.
* `toYoneda_epi`: the unit `toYoneda` is an epimorphism.
* `gromov_iff_yonedaReduced`: the filling area conjecture (in the form of
  `GromovFillingAreaConjecture`) is equivalent to its restriction to Yoneda images.
* `lan_le_iff`, `le_ran_iff`: Kan extensions along a subspace inclusion.

None of this improves a numerical lower bound. Two limits of the reduction:

* It is not a categorical reflection. A morphism `X ⟶ Y` may shrink distances to the boundary,
  so it need not induce a map on Yoneda images.
* It concerns `GromovFillingAreaConjecture`, which quantifies over all compact metric fillings,
  a larger class than surfaces. The Yoneda image of a surface need not be a surface.
-/

open CategoryTheory MeasureTheory Set Metric
open scoped ENNReal BoundedContinuousFunction

@[expose] public section

noncomputable section

namespace CategoricalFilling

/-- An object of the category of fillings: a compact metric space with an isometric filling
structure. -/
structure FillObj where
  carrier : Type
  [metric : MetricSpace carrier]
  [compact : CompactSpace carrier]
  [measurable : MeasurableSpace carrier]
  [borel : BorelSpace carrier]
  filling : IsometricFilling carrier

attribute [instance] FillObj.metric FillObj.compact FillObj.measurable FillObj.borel

/-- A morphism of fillings: a `1`-Lipschitz map which is the identity on the boundary. -/
@[ext]
structure FillHom (X Y : FillObj) where
  map : X.carrier → Y.carrier
  lipschitz : LipschitzWith 1 map
  boundary : ∀ θ, map (X.filling.ι θ) = Y.filling.ι θ

instance : Category FillObj where
  Hom := FillHom
  id X := ⟨id, LipschitzWith.id, fun _ => rfl⟩
  comp f g := ⟨g.map ∘ f.map, (g.lipschitz.comp f.lipschitz).weaken (by simp),
    fun θ => by simp [f.boundary, g.boundary]⟩

/-- The area functional on fillings. -/
def area (X : FillObj) : ℝ≥0∞ := μH[2] (univ : Set X.carrier)

/-- **Area is monotone along surjective morphisms.** -/
theorem area_le_of_surjective {X Y : FillObj} (f : X ⟶ Y) (hf : Function.Surjective f.map) :
    area Y ≤ area X := by
  have h := lipschitzWith_one_hausdorffMeasure_range_le f.map f.lipschitz
  rwa [hf.range_eq] at h

/-! ### The Yoneda image -/

section Yoneda

variable (X : FillObj)

/-- The carrier of the Yoneda image: the set of boundary distance profiles. -/
abbrev YonedaCarrier : Type := range (kuratowskiBanach X.filling)

instance : CompactSpace (YonedaCarrier X) :=
  isCompact_iff_compactSpace.1
    (isCompact_range (kuratowskiBanach_lipschitzWith X.filling).continuous)

instance : MeasurableSpace (YonedaCarrier X) := borel _

instance : BorelSpace (YonedaCarrier X) := ⟨rfl⟩

/-- The corestricted Kuratowski map. -/
def yonedaMap (x : X.carrier) : YonedaCarrier X :=
  ⟨kuratowskiBanach X.filling x, mem_range_self x⟩

theorem yonedaMap_lipschitzWith : LipschitzWith 1 (yonedaMap X) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  exact (kuratowskiBanach_lipschitzWith X.filling).dist_le_mul x y

theorem yonedaMap_surjective : Function.Surjective (yonedaMap X) := by
  rintro ⟨_, x, rfl⟩
  exact ⟨x, rfl⟩

/-- The Yoneda image is again an isometric filling: a retraction of it onto the circle would
compose with `yonedaMap` to a retraction of `X`. -/
def yonedaFilling : IsometricFilling (YonedaCarrier X) where
  ι θ := yonedaMap X (X.filling.ι θ)
  isometry_ι := Isometry.of_dist_eq fun θ₁ θ₂ =>
    kuratowskiBanach_boundary_isometry X.filling θ₁ θ₂
  is_orientable_surface := True
  valid_topology := trivial
  no_boundary_retraction := by
    rintro ⟨r, hr, hb⟩
    exact X.filling.no_boundary_retraction
      ⟨r ∘ yonedaMap X, hr.comp (yonedaMap_lipschitzWith X).continuous, hb⟩

/-- The Yoneda image as an object. -/
def yonedaImage : FillObj := ⟨YonedaCarrier X, yonedaFilling X⟩

/-- The unit morphism `X ⟶ yonedaImage X`. -/
def toYoneda : X ⟶ yonedaImage X :=
  ⟨yonedaMap X, yonedaMap_lipschitzWith X, fun _ => rfl⟩

/-- **The Yoneda image has no larger area.** -/
theorem area_yonedaImage_le : area (yonedaImage X) ≤ area X :=
  area_le_of_surjective (toYoneda X) (yonedaMap_surjective X)

/-- **Yoneda lemma.** Distances to boundary points are unchanged by `toYoneda`. -/
theorem dist_toYoneda_boundary (x : X.carrier) (θ : Circle2Pi) :
    dist (yonedaMap X x) (yonedaMap X (X.filling.ι θ)) = dist x (X.filling.ι θ) := by
  refine le_antisymm ?_ ?_
  · have h := (yonedaMap_lipschitzWith X).dist_le_mul x (X.filling.ι θ)
    rwa [NNReal.coe_one, one_mul] at h
  · have h := BoundedContinuousFunction.dist_coe_le_dist
      (f := kuratowskiBanach X.filling x)
      (g := kuratowskiBanach X.filling (X.filling.ι θ)) θ
    rw [kuratowskiBanach_apply, kuratowskiBanach_apply, kuratowskiMap_boundary,
      dist_self, Real.dist_eq, sub_zero] at h
    exact (le_abs_self _).trans h

/-- **Idempotence.** The boundary profile of a point of the Yoneda image is that point. -/
theorem kuratowski_yonedaImage (p : YonedaCarrier X) :
    kuratowskiBanach (yonedaFilling X) p = p.1 := by
  obtain ⟨x, rfl⟩ := yonedaMap_surjective X p
  ext θ
  exact dist_toYoneda_boundary X x θ

end Yoneda

/-! ### Reducedness -/

/-- A filling is Yoneda-reduced when its points are separated, isometrically, by their boundary
distance profiles. -/
def YonedaReduced (Y : FillObj) : Prop := Isometry (kuratowskiBanach Y.filling)

/-- Every Yoneda image is Yoneda-reduced. -/
theorem yonedaReduced_yonedaImage (X : FillObj) : YonedaReduced (yonedaImage X) := by
  have h : ∀ p q : YonedaCarrier X, dist (kuratowskiBanach (yonedaFilling X) p)
      (kuratowskiBanach (yonedaFilling X) q) = dist p q := fun p q => by
    rw [kuratowski_yonedaImage, kuratowski_yonedaImage, Subtype.dist_eq]
  exact Isometry.of_dist_eq h

/-- The unit is an epimorphism, since it is surjective. -/
theorem toYoneda_epi (X : FillObj) : Epi (toYoneda X) := by
  refine ⟨fun {Y} g h e => FillHom.ext (funext fun p => ?_)⟩
  obtain ⟨x, rfl⟩ := yonedaMap_surjective X p
  exact congrFun (congrArg FillHom.map e) x

/-! ### The reduction -/

/-- **The reduction.** The filling area conjecture holds for all isometric fillings exactly
when it holds for the Yoneda images, which are compact subsets of `C(S¹)`. -/
theorem gromov_iff_yonedaReduced :
    GromovFillingAreaConjecture ↔ ∀ X : FillObj, (8 : ℝ≥0∞) ≤ area (yonedaImage X) := by
  constructor
  · intro h X
    exact h (yonedaImage X).carrier ⟨(yonedaImage X).filling⟩
  · intro h M _ _ _ _ hM
    obtain ⟨F⟩ := hM
    exact (h ⟨M, F⟩).trans (area_yonedaImage_le ⟨M, F⟩)

/-- The universal diamond bound, read on Yoneda images. -/
theorem pi_sq_div_two_le_area_yonedaImage (X : FillObj) :
    ENNReal.ofReal (Real.pi ^ 2 / 2) ≤ area (yonedaImage X) :=
  gromov_universal_pi_sq_div_two_bound (yonedaImage X).filling

/-! ### Kan extensions along a subspace -/

section Kan

variable {P : Type*} [PseudoMetricSpace P] {A : Set P} [Nonempty A]

/-- The left Kan extension (McShane): the least `1`-Lipschitz function above `f`. -/
def lan (f : A → ℝ) (x : P) : ℝ := ⨆ a : A, (f a - dist x a)

/-- The right Kan extension (Whitney): the greatest `1`-Lipschitz function below `f`. -/
def ran (f : A → ℝ) (x : P) : ℝ := ⨅ a : A, (f a + dist x a)

/-- **Adjunction `lan ⊣ restriction`.** -/
theorem lan_le_iff {f : A → ℝ} {g : P → ℝ} (hg : LipschitzWith 1 g)
    (x₀ : P)
    (hb : BddAbove (range fun a : A => f a - dist x₀ a)) :
    (∀ a : A, f a ≤ g a) ↔ ∀ x, lan f x ≤ g x := by
  have hlip : ∀ x y : P, g y ≤ g x + dist x y := fun x y => by
    have h := hg.dist_le_mul y x
    rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_comm y x] at h
    linarith [le_abs_self (g y - g x)]
  constructor
  · intro h x
    refine ciSup_le fun a => ?_
    linarith [h a, hlip x a]
  · intro h a
    have hbd : BddAbove (range fun b : A => f b - dist (a : P) b) := by
      obtain ⟨C, hC⟩ := hb
      refine ⟨C + dist x₀ a, forall_mem_range.2 fun b => ?_⟩
      have h1 : f b - dist x₀ b ≤ C := hC (mem_range_self b)
      linarith [dist_triangle x₀ (a : P) b]
    have h1 := le_ciSup hbd a
    rw [dist_self, sub_zero] at h1
    exact h1.trans (h a)

/-- **Adjunction `restriction ⊣ ran`.** -/
theorem le_ran_iff {f : A → ℝ} {g : P → ℝ} (hg : LipschitzWith 1 g) (x₀ : P)
    (hb : BddBelow (range fun a : A => f a + dist x₀ a)) :
    (∀ a : A, g a ≤ f a) ↔ ∀ x, g x ≤ ran f x := by
  have hlip : ∀ x y : P, g x ≤ g y + dist x y := fun x y => by
    have h := hg.dist_le_mul x y
    rw [NNReal.coe_one, one_mul, Real.dist_eq] at h
    linarith [le_abs_self (g x - g y)]
  constructor
  · intro h x
    refine le_ciInf fun a => ?_
    linarith [h a, hlip x a]
  · intro h a
    have hbd : BddBelow (range fun b : A => f b + dist (a : P) b) := by
      obtain ⟨C, hC⟩ := hb
      refine ⟨C - dist x₀ a, forall_mem_range.2 fun b => ?_⟩
      have h1 : C ≤ f b + dist x₀ b := hC (mem_range_self b)
      linarith [dist_triangle x₀ (a : P) b]
    have h1 := ciInf_le hbd a
    rw [dist_self, add_zero] at h1
    exact (h a).trans h1

end Kan

end CategoricalFilling
