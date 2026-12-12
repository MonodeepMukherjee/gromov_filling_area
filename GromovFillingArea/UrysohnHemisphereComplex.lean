/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.UrysohnHemisphere
public import Mathlib.Analysis.Convex.SimplicialComplex.AffineIndependentUnion

/-!
# `UW_1(hemisphere) ≤ 2π/3` in the simplicial sense

The tripod map of `UrysohnHemisphere` is realized as a map into a genuine finite geometric
simplicial complex of dimension `1`: the star `starK ⊂ ℝ⁴` with centre `e₀`, tips `e₁, e₂, e₃`
and edges `[e₀, eᵢ]` (built with Mathlib's `SimplicialComplex.ofAffineIndependent`, since the
standard basis is affinely independent).

* `isComplexOfDim_starK`: `starK` is a finite complex of dimension `≤ 1`.
* `urysohnWidth_one_hemi_le`: **`UW_1(Hemi) ≤ 2π/3`**.
* `urysohnWidth_one_hemi_lt_zero`: `UW_1(Hemi) < UW_0(Hemi) = π`.

Whether `UW_1(M) ≥ 2π/3` holds for every filling over all `1`-complexes is open here. Tree
targets are handled in `UrysohnTreeSet` and `UrysohnTreeComplex`; circle targets on simply
connected fillings in `UrysohnCover`.
-/

open Set Metric UrysohnWidth UrysohnStarPod UrysohnHemisphere Hemisphere Geometry
open scoped ENNReal

@[expose] public section

noncomputable section

namespace UrysohnHemisphereComplex

/-- The standard basis of `ℝ⁴`. -/
def bv (j : Fin 4) : Amb 4 := EuclideanSpace.single j 1

/-- Centre of the star. -/
def ctr : Amb 4 := bv 0

/-- Tips of the star. -/
def tip (i : Fin 3) : Amb 4 := bv i.succ

/-- Faces: nonempty subsets of an edge `{e₀, eᵢ}`. -/
def starFaces : Set (Finset (Amb 4)) := {s | s.Nonempty ∧ ∃ i : Fin 3, s ⊆ {ctr, tip i}}

/-- The abstract star. -/
def starAbs : PreAbstractSimplicialComplex (Amb 4) where
  faces := starFaces
  isRelLowerSet_faces := fun _ hs =>
    ⟨hs.1, fun _ hts ht => ⟨ht, hs.2.imp fun _ hi => Finset.Subset.trans hts hi⟩⟩

theorem bv_linearIndependent : LinearIndependent ℝ bv := by
  have h : bv = ⇑(EuclideanSpace.basisFun (Fin 4) ℝ).toBasis := by
    rw [OrthonormalBasis.coe_toBasis]
    exact funext fun j => (EuclideanSpace.basisFun_apply (Fin 4) ℝ j).symm
  rw [h]
  exact (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.linearIndependent

theorem star_indep :
    AffineIndependent ℝ (Subtype.val : (⋃ s ∈ starAbs.faces, (s : Set (Amb 4))) → Amb 4) := by
  refine bv_linearIndependent.affineIndependent.range.mono fun x hx => ?_
  simp only [Set.mem_iUnion, Finset.mem_coe] at hx
  obtain ⟨s, hs, hx⟩ := hx
  obtain ⟨-, i, hi⟩ := hs
  rcases Finset.mem_insert.1 (hi hx) with h | h
  · exact ⟨0, h.symm⟩
  · exact ⟨i.succ, (Finset.mem_singleton.1 h).symm⟩

/-- The geometric star complex in `ℝ⁴`. -/
def starK : SimplicialComplex ℝ (Amb 4) :=
  SimplicialComplex.ofAffineIndependent starAbs star_indep

theorem mem_starK_faces {s : Finset (Amb 4)} :
    s ∈ starK.faces ↔ s.Nonempty ∧ ∃ i : Fin 3, s ⊆ {ctr, tip i} :=
  Iff.rfl

theorem isComplexOfDim_starK : IsComplexOfDim 1 starK := by
  refine ⟨(Set.finite_iUnion fun i : Fin 3 =>
    (Finset.powerset ({ctr, tip i} : Finset (Amb 4))).finite_toSet).subset fun s hs => ?_,
    fun s hs => ?_⟩
  · obtain ⟨-, i, hi⟩ := mem_starK_faces.1 hs
    exact Set.mem_iUnion.2 ⟨i, Finset.mem_coe.2 (Finset.mem_powerset.2 hi)⟩
  · obtain ⟨-, i, hi⟩ := mem_starK_faces.1 hs
    exact (Finset.card_le_card hi).trans ((Finset.card_insert_le _ _).trans (by simp))

/-! ### The tripod map into `starK` -/

/-- Coordinates of the tripod map. -/
def a (x : Hemi) (k : Fin 3) : ℝ := triVec x k

theorem continuous_a (k : Fin 3) : Continuous fun x => a x k :=
  (continuous_apply k).comp (continuous_subtype_val.comp continuous_tri)

theorem a_nonneg (x : Hemi) (k : Fin 3) : 0 ≤ a x k := (triVec_mem x).1 k

theorem s3_le_two : s3 ≤ 2 := by nlinarith [s3_mul_self, s3_pos]

theorem a_le_four (x : Hemi) (k : Fin 3) : a x k ≤ 4 := by
  have hn := planar_norm_le x
  have hp : |x.1 0| ≤ 1 := abs_le.2 ⟨by nlinarith [sq_nonneg (x.1 1)],
    by nlinarith [sq_nonneg (x.1 1)]⟩
  have hq : |x.1 1| ≤ 1 := abs_le.2 ⟨by nlinarith [sq_nonneg (x.1 0)],
    by nlinarith [sq_nonneg (x.1 0)]⟩
  have hs := s3_le_two
  have hs0 := s3_pos
  have hp' := abs_le.1 hp
  have hq' := abs_le.1 hq
  fin_cases k <;> simp only [a, triVec, f0, f1, f2] <;>
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
    refine max_le (by norm_num) ((min_le_left _ _).trans ?_) <;> nlinarith

/-- The tripod map as a point of `ℝ⁴`. -/
def ψ (x : Hemi) : Amb 4 :=
  ctr + (a x 0 / 4) • (tip 0 - ctr) + (a x 1 / 4) • (tip 1 - ctr) + (a x 2 / 4) • (tip 2 - ctr)

theorem continuous_ψ : Continuous ψ := by
  have h0 := continuous_a 0
  have h1 := continuous_a 1
  have h2 := continuous_a 2
  unfold ψ
  fun_prop

theorem ψ_coord (x : Hemi) (k : Fin 3) : ψ x k.succ = a x k / 4 := by
  fin_cases k <;> simp [ψ, ctr, tip, bv]

theorem a_eq_of_ψ_eq {x y : Hemi} (h : ψ x = ψ y) (k : Fin 3) : a x k = a y k := by
  have := congrArg (fun v : Amb 4 => v k.succ) h
  simp only [ψ_coord] at this
  linarith

/-- A point `c + t (v - c)` with `t ∈ [0, 1]` lies in `convexHull {c, v}`. -/
theorem mem_convexHull_pair_of {c v : Amb 4} {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    c + t • (v - c) ∈ convexHull ℝ ({c, v} : Set (Amb 4)) := by
  rw [convexHull_pair]
  refine ⟨1 - t, t, by linarith, h0, by ring, ?_⟩
  simp only [smul_sub, sub_smul, one_smul]
  abel

theorem ψ_mem_space (x : Hemi) : ψ x ∈ starK.space := by
  have hv := (triVec_mem x).2
  rw [SimplicialComplex.mem_space_iff]
  have edge : ∀ i : Fin 3, (∀ j, j ≠ i → a x j = 0) →
      ∃ s ∈ starK.faces, ψ x ∈ convexHull ℝ (s : Set (Amb 4)) := fun i hj => by
    refine ⟨{ctr, tip i}, mem_starK_faces.2 ⟨by simp, i, le_rfl⟩, ?_⟩
    have e : ψ x = ctr + (a x i / 4) • (tip i - ctr) := by
      fin_cases i
      · simp only [ψ, Fin.zero_eta]
        rw [hj 1 (by decide), hj 2 (by decide)]; simp
      · simp only [ψ, Fin.mk_one]
        rw [hj 0 (by decide), hj 2 (by decide)]; simp
      · simp only [ψ, Fin.reduceFinMk]
        rw [hj 0 (by decide), hj 1 (by decide)]; simp
    rw [e, Finset.coe_pair]
    exact mem_convexHull_pair_of (by linarith [a_nonneg x i]) (by linarith [a_le_four x i])
  by_cases h0 : a x 0 = 0
  · by_cases h1 : a x 1 = 0
    · exact edge 2 fun j hj => by fin_cases j <;> simp_all
    · exact edge 1 fun j hj => by
        by_contra hj'
        exact hj (Fin.ext (by have := hv j 1 hj' h1; omega))
  · exact edge 0 fun j hj => by
      by_contra hj'
      exact hj (hv j 0 hj' h0)

/-- The tripod map into the star complex. -/
def ψK : C(Hemi, starK.space) := ⟨fun x => ⟨ψ x, ψ_mem_space x⟩,
  continuous_ψ.subtype_mk _⟩

theorem fibreWidth_ψK_le : fibreWidth ψK ≤ ENNReal.ofReal (2 * Real.pi / 3) := by
  refine (fibreWidth_le fun x y h => edist_le_fibreWidth (f := tri) ?_).trans fibreWidth_tri_le
  have hψ : ψ x = ψ y := congrArg Subtype.val h
  exact Subtype.ext (funext fun k => a_eq_of_ψ_eq hψ k)

/-- **`UW_1(Hemi) ≤ 2π/3`.** -/
theorem urysohnWidth_one_hemi_le : urysohnWidth 1 Hemi ≤ ENNReal.ofReal (2 * Real.pi / 3) :=
  (urysohnWidth_le isComplexOfDim_starK ψK).trans fibreWidth_ψK_le

/-- `UW_1(Hemi) < UW_0(Hemi)`. -/
theorem urysohnWidth_one_hemi_lt_zero : urysohnWidth 1 Hemi < urysohnWidth 0 Hemi := by
  rw [urysohnWidth_zero_hemi]
  exact urysohnWidth_one_hemi_le.trans_lt
    ((ENNReal.ofReal_lt_ofReal_iff Real.pi_pos).2 (by linarith [Real.pi_pos]))

end UrysohnHemisphereComplex

end

end
