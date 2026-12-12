/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import Mathlib.Analysis.Convex.SimplicialComplex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.EMetricSpace.Diam
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.Connected.TotallyDisconnected

/-!
# Urysohn width

For a map `f : X → Y` out of an (extended pseudo)metric space, `fibreWidth f` is the supremum of
the diameters of the fibres `f ⁻¹' {y}`. The **Urysohn `k`-width** of `X` is

  `UW_k(X) = inf { fibreWidth f | f : X → |K| continuous, K a finite complex, dim K ≤ k }`.

Complexes are Mathlib's geometric `Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin N))`
with finitely many faces, each with at most `k + 1` vertices. Every finite simplicial complex
embeds in some `ℝ^N`, so this is the usual definition. We also define `widthInto X Y`, the width
relative to a fixed target `Y`.

## Results

* `fibreWidth_le`, `edist_le_fibreWidth`: the two directions of the definition.
* `fibreWidth_le_comp`, `fibreWidth_comp_of_injective`: post-composition can only merge fibres.
* `const_mul_fibreWidth_comp_le`: if `c · d(x, y) ≤ d(φ x, φ y)`, then
  `c · fibreWidth (f ∘ φ) ≤ fibreWidth f`.
* `urysohnWidth_anti`: `UW_l ≤ UW_k` for `k ≤ l`.
* `const_mul_urysohnWidth_le`: **expanding maps** `c · d ≤ d ∘ φ` give
  `c · UW_k(X) ≤ UW_k(X')` (scaling and isometric embeddings are special cases).
  The naive "monotone under `1`-Lipschitz maps" is false (collapse `X'` to a point); the
  correct direction is this one.
* `urysohnWidth_le_ediam`: `UW_k(X) ≤ diam X`, via the one-point complex.
* `urysohnWidth_zero_eq_ediam`: `UW_0(X) = diam X` for connected `X` (a `0`-complex is a finite
  discrete set, so maps to it from a connected space are constant).
-/

open Set Metric Geometry
open scoped ENNReal

@[expose] public section

noncomputable section

namespace UrysohnWidth

variable {X X' Y Y' : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace X']

/-! ### Fibre width of a map -/

/-- The supremum of the diameters of the fibres of `f`. -/
def fibreWidth (f : X → Y) : ℝ≥0∞ := ⨆ y : Y, ediam (f ⁻¹' {y})

theorem ediam_fibre_le_fibreWidth (f : X → Y) (y : Y) : ediam (f ⁻¹' {y}) ≤ fibreWidth f :=
  le_iSup (fun y => ediam (f ⁻¹' {y})) y

/-- Two points in the same fibre are at most `fibreWidth f` apart. -/
theorem edist_le_fibreWidth {f : X → Y} {x x' : X} (h : f x = f x') :
    edist x x' ≤ fibreWidth f :=
  (edist_le_ediam_of_mem (show x ∈ f ⁻¹' {f x'} from h)
    (show x' ∈ f ⁻¹' {f x'} from rfl)).trans (ediam_fibre_le_fibreWidth f (f x'))

/-- Upper bound on `fibreWidth` from a bound on pairs in a common fibre. -/
theorem fibreWidth_le {f : X → Y} {d : ℝ≥0∞} (h : ∀ x x', f x = f x' → edist x x' ≤ d) :
    fibreWidth f ≤ d :=
  iSup_le fun y => ediam_le fun x hx x' hx' =>
    h x x' ((hx : f x = y).trans (hx' : f x' = y).symm)

/-- Post-composition can only merge fibres. -/
theorem fibreWidth_le_comp (f : X → Y) (g : Y → Y') : fibreWidth f ≤ fibreWidth (g ∘ f) :=
  fibreWidth_le fun _ _ h => edist_le_fibreWidth (f := g ∘ f) (congrArg g h)

/-- Post-composition with an injective map does not change the fibre width. -/
theorem fibreWidth_comp_of_injective (f : X → Y) {g : Y → Y'} (hg : Function.Injective g) :
    fibreWidth (g ∘ f) = fibreWidth f :=
  le_antisymm (fibreWidth_le fun _ _ h => edist_le_fibreWidth (hg h)) (fibreWidth_le_comp f g)

/-- `c · diam s ≤ d` from the pairwise bound, for finite `c`. -/
theorem const_mul_ediam_le {s : Set X} {c d : ℝ≥0∞} (hc : c ≠ ⊤)
    (h : ∀ x ∈ s, ∀ y ∈ s, c * edist x y ≤ d) : c * ediam s ≤ d := by
  rcases eq_or_ne c 0 with rfl | hc0
  · simp
  rw [mul_comm, ← ENNReal.le_div_iff_mul_le (Or.inl hc0) (Or.inl hc)]
  refine ediam_le fun x hx y hy => ?_
  rw [ENNReal.le_div_iff_mul_le (Or.inl hc0) (Or.inl hc), mul_comm]
  exact h x hx y hy

/-- **Expanding maps shrink fibre width by at most their expansion factor.** -/
theorem const_mul_fibreWidth_comp_le {φ : X → X'} {c : ℝ≥0∞} (hc : c ≠ ⊤)
    (hφ : ∀ x y, c * edist x y ≤ edist (φ x) (φ y)) (f : X' → Y) :
    c * fibreWidth (f ∘ φ) ≤ fibreWidth f := by
  rw [fibreWidth, ENNReal.mul_iSup]
  refine iSup_le fun y => const_mul_ediam_le hc fun x hx x' hx' => (hφ x x').trans ?_
  exact edist_le_fibreWidth ((hx : f (φ x) = y).trans (hx' : f (φ x') = y).symm)

/-- A constant map has fibre width `diam X`. -/
theorem fibreWidth_const_le (y : Y) : fibreWidth (fun _ : X => y) ≤ ediam (univ : Set X) :=
  fibreWidth_le fun _ _ _ => edist_le_ediam_of_mem (mem_univ _) (mem_univ _)

/-- A map that is constant has fibre width at least `diam X`. -/
theorem ediam_le_fibreWidth_of_const {f : X → Y} (hf : ∀ x x', f x = f x') :
    ediam (univ : Set X) ≤ fibreWidth f :=
  ediam_le fun x _ x' _ => edist_le_fibreWidth (hf x x')

/-! ### Width relative to a target space -/

/-- The width of `X` relative to the target `Y`: inf of `fibreWidth f` over continuous
`f : X → Y`. -/
def widthInto (X Y : Type*) [PseudoEMetricSpace X] [TopologicalSpace Y] : ℝ≥0∞ :=
  ⨅ f : C(X, Y), fibreWidth f

variable [TopologicalSpace Y] [TopologicalSpace Y']

theorem widthInto_le (f : C(X, Y)) : widthInto X Y ≤ fibreWidth f := iInf_le _ f

theorem le_widthInto {d : ℝ≥0∞} (h : ∀ f : C(X, Y), d ≤ fibreWidth f) : d ≤ widthInto X Y :=
  le_iInf h

/-- A continuous injection `Y → Y'` gives `widthInto X Y' ≤ widthInto X Y`. -/
theorem widthInto_le_of_injective (e : C(Y, Y')) (he : Function.Injective e) :
    widthInto X Y' ≤ widthInto X Y :=
  le_widthInto fun f => (widthInto_le (e.comp f)).trans
    (fibreWidth_comp_of_injective f he).le

/-! ### Urysohn width -/

/-- Euclidean space `ℝ^N`, the ambient space of geometric complexes. -/
abbrev Amb (N : ℕ) := EuclideanSpace ℝ (Fin N)

/-- `K` is a finite geometric simplicial complex of dimension at most `k`. -/
def IsComplexOfDim (k : ℕ) {N : ℕ} (K : SimplicialComplex ℝ (Amb N)) : Prop :=
  K.faces.Finite ∧ ∀ s ∈ K.faces, s.card ≤ k + 1

theorem IsComplexOfDim.mono {k l N : ℕ} {K : SimplicialComplex ℝ (Amb N)}
    (hK : IsComplexOfDim k K) (hkl : k ≤ l) : IsComplexOfDim l K :=
  ⟨hK.1, fun s hs => (hK.2 s hs).trans (by omega)⟩

/-- The **Urysohn `k`-width**: inf of the fibre width over continuous maps to finite complexes
of dimension at most `k`. -/
def urysohnWidth (k : ℕ) (X : Type*) [PseudoEMetricSpace X] : ℝ≥0∞ :=
  ⨅ (N : ℕ) (K : SimplicialComplex ℝ (Amb N)) (_ : IsComplexOfDim k K), widthInto X K.space

theorem urysohnWidth_le {k N : ℕ} {K : SimplicialComplex ℝ (Amb N)} (hK : IsComplexOfDim k K)
    (f : C(X, K.space)) : urysohnWidth k X ≤ fibreWidth f :=
  (iInf_le _ N).trans <| (iInf_le _ K).trans <| (iInf_le _ hK).trans (widthInto_le f)

theorem le_urysohnWidth {k : ℕ} {d : ℝ≥0∞}
    (h : ∀ (N : ℕ) (K : SimplicialComplex ℝ (Amb N)), IsComplexOfDim k K →
      ∀ f : C(X, K.space), d ≤ fibreWidth f) : d ≤ urysohnWidth k X :=
  le_iInf fun N => le_iInf fun K => le_iInf fun hK => le_widthInto (h N K hK)

/-- `UW_l ≤ UW_k` for `k ≤ l`. -/
theorem urysohnWidth_anti {k l : ℕ} (hkl : k ≤ l) : urysohnWidth l X ≤ urysohnWidth k X :=
  le_urysohnWidth fun _ _ hK f => urysohnWidth_le (hK.mono hkl) f

theorem urysohnWidth_succ_le (k : ℕ) : urysohnWidth (k + 1) X ≤ urysohnWidth k X :=
  urysohnWidth_anti (Nat.le_succ k)

/-- **Expanding maps.** If `φ : X → X'` is continuous and `c · d(x, y) ≤ d(φ x, φ y)`, then
`c · UW_k(X) ≤ UW_k(X')`. -/
theorem const_mul_urysohnWidth_le (k : ℕ) (φ : C(X, X')) {c : ℝ≥0∞} (hc : c ≠ ⊤)
    (hφ : ∀ x y, c * edist x y ≤ edist (φ x) (φ y)) :
    c * urysohnWidth k X ≤ urysohnWidth k X' :=
  le_urysohnWidth fun _ _ hK f =>
    (mul_le_mul_right (urysohnWidth_le hK (f.comp φ)) c).trans
      (const_mul_fibreWidth_comp_le hc hφ f)

/-- **Monotonicity under isometric embeddings** (more generally, distance non-decreasing
continuous maps). -/
theorem urysohnWidth_le_of_expanding (k : ℕ) (φ : C(X, X'))
    (hφ : ∀ x y, edist x y ≤ edist (φ x) (φ y)) : urysohnWidth k X ≤ urysohnWidth k X' := by
  simpa using const_mul_urysohnWidth_le k φ ENNReal.one_ne_top (by simpa using hφ)

/-! ### The one-point complex and `UW_k ≤ diam` -/

/-- The complex with the single vertex `0 ∈ ℝ^N`. -/
def pointComplex (N : ℕ) : SimplicialComplex ℝ (Amb N) :=
  SimplicialComplex.ofErase {s | s ⊆ {0}}
    (fun s hs => by
      have : Subsingleton s := ⟨fun a b => Subtype.ext
        ((Finset.mem_singleton.1 (hs a.2)).trans (Finset.mem_singleton.1 (hs b.2)).symm)⟩
      exact affineIndependent_of_subsingleton ℝ _)
    (fun _ _ hab ha => Finset.Subset.trans hab ha)
    (fun s hs t ht => by
      rcases Finset.subset_singleton_iff.1 hs with rfl | rfl <;>
        rcases Finset.subset_singleton_iff.1 ht with rfl | rfl <;> simp)

theorem mem_pointComplex_faces {N : ℕ} {s : Finset (Amb N)} :
    s ∈ (pointComplex N).faces ↔ s ⊆ {0} ∧ s ≠ ∅ :=
  Iff.rfl

theorem singleton_zero_mem_pointComplex (N : ℕ) :
    ({0} : Finset (Amb N)) ∈ (pointComplex N).faces :=
  mem_pointComplex_faces.2 ⟨Finset.Subset.refl _, by simp⟩

theorem isComplexOfDim_pointComplex (k N : ℕ) : IsComplexOfDim k (pointComplex N) := by
  refine ⟨(Finset.powerset {(0 : Amb N)}).finite_toSet.subset fun s hs => ?_, fun s hs => ?_⟩
  · exact Finset.mem_coe.2 (Finset.mem_powerset.2 (mem_pointComplex_faces.1 hs).1)
  · exact (Finset.card_le_card (mem_pointComplex_faces.1 hs).1).trans (by simp)

/-- `UW_k(X) ≤ diam X`. -/
theorem urysohnWidth_le_ediam (k : ℕ) : urysohnWidth k X ≤ ediam (univ : Set X) := by
  have h0 : (0 : Amb 0) ∈ (pointComplex 0).space :=
    (pointComplex 0).subset_space (singleton_zero_mem_pointComplex 0)
      (Finset.mem_singleton_self 0)
  exact (urysohnWidth_le (isComplexOfDim_pointComplex k 0)
    (ContinuousMap.const X ⟨0, h0⟩)).trans (fibreWidth_const_le _)

/-! ### `UW_0 = diam` for connected spaces -/

/-- A finite complex of dimension `0` has a finite underlying space. -/
theorem space_finite_of_dim_zero {N : ℕ} {K : SimplicialComplex ℝ (Amb N)}
    (hK : IsComplexOfDim 0 K) : K.space.Finite := by
  refine hK.1.biUnion fun s hs => ?_
  obtain ⟨v, rfl⟩ := Finset.card_eq_one.1
    (le_antisymm (hK.2 s hs) (Finset.card_pos.2 (K.nonempty_of_mem_faces hs)))
  simp

/-- **`UW_0(X) = diam X` for connected `X`.** -/
theorem urysohnWidth_zero_eq_ediam [PreconnectedSpace X] :
    urysohnWidth 0 X = ediam (univ : Set X) := by
  refine le_antisymm (urysohnWidth_le_ediam 0) (le_urysohnWidth fun N K hK f => ?_)
  have := (space_finite_of_dim_zero hK).to_subtype
  exact ediam_le_fibreWidth_of_const fun x x' => f.continuous.isConst_of_preconnectedSpace x x'

end UrysohnWidth

end

end
