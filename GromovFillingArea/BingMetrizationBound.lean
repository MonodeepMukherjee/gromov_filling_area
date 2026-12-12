/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Bing metrization: discrete layers, star refinement, and disjoint packing

Ingredients of Bing's metrization theorem, phrased for use on fillings.

* `Bing.IsDiscreteLayer` – a family of sets that is pairwise `ε`-separated.
* `Bing.star x G` – the star `St(x, G) = ⋃ {U ∈ G | x ∈ U}`, and its symmetry.
* `Bing.chainDist` – the Frink/Bing chain pseudometric of a sequence of covers `G n`:
  the infimum over finite chains of the sum of step weights, where a step `x → y`
  costs `(1/2)^n` whenever `y ∈ St(x, G n)`. We prove it is a pseudometric
  (`chainDist_self`, `chainDist_comm`, `chainDist_triangle`) and the dyadic bound
  `chainDist_le_of_mem_star`.
* `Bing.sum_measure_le_of_disjoint` – the disjoint layer packing lemma.
* `Bing.card_mul_le_measure` – boundary packing: if the boundary embeds with no
  shortcuts (`dist a b ≤ dist (ι a) (ι b)`), boundary points that are `2r`-separated
  give disjoint interior `r`-balls, so `N · c ≤ Area(M)` when each such ball has
  area at least `c`.

The packing bound is a lower bound in terms of the Bing scale parameters only; it does
not by itself give `2π` for the round circle (which needs the area of a ball in an
arbitrary filling, i.e. the full conjecture).
-/

open MeasureTheory

@[expose] public section

noncomputable section

namespace Bing

variable {X : Type*}

/-! ## Discrete layers -/

/-- A layer of a σ-discrete family: members are pairwise `ε`-separated, `ε > 0`. -/
def IsDiscreteLayer [PseudoMetricSpace X] {ι : Type*} (B : ι → Set X) (ε : ℝ) : Prop :=
  0 < ε ∧ ∀ i j, i ≠ j → ∀ x ∈ B i, ∀ y ∈ B j, ε ≤ dist x y

/-- Members of a discrete layer are pairwise disjoint. -/
lemma IsDiscreteLayer.pairwise_disjoint [PseudoMetricSpace X] {ι : Type*} {B : ι → Set X}
    {ε : ℝ} (h : IsDiscreteLayer B ε) : Pairwise (Function.onFun Disjoint B) := by
  intro i j hij
  rw [Function.onFun, Set.disjoint_left]
  intro x hxi hxj
  have := h.2 i j hij x hxi x hxj
  rw [dist_self] at this
  linarith [h.1]

/-! ## Stars -/

/-- The star `St(x, G)` of a point in a family of sets. -/
def star (x : X) (G : Set (Set X)) : Set X := ⋃₀ {U ∈ G | x ∈ U}

lemma mem_star {x y : X} {G : Set (Set X)} :
    y ∈ star x G ↔ ∃ U ∈ G, x ∈ U ∧ y ∈ U := by
  simp only [star, Set.mem_sUnion, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨U, ⟨hU, hx⟩, hy⟩; exact ⟨U, hU, hx, hy⟩
  · rintro ⟨U, hU, hx, hy⟩; exact ⟨U, ⟨hU, hx⟩, hy⟩

lemma mem_star_comm {x y : X} {G : Set (Set X)} : y ∈ star x G ↔ x ∈ star y G := by
  rw [mem_star, mem_star]
  exact exists_congr fun U => and_congr_right fun _ => And.comm

/-- `G` star-refines `H`: every star of `G` lies in a member of `H`. -/
def StarRefines (G H : Set (Set X)) : Prop := ∀ x, ∃ U ∈ H, star x G ⊆ U

/-! ## The chain pseudometric -/

variable (G : ℕ → Set (Set X))

/-- Cost of the scale-`n` step `x → y`: `(1/2)^n` if `y ∈ St(x, G n)`, else `1`. -/
def stepCost (x y : X) (n : ℕ) : ℝ := by
  classical exact if y ∈ star x (G n) then (1 / 2 : ℝ) ^ n else 1

lemma stepCost_nonneg (x y : X) (n : ℕ) : 0 ≤ stepCost G x y n := by
  unfold stepCost; split_ifs <;> positivity

lemma stepCost_comm (x y : X) (n : ℕ) : stepCost G x y n = stepCost G y x n := by
  unfold stepCost; rw [mem_star_comm]

/-- One-step weight: the best scale at which `y` is in a star of `x`. -/
def weight (x y : X) : ℝ := ⨅ n, stepCost G x y n

lemma weight_nonneg (x y : X) : 0 ≤ weight G x y :=
  le_ciInf fun n => stepCost_nonneg G x y n

lemma weight_le (x y : X) (n : ℕ) : weight G x y ≤ stepCost G x y n :=
  ciInf_le ⟨0, by rintro _ ⟨m, rfl⟩; exact stepCost_nonneg G x y m⟩ n

lemma weight_comm (x y : X) : weight G x y = weight G y x := by
  unfold weight; simp_rw [stepCost_comm G x y]

/-- Cost of the chain `x → l₁ → ⋯ → lₖ → y`. -/
def chainCost : X → List X → X → ℝ
  | x, [], y => weight G x y
  | x, z :: l, y => weight G x z + chainCost z l y

lemma chainCost_nonneg : ∀ (x : X) (l : List X) (y : X), 0 ≤ chainCost G x l y
  | x, [], y => weight_nonneg G x y
  | x, z :: l, y => add_nonneg (weight_nonneg G x z) (chainCost_nonneg z l y)

lemma chainCost_append : ∀ (x : X) (l₁ : List X) (y : X) (l₂ : List X) (z : X),
    chainCost G x (l₁ ++ y :: l₂) z = chainCost G x l₁ y + chainCost G y l₂ z
  | x, [], y, l₂, z => rfl
  | x, w :: l₁, y, l₂, z => by
    simp only [List.cons_append, chainCost, chainCost_append w l₁ y l₂ z, add_assoc]

lemma chainCost_reverse : ∀ (x : X) (l : List X) (y : X),
    chainCost G y l.reverse x = chainCost G x l y
  | x, [], y => weight_comm G y x
  | x, z :: l, y => by
    rw [List.reverse_cons, chainCost_append, chainCost_reverse z l y, chainCost,
      chainCost, weight_comm G z x, add_comm]

/-- The Bing/Frink chain pseudometric. -/
def chainDist (x y : X) : ℝ := ⨅ l : List X, chainCost G x l y

lemma chainDist_nonneg (x y : X) : 0 ≤ chainDist G x y :=
  le_ciInf fun l => chainCost_nonneg G x l y

lemma chainDist_le (x : X) (l : List X) (y : X) : chainDist G x y ≤ chainCost G x l y :=
  ciInf_le ⟨0, by rintro _ ⟨m, rfl⟩; exact chainCost_nonneg G x m y⟩ l

lemma chainDist_le_weight (x y : X) : chainDist G x y ≤ weight G x y :=
  chainDist_le G x [] y

/-- Dyadic bound: `y ∈ St(x, G n)` forces `d_Bing(x, y) ≤ 2⁻ⁿ`. -/
theorem chainDist_le_of_mem_star {x y : X} {n : ℕ} (h : y ∈ star x (G n)) :
    chainDist G x y ≤ (1 / 2 : ℝ) ^ n := by
  have := (chainDist_le_weight G x y).trans (weight_le G x y n)
  simpa [stepCost, h] using this

theorem chainDist_comm (x y : X) : chainDist G x y = chainDist G y x := by
  apply le_antisymm
  · exact le_ciInf fun l => by
      rw [← chainCost_reverse]; exact chainDist_le G x l.reverse y
  · exact le_ciInf fun l => by
      rw [← chainCost_reverse]; exact chainDist_le G y l.reverse x

theorem chainDist_triangle (x y z : X) :
    chainDist G x z ≤ chainDist G x y + chainDist G y z := by
  have h : ∀ l₁ l₂ : List X,
      chainDist G x z ≤ chainCost G x l₁ y + chainCost G y l₂ z :=
    fun l₁ l₂ => by rw [← chainCost_append]; exact chainDist_le G x _ z
  have h' : ∀ l₁ : List X, chainDist G x z - chainCost G x l₁ y ≤ chainDist G y z :=
    fun l₁ => le_ciInf fun l₂ => by linarith [h l₁ l₂]
  have h'' : chainDist G x z - chainDist G y z ≤ chainDist G x y :=
    le_ciInf fun l₁ => by linarith [h' l₁]
  linarith

/-- If every `G n` covers `X`, then `d_Bing(x, x) = 0`. -/
theorem chainDist_self (hG : ∀ n x, ∃ U ∈ G n, x ∈ U) (x : X) : chainDist G x x = 0 := by
  apply le_antisymm _ (chainDist_nonneg G x x)
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
  obtain ⟨U, hU, hx⟩ := hG n x
  have := chainDist_le_of_mem_star G (mem_star.2 ⟨U, hU, hx, hx⟩)
  linarith

/-- The Bing chain distance as a pseudometric space structure. -/
@[instance_reducible]
def toPseudoMetric (hG : ∀ n x, ∃ U ∈ G n, x ∈ U) : PseudoMetricSpace X where
  dist := chainDist G
  dist_self := chainDist_self G hG
  dist_comm := chainDist_comm G
  dist_triangle := chainDist_triangle G

/-! ## Disjoint layer packing -/

/-- Disjoint layer packing: a finite disjoint measurable layer has total area
at most the area of the whole space. -/
theorem sum_measure_le_of_disjoint [MeasurableSpace X] (μ : Measure X) {ι : Type*}
    (s : Finset ι) (B : ι → Set X) (hB : ∀ i ∈ s, MeasurableSet (B i))
    (hd : Set.PairwiseDisjoint (↑s) B) : ∑ i ∈ s, μ (B i) ≤ μ Set.univ := by
  rw [← measure_biUnion_finset hd hB]
  exact measure_mono (Set.subset_univ _)

/-- Separated centres give disjoint balls. -/
lemma ball_disjoint [PseudoMetricSpace X] {p q : X} {r : ℝ} (h : 2 * r ≤ dist p q) :
    Disjoint (Metric.ball p r) (Metric.ball q r) := by
  rw [Set.disjoint_left]
  intro z hp hq
  rw [Metric.mem_ball] at hp hq
  linarith [dist_triangle_left p q z]

/-- Boundary packing on a filling: if the boundary `S` maps into `M` with no shortcuts
and the points `p i` (`i ∈ s`) of `S` are pairwise `2r`-separated, the interior
`r`-balls around their images are disjoint, so `#s · c ≤ Area(M)` whenever each such
ball has area at least `c`. -/
theorem card_mul_le_measure {S M : Type*} [PseudoMetricSpace S] [PseudoMetricSpace M]
    [MeasurableSpace M] [OpensMeasurableSpace M] (μ : Measure M) (ι : S → M)
    (hι : ∀ a b, dist a b ≤ dist (ι a) (ι b)) {κ : Type*} (s : Finset κ) (p : κ → S)
    {r : ℝ} (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 2 * r ≤ dist (p i) (p j))
    {c : ENNReal} (hc : ∀ i ∈ s, c ≤ μ (Metric.ball (ι (p i)) r)) :
    s.card * c ≤ μ Set.univ := by
  calc (s.card : ENNReal) * c = ∑ _i ∈ s, c := by simp
    _ ≤ ∑ i ∈ s, μ (Metric.ball (ι (p i)) r) := Finset.sum_le_sum hc
    _ ≤ μ Set.univ := by
      refine sum_measure_le_of_disjoint μ s _ (fun _ _ => Metric.isOpen_ball.measurableSet) ?_
      intro i hi j hj hij
      exact ball_disjoint ((hsep i hi j hj hij).trans (hι _ _))

end Bing

end
