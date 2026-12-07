/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.AntipodalRadius

/-!
# Discrete isometric fillings on weighted graphs

A combinatorial model of Gromov's filling problem. `V` is a finite vertex set with symmetric
edge weights `w : V → V → ℝ≥0∞` (`∞` = no edge) and its shortest-path metric
`pathDist w u v = inf Σ w` over walks. A **discrete isometric filling** of the circle of length
`2π` sampled at `n` points is a boundary cycle `b : Fin n → V` with
`pathDist w (b i) (b j) = dist θᵢ θⱼ` for the equally spaced angles `θᵢ = 2π i / n`, together
with vertex masses `mass : V → ℝ≥0` (a discrete area, e.g. Voronoi areas or triangle shares).
The script `scripts/explore_genus2.py` optimizes Heron areas of such meshes; Heron areas can be
distributed to vertices, so every bound on total mass below applies to them.

## Results

* `pathDist_triangle`, `pathDist_comm`, `pathDist_self`: the path metric is an extended metric.
* `dist_add_dist_add_pi`: on the circle, `d(θ, a) + d(θ, a + π) = π`.
* `boundary_injective`, `card_ge`: the `n` boundary vertices are distinct.
* `antipodal_balls_disjoint`: for `n = 2m` and `j = i + m`, the open balls `B(bᵢ, π/2)` and
  `B(bⱼ, π/2)` are disjoint.
* `ball_subset_voronoi`: each of them lies in its own open Voronoi cell, `{x | d(bᵢ, x) <
  d(bⱼ, x)}`. The two cells and the equidistant set partition `V`.
* `boundary_mem_balls`: every **boundary** vertex lies in one of the two balls or is at distance
  exactly `π/2` from both (on the circle `d(θ, θᵢ) + d(θ, θⱼ) = π`).
* `ball_mass_add_le`, `area_ge`: the two antipodal balls carry at most the total mass, and the
  total mass is at least `n · min mass(b)`.

## A correction to the naive partition claim

The two balls do **not** in general cover `V` up to equidistant vertices: an interior vertex
can be farther than `π/2` from both (a long spike). The correct statements are the Voronoi
containment for all vertices and the exact covering for boundary vertices, proved above.
-/

open Set
open scoped ENNReal

@[expose] public section

noncomputable section

namespace DiscreteGraphFilling

variable {V : Type*}

/-! ### The path metric -/

/-- The weight of the walk `u, c₁, …, cₖ, v`. -/
def pathLen (w : V → V → ℝ≥0∞) : V → List V → V → ℝ≥0∞
  | u, [], v => w u v
  | u, c :: l, v => w u c + pathLen w c l v

/-- The shortest-path (extended) metric. -/
def pathDist (w : V → V → ℝ≥0∞) (u v : V) : ℝ≥0∞ := ⨅ l : List V, pathLen w u l v

theorem pathLen_append (w : V → V → ℝ≥0∞) (l₁ : List V) :
    ∀ (u c : V) (l₂ : List V) (v : V),
      pathLen w u (l₁ ++ c :: l₂) v = pathLen w u l₁ c + pathLen w c l₂ v := by
  induction l₁ with
  | nil => intro u c l₂ v; rfl
  | cons a l ih =>
    intro u c l₂ v
    simp only [List.cons_append, pathLen, ih, add_assoc]

theorem pathLen_reverse {w : V → V → ℝ≥0∞} (hw : ∀ u v, w u v = w v u) (l : List V) :
    ∀ u v : V, pathLen w u l v = pathLen w v l.reverse u := by
  induction l with
  | nil => intro u v; exact hw u v
  | cons c l ih =>
    intro u v
    simp only [List.reverse_cons, pathLen_append, pathLen]
    rw [ih c v, hw u c, add_comm]

theorem pathDist_le_pathLen (w : V → V → ℝ≥0∞) (u v : V) (l : List V) :
    pathDist w u v ≤ pathLen w u l v := iInf_le _ l

theorem pathDist_le (w : V → V → ℝ≥0∞) (u v : V) : pathDist w u v ≤ w u v :=
  pathDist_le_pathLen w u v []

theorem pathDist_self {w : V → V → ℝ≥0∞} (hw : ∀ v, w v v = 0) (v : V) : pathDist w v v = 0 :=
  le_antisymm ((pathDist_le w v v).trans (hw v).le) zero_le

theorem pathDist_comm {w : V → V → ℝ≥0∞} (hw : ∀ u v, w u v = w v u) (u v : V) :
    pathDist w u v = pathDist w v u := by
  have key : ∀ a b : V, pathDist w a b ≤ pathDist w b a := fun a b =>
    le_iInf fun l => by
      rw [pathLen_reverse hw l b a]
      exact pathDist_le_pathLen w a b _
  exact le_antisymm (key u v) (key v u)

theorem pathDist_triangle (w : V → V → ℝ≥0∞) (u c v : V) :
    pathDist w u v ≤ pathDist w u c + pathDist w c v := by
  calc pathDist w u v ≤ ⨅ l₁, ⨅ l₂, (pathLen w u l₁ c + pathLen w c l₂ v) :=
        le_iInf fun l₁ => le_iInf fun l₂ => by
          rw [← pathLen_append]
          exact pathDist_le_pathLen w u v _
    _ = pathDist w u c + pathDist w c v := by
        simp only [pathDist, ENNReal.iInf_add, ENNReal.add_iInf]
        exact iInf_comm

/-! ### The circle -/

/-- The boundary angle `θᵢ = 2π i / n`. -/
def angle (n : ℕ) (i : Fin n) : Circle2Pi := ((2 * Real.pi * i / n : ℝ) : Circle2Pi)

/-- On the circle of length `2π`, `d(θ, a) + d(θ, a + π) = π`. -/
theorem dist_add_dist_add_pi (θ a : Circle2Pi) :
    dist θ a + dist θ (a + (Real.pi : Circle2Pi)) = Real.pi := by
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  have hp : (2 * Real.pi) ≠ 0 := Real.two_pi_pos.ne'
  set t : ℝ := (AddCircle.equivIco (2 * Real.pi) (-Real.pi) (θ - a) : ℝ) with ht_def
  have ht : t ∈ Ico (-Real.pi) (-Real.pi + 2 * Real.pi) :=
    (AddCircle.equivIco (2 * Real.pi) (-Real.pi) (θ - a)).2
  have hcoe : ((t : ℝ) : Circle2Pi) = θ - a := by rw [ht_def]; exact AddCircle.coe_equivIco
  have hhalf : |2 * Real.pi| / 2 = Real.pi := by
    rw [abs_of_pos Real.two_pi_pos]; ring
  have hnorm : ∀ s : ℝ, |s| ≤ Real.pi → ‖(s : Circle2Pi)‖ = |s| := fun s hs =>
    (AddCircle.norm_coe_eq_abs_iff (p := 2 * Real.pi) hp).2 (by rw [hhalf]; exact hs)
  rw [dist_eq_norm, dist_eq_norm, show θ - (a + (Real.pi : Circle2Pi)) =
    (θ - a) - (Real.pi : Circle2Pi) by abel, ← hcoe, ← AddCircle.coe_sub]
  obtain ⟨h1, h2⟩ := ht
  rcases le_or_gt 0 t with h0 | h0
  · rw [hnorm t (by rw [abs_of_nonneg h0]; linarith),
      hnorm (t - Real.pi) (by rw [abs_le]; constructor <;> linarith),
      abs_of_nonneg h0, abs_of_nonpos (by linarith)]
    ring
  · have hshift : ((t - Real.pi : ℝ) : Circle2Pi) = ((t + Real.pi : ℝ) : Circle2Pi) := by
      rw [show t + Real.pi = (t - Real.pi) + 2 * Real.pi by ring, AddCircle.coe_add_period]
    rw [hshift, hnorm t (by rw [abs_of_neg h0]; linarith),
      hnorm (t + Real.pi) (by rw [abs_le]; constructor <;> linarith),
      abs_of_neg h0, abs_of_nonneg (by linarith)]
    ring

theorem angle_injective {n : ℕ} : Function.Injective (angle n) := by
  intro i j h
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  have hn : (0 : ℝ) < n := by exact_mod_cast Fin.pos i
  have hmem : ∀ k : Fin n, 2 * Real.pi * k / n ∈ Ico (0 : ℝ) (0 + 2 * Real.pi) := by
    intro k
    have hk : (k : ℝ) < n := by exact_mod_cast k.2
    refine ⟨by positivity, ?_⟩
    rw [zero_add, div_lt_iff₀ hn]
    nlinarith [Real.pi_pos]
  have h' := (AddCircle.coe_eq_coe_iff_of_mem_Ico (hmem i) (hmem j)).1 h
  have hij : (i : ℝ) = j := by
    field_simp at h'
    nlinarith [Real.pi_pos]
  exact Fin.ext (by exact_mod_cast hij)

/-- For `n = 2m` and `j = i + m`, the angle `θⱼ` is antipodal to `θᵢ`. -/
theorem angle_antipodal {m : ℕ} {i j : Fin (2 * m)} (hj : (j : ℕ) = i + m) :
    angle (2 * m) j = angle (2 * m) i + (Real.pi : Circle2Pi) := by
  have hm : (m : ℝ) ≠ 0 := by
    have : 0 < m := by have := i.2; omega
    positivity
  rw [angle, angle, ← AddCircle.coe_add, hj]
  congr 1
  push_cast
  field_simp

/-! ### Discrete isometric fillings -/

/-- A discrete isometric filling of the circle of length `2π`, sampled at `n` points. -/
structure DiscreteIsometricFilling (V : Type*) [Fintype V] (n : ℕ) where
  /-- Edge weights; `∞` means no edge. -/
  w : V → V → ℝ≥0∞
  w_symm : ∀ u v, w u v = w v u
  w_self : ∀ v, w v v = 0
  /-- The boundary cycle. -/
  b : Fin n → V
  /-- Boundary distances are circle distances. -/
  isometric : ∀ i j, pathDist w (b i) (b j) = ENNReal.ofReal (dist (angle n i) (angle n j))
  /-- Vertex masses: the discrete area. -/
  mass : V → ℝ
  mass_nonneg : ∀ v, 0 ≤ mass v

namespace DiscreteIsometricFilling

variable [Fintype V] {n : ℕ} (D : DiscreteIsometricFilling V n)

/-- The metric. -/
def d (u v : V) : ℝ≥0∞ := pathDist D.w u v

/-- The open ball `B(v, r)`. -/
def ball (v : V) (r : ℝ) : Set V := {x | D.d v x < ENNReal.ofReal r}

/-- The total mass (discrete area). -/
def area : ℝ := ∑ v, D.mass v

/-- The mass of a set of vertices. -/
def massOf (S : Set V) : ℝ := ∑ v, S.indicator D.mass v

theorem boundary_injective : Function.Injective D.b := by
  intro i j h
  have h0 := D.isometric i j
  rw [h, pathDist_self D.w_self, eq_comm, ENNReal.ofReal_eq_zero] at h0
  exact angle_injective (dist_le_zero.1 h0)

/-- **At least `n` vertices.** -/
theorem card_ge (D : DiscreteIsometricFilling V n) : n ≤ Fintype.card V := by
  simpa using Fintype.card_le_of_injective D.b D.boundary_injective

/-- **Disjoint antipodal balls.** -/
theorem antipodal_balls_disjoint {m : ℕ} (D : DiscreteIsometricFilling V (2 * m))
    {i j : Fin (2 * m)} (hj : (j : ℕ) = i + m) :
    Disjoint (D.ball (D.b i) (Real.pi / 2)) (D.ball (D.b j) (Real.pi / 2)) := by
  rw [Set.disjoint_left]
  intro x hxi hxj
  have hπ : D.d (D.b i) (D.b j) = ENNReal.ofReal Real.pi := by
    rw [d, D.isometric, angle_antipodal hj, circle2Pi_dist_add_pi]
  have htri := pathDist_triangle D.w (D.b i) x (D.b j)
  rw [pathDist_comm D.w_symm x (D.b j)] at htri
  have hlt : D.d (D.b i) (D.b j) < ENNReal.ofReal Real.pi := by
    calc D.d (D.b i) (D.b j) ≤ D.d (D.b i) x + D.d (D.b j) x := htri
      _ < ENNReal.ofReal (Real.pi / 2) + ENNReal.ofReal (Real.pi / 2) :=
          ENNReal.add_lt_add hxi hxj
      _ = ENNReal.ofReal Real.pi := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          ring_nf
  exact absurd hπ hlt.ne

/-- **Balls lie in Voronoi cells.** A vertex within `π/2` of `bᵢ` is strictly closer to `bᵢ`
than to the antipodal `bⱼ`. -/
theorem ball_subset_voronoi {m : ℕ} (D : DiscreteIsometricFilling V (2 * m))
    {i j : Fin (2 * m)} (hj : (j : ℕ) = i + m) :
    D.ball (D.b i) (Real.pi / 2) ⊆ {x | D.d (D.b i) x < D.d (D.b j) x} := by
  intro x hx
  by_contra hle
  have hle : D.d (D.b j) x ≤ D.d (D.b i) x := not_lt.1 hle
  have hπ : D.d (D.b i) (D.b j) = ENNReal.ofReal Real.pi := by
    rw [d, D.isometric, angle_antipodal hj, circle2Pi_dist_add_pi]
  have htri := pathDist_triangle D.w (D.b i) x (D.b j)
  rw [pathDist_comm D.w_symm x (D.b j)] at htri
  have hlt : D.d (D.b i) (D.b j) < ENNReal.ofReal Real.pi := by
    calc D.d (D.b i) (D.b j) ≤ D.d (D.b i) x + D.d (D.b j) x := htri
      _ ≤ D.d (D.b i) x + D.d (D.b i) x := add_le_add le_rfl hle
      _ < ENNReal.ofReal (Real.pi / 2) + ENNReal.ofReal (Real.pi / 2) :=
          ENNReal.add_lt_add hx hx
      _ = ENNReal.ofReal Real.pi := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          ring_nf
  exact absurd hπ hlt.ne

/-- **Boundary vertices are covered.** Every boundary vertex is in one of the two antipodal
balls, or at distance exactly `π/2` from both anchors. -/
theorem boundary_mem_balls {m : ℕ} (D : DiscreteIsometricFilling V (2 * m))
    {i j : Fin (2 * m)} (hj : (j : ℕ) = i + m) (k : Fin (2 * m)) :
    D.b k ∈ D.ball (D.b i) (Real.pi / 2) ∨ D.b k ∈ D.ball (D.b j) (Real.pi / 2) ∨
      (D.d (D.b i) (D.b k) = ENNReal.ofReal (Real.pi / 2) ∧
        D.d (D.b j) (D.b k) = ENNReal.ofReal (Real.pi / 2)) := by
  have hsum := dist_add_dist_add_pi (angle (2 * m) k) (angle (2 * m) i)
  rw [← angle_antipodal hj] at hsum
  have hi : D.d (D.b i) (D.b k) = ENNReal.ofReal (dist (angle (2 * m) k) (angle (2 * m) i)) := by
    rw [d, D.isometric, dist_comm]
  have hj' : D.d (D.b j) (D.b k) =
      ENNReal.ofReal (dist (angle (2 * m) k) (angle (2 * m) j)) := by
    rw [d, D.isometric, dist_comm]
  have hpos := dist_nonneg (x := angle (2 * m) k) (y := angle (2 * m) i)
  have hpos' := dist_nonneg (x := angle (2 * m) k) (y := angle (2 * m) j)
  rcases lt_trichotomy (dist (angle (2 * m) k) (angle (2 * m) i)) (Real.pi / 2) with h | h | h
  · left
    change D.d (D.b i) (D.b k) < _
    rw [hi]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 h
  · right; right
    rw [hi, hj', h]
    exact ⟨rfl, by congr 1; linarith⟩
  · right; left
    change D.d (D.b j) (D.b k) < _
    rw [hj']
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith)

/-! ### Mass bounds -/

theorem massOf_le_area_of_disjoint {S T : Set V} (h : Disjoint S T) :
    D.massOf S + D.massOf T ≤ D.area := by
  rw [massOf, massOf, area, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun v _ => ?_
  rw [show S.indicator D.mass v + T.indicator D.mass v = (S ∪ T).indicator D.mass v from
    (congrFun (indicator_union_of_disjoint h D.mass) v).symm]
  exact indicator_le_self' (fun x _ => D.mass_nonneg x) v

/-- **The two antipodal balls carry at most the total mass.** -/
theorem ball_mass_add_le {m : ℕ} (D : DiscreteIsometricFilling V (2 * m))
    {i j : Fin (2 * m)} (hj : (j : ℕ) = i + m) :
    D.massOf (D.ball (D.b i) (Real.pi / 2)) + D.massOf (D.ball (D.b j) (Real.pi / 2)) ≤
      D.area :=
  D.massOf_le_area_of_disjoint (D.antipodal_balls_disjoint hj)

/-- **Area lower bound.** The total mass is at least `n` times the least boundary mass. -/
theorem area_ge {μ : ℝ} (hμ : ∀ i, μ ≤ D.mass (D.b i)) : n * μ ≤ D.area := by
  classical
  have hsub : (Finset.univ.map ⟨D.b, D.boundary_injective⟩) ⊆ Finset.univ :=
    Finset.subset_univ _
  calc (n : ℝ) * μ = ∑ _i : Fin n, μ := by simp
    _ ≤ ∑ i : Fin n, D.mass (D.b i) := Finset.sum_le_sum fun i _ => hμ i
    _ = ∑ v ∈ Finset.univ.map ⟨D.b, D.boundary_injective⟩, D.mass v := by
        rw [Finset.sum_map]; rfl
    _ ≤ D.area := Finset.sum_le_sum_of_subset_of_nonneg hsub fun v _ _ => D.mass_nonneg v

end DiscreteIsometricFilling

end DiscreteGraphFilling
