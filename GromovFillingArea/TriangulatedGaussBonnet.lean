/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Combinatorics.Enumerative.DoubleCounting
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Geometry.Euclidean.Triangle

/-!
# Gauss-Bonnet for triangulated surfaces with boundary

A triangulated surface is a finite set of triangles in which every edge lies in at most two
triangles and every boundary vertex lies on exactly two boundary edges (`Triangulation`). Give each
corner of each triangle any real number as its angle. Then (`gaussBonnet`)

  sum over triangles of (angle sum - π) + sum over vertices of the curvature = 2 π χ,

where the curvature of a vertex with total angle `Θ` is `2 π - Θ` inside and `π - Θ` on the
boundary. The proof counts edges in two ways. For flat triangles the first sum vanishes
(`gaussBonnet_flat`).
-/

@[expose] public section

open Finset Real

namespace GromovFillingArea.Triangulated

variable {V : Type*} [DecidableEq V]

/-- The edges of a set of triangles. -/
def edgesOf (F : Finset (Finset V)) : Finset (Finset V) := F.biUnion (powersetCard 2)

/-- The boundary edges: those in exactly one triangle. -/
def bdryOf (F : Finset (Finset V)) : Finset (Finset V) :=
  (edgesOf F).filter fun e => (F.filter (e ⊆ ·)).card = 1

/-- A triangulated compact surface, possibly with boundary. Triangles are three-element sets of
vertices. (Vertices where several sheets touch are not excluded; the theorems do not need it.) -/
structure Triangulation (V : Type*) [DecidableEq V] where
  /-- The triangles. -/
  faces : Finset (Finset V)
  card_face : ∀ f ∈ faces, f.card = 3
  card_edge : ∀ e ∈ edgesOf faces, (faces.filter (e ⊆ ·)).card ≤ 2
  card_bdry : ∀ v ∈ (bdryOf faces).biUnion id, ((bdryOf faces).filter (v ∈ ·)).card = 2

namespace Triangulation

variable (K : Triangulation V)

/-- The edges. -/
def edges : Finset (Finset V) := edgesOf K.faces

/-- The vertices. -/
def verts : Finset V := K.faces.biUnion id

/-- The vertices on the boundary. -/
def bdryVerts : Finset V := (bdryOf K.faces).biUnion id

/-- The Euler characteristic. -/
def euler : ℤ := K.verts.card - K.edges.card + K.faces.card

theorem card_of_mem_edges {e : Finset V} (he : e ∈ K.edges) : e.card = 2 := by
  obtain ⟨f, -, hf⟩ := mem_biUnion.1 he
  exact (mem_powersetCard.1 hf).2

theorem bdryVerts_subset : K.bdryVerts ⊆ K.verts := by
  intro v hv
  obtain ⟨e, he, hve⟩ := mem_biUnion.1 hv
  obtain ⟨f, hf, hef⟩ := mem_biUnion.1 (mem_filter.1 he).1
  exact mem_biUnion.2 ⟨f, hf, (mem_powersetCard.1 hef).1 hve⟩

/-- Counting pairs of a triangle and one of its edges. -/
theorem three_mul_card_faces :
    3 * K.faces.card + (bdryOf K.faces).card = 2 * K.edges.card := by
  have h1 := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := K.edges) (t := K.faces)
    (fun e f => e ⊆ f)
  have h2 : ∑ f ∈ K.faces, (K.edges.bipartiteBelow (fun e f => e ⊆ f) f).card =
      3 * K.faces.card := by
    rw [sum_congr rfl (g := fun _ => 3) fun f hf => ?_, sum_const, smul_eq_mul, mul_comm]
    have : K.edges.bipartiteBelow (fun e f => e ⊆ f) f = powersetCard 2 f := by
      ext e
      rw [mem_bipartiteBelow, mem_powersetCard]
      exact ⟨fun h => ⟨h.2, K.card_of_mem_edges h.1⟩,
        fun h => ⟨mem_biUnion.2 ⟨f, hf, mem_powersetCard.2 h⟩, h.1⟩⟩
    rw [this, card_powersetCard, K.card_face f hf]; rfl
  have h3 : ∑ e ∈ K.edges, ((K.faces.filter (e ⊆ ·)).card +
      if (K.faces.filter (e ⊆ ·)).card = 1 then 1 else 0) = 2 * K.edges.card := by
    rw [sum_congr rfl (g := fun _ => 2) fun e he => ?_, sum_const, smul_eq_mul, mul_comm]
    have hle := K.card_edge e he
    obtain ⟨f, hf, hef⟩ := mem_biUnion.1 he
    have hpos : 0 < (K.faces.filter (e ⊆ ·)).card :=
      card_pos.2 ⟨f, mem_filter.2 ⟨hf, (mem_powersetCard.1 hef).1⟩⟩
    split_ifs <;> omega
  rw [sum_add_distrib, ← card_filter] at h3
  rw [← h2, ← h1]
  exact h3

/-- The boundary has as many vertices as edges. -/
theorem card_bdryVerts : K.bdryVerts.card = (bdryOf K.faces).card := by
  have h1 := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := K.bdryVerts)
    (t := bdryOf K.faces) (fun v e => v ∈ e)
  have h2 : ∑ v ∈ K.bdryVerts, ((bdryOf K.faces).bipartiteAbove (fun v e => v ∈ e) v).card =
      K.bdryVerts.card * 2 :=
    (sum_congr rfl fun v hv => K.card_bdry v hv).trans (by rw [sum_const, smul_eq_mul]; rfl)
  have h3 : ∑ e ∈ bdryOf K.faces, (K.bdryVerts.bipartiteBelow (fun v e => v ∈ e) e).card =
      (bdryOf K.faces).card * 2 := by
    rw [sum_congr rfl (g := fun _ => 2) fun e he => ?_, sum_const, smul_eq_mul]
    have : K.bdryVerts.bipartiteBelow (fun v e => v ∈ e) e = e := by
      ext v
      rw [mem_bipartiteBelow]
      exact ⟨fun h => h.2, fun h => ⟨mem_biUnion.2 ⟨e, he, h⟩, h⟩⟩
    rw [this, K.card_of_mem_edges (mem_filter.1 he).1]
  omega

/-- The total angle at a vertex. -/
def totalAngle (ang : Finset V → V → ℝ) (v : V) : ℝ := ∑ f ∈ K.faces.filter (v ∈ ·), ang f v

/-- The curvature at a vertex: `2 π` minus the total angle, on the boundary `π` minus it. -/
noncomputable def curv (ang : Finset V → V → ℝ) (v : V) : ℝ :=
  (if v ∈ K.bdryVerts then π else 2 * π) - K.totalAngle ang v

/-- The angle excess of a triangle. -/
noncomputable def excess (ang : Finset V → V → ℝ) (f : Finset V) : ℝ := ∑ v ∈ f, ang f v - π

/-- **Gauss-Bonnet for triangulated surfaces with boundary.** -/
theorem gaussBonnet (ang : Finset V → V → ℝ) :
    ∑ f ∈ K.faces, excess ang f + ∑ v ∈ K.verts, K.curv ang v = 2 * π * K.euler := by
  have h1 : ∑ v ∈ K.verts, K.totalAngle ang v = ∑ f ∈ K.faces, ∑ v ∈ f, ang f v := by
    refine sum_comm' fun v f => ?_
    rw [mem_filter]
    exact ⟨fun h => ⟨h.2.2, h.2.1⟩, fun h => ⟨mem_biUnion.2 ⟨f, h.2, h.1⟩, h.2, h.1⟩⟩
  have h2 : ∑ v ∈ K.verts, (if v ∈ K.bdryVerts then π else 2 * π) =
      2 * π * K.verts.card - π * K.bdryVerts.card := by
    have e : ∀ v, (if v ∈ K.bdryVerts then π else 2 * π) =
        2 * π - if v ∈ K.bdryVerts then π else 0 := fun v => by split_ifs <;> ring
    rw [sum_congr rfl fun v _ => e v, sum_sub_distrib, sum_ite_mem,
      inter_eq_right.2 K.bdryVerts_subset, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
    ring
  have h3 : (3 * K.faces.card + K.bdryVerts.card : ℝ) = 2 * K.edges.card := by
    rw [K.card_bdryVerts]; exact_mod_cast K.three_mul_card_faces
  simp only [excess, curv, sum_sub_distrib, h1, h2, sum_const, nsmul_eq_mul, euler]
  push_cast
  linear_combination (-π) * h3

/-- Gauss-Bonnet for flat triangles: all curvature sits at the vertices. -/
theorem gaussBonnet_flat (ang : Finset V → V → ℝ) (hflat : ∀ f ∈ K.faces, ∑ v ∈ f, ang f v = π) :
    ∑ v ∈ K.verts, K.curv ang v = 2 * π * K.euler := by
  have h0 : ∑ f ∈ K.faces, excess ang f = 0 :=
    sum_eq_zero fun f hf => by simp [excess, hflat f hf]
  linarith [K.gaussBonnet ang]

/-- The angles of a triangle in a Euclidean space, as needed in `gaussBonnet_flat`. -/
theorem sum_angle_flat {E P : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MetricSpace P]
    [NormedAddTorsor E P] {a b c : V} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) (x : V → P)
    (h : x b ≠ x a) {ang : V → ℝ} (ha : ang a = EuclideanGeometry.angle (x b) (x a) (x c))
    (hb : ang b = EuclideanGeometry.angle (x a) (x b) (x c))
    (hc : ang c = EuclideanGeometry.angle (x b) (x c) (x a)) :
    ∑ v ∈ ({a, b, c} : Finset V), ang v = π := by
  rw [sum_insert (by simp [hab, hca.symm]), sum_pair hbc, ha, hb, hc]
  have := EuclideanGeometry.angle_add_angle_add_angle_eq_pi (x c) h
  rw [EuclideanGeometry.angle_comm (x c) (x a) (x b)] at this
  linarith

/-- **The area bound.** If no interior vertex has total angle below `2 π` and no boundary vertex
total angle below `π`, the total excess is at least `2 π χ`. -/
theorem two_pi_euler_le (ang : Finset V → V → ℝ) (h : ∀ v ∈ K.verts, K.curv ang v ≤ 0) :
    2 * π * K.euler ≤ ∑ f ∈ K.faces, excess ang f := by
  rw [← K.gaussBonnet ang]
  linarith [sum_nonpos h]

end Triangulation

end GromovFillingArea.Triangulated
