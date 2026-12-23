/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.FinslerCutNorm
public import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# Oriented square-celled fillings of a cycle, in every genus

Cossarini (arXiv:2009.02415) proved that Gromov's conjecture for self-reverse Finsler metrics with
Holmes–Thompson area is equivalent, topology by topology, to a combinatorial statement: a
square-celled surface that fills the cycle `C_{2n}` without shortcuts has at least `n (n - 1) / 2`
squares.

`OrientedSquareFilling n` is an oriented square-celled filling of `C_{2n}`. Only the coherence of
the orientation is recorded, so the genus is arbitrary. Main results:

* `flux_le`: a constant calibration `K` in `1`-Lipschitz coordinates bounds the number of squares
  from below by its boundary flux divided by `‖K‖_{∞→1}`;
* `six_mul_sq_le_card`: every oriented square-celled filling of `C_{8m}` has at least `6 m²`
  squares. This is `3/4` of the leading term of the conjectured `4m (4m - 1) / 2`;
* `card_ge_six`: every oriented square-celled filling of `C_8` has at least `6 = 4 · 3 / 2`
  squares, the sharp conjectured value for `n = 4`, in every genus.
-/

open Finset FinslerCutNorm

@[expose] public section

noncomputable section

/-- An oriented square-celled filling of the cycle `C_{2n}` with no shortcuts.

`corner f` lists the corners of the cell `f` in cyclic order. `coherent` says that the oriented
cells induce the boundary cycle: every antisymmetric edge function sums over the cells to its sum
along `bdry 0, bdry 1, …, bdry (2n)`. `isometric` says that boundary distances in the `1`-skeleton
equal the distances along the cycle. -/
structure OrientedSquareFilling (n : ℕ) where
  V : Type
  graph : SimpleGraph V
  connected : graph.Connected
  Cell : Type
  [fintypeCell : Fintype Cell]
  corner : Cell → Fin 4 → V
  adj : ∀ f i, graph.Adj (corner f i) (corner f (i + 1))
  bdry : ℕ → V
  periodic : ∀ k, bdry (k + 2 * n) = bdry k
  coherent : ∀ g : V → V → ℝ, (∀ p q, g q p = -g p q) →
    ∑ f, (g (corner f 0) (corner f 1) + g (corner f 1) (corner f 2) +
      g (corner f 2) (corner f 3) + g (corner f 3) (corner f 0)) =
      ∑ k ∈ range (2 * n), g (bdry k) (bdry (k + 1))
  isometric : ∀ j d, d ≤ n → graph.dist (bdry j) (bdry (j + d)) = d

attribute [instance] OrientedSquareFilling.fintypeCell

namespace OrientedSquareFilling

variable {n : ℕ} (F : OrientedSquareFilling n)

/-- Distance to a fixed vertex changes by at most `1` along an edge. -/
theorem abs_dist_sub_le {u v : F.V} (h : F.graph.Adj u v) (p : F.V) :
    |(F.graph.dist u p : ℝ) - F.graph.dist v p| ≤ 1 := by
  have h1 : F.graph.dist u v = 1 := SimpleGraph.dist_eq_one_iff_adj.2 h
  have a := F.connected.dist_triangle (u := u) (v := v) (w := p)
  have b := F.connected.dist_triangle (u := v) (v := u) (w := p)
  rw [SimpleGraph.dist_comm (u := v) (v := u), h1] at b
  rw [h1] at a
  have a' : (F.graph.dist u p : ℝ) ≤ 1 + F.graph.dist v p := by exact_mod_cast a
  have b' : (F.graph.dist v p : ℝ) ≤ 1 + F.graph.dist u p := by exact_mod_cast b
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- **Calibration bound.** For a constant form `K` in coordinates `x` that change by at most `1`
along edges, the boundary flux of the primitive is at most `‖K‖_{∞→1}` times the number of
squares. -/
theorem flux_le {ι : Type*} [Fintype ι] {K : ι → ι → ℝ} {C : ℝ} (hK : ∀ i j, K j i = -K i j)
    (hC : CutNormLE K C) (x : F.V → ι → ℝ)
    (hx : ∀ u v, F.graph.Adj u v → ∀ i, |x u i - x v i| ≤ 1) :
    ∑ k ∈ range (2 * n), primitive K (x (F.bdry k)) (x (F.bdry (k + 1))) ≤
      C * Fintype.card F.Cell := by
  rw [← F.coherent (fun p q => primitive K (x p) (x q)) fun p q => primitive_antisymm hK _ _]
  calc _ ≤ ∑ _f : F.Cell, C := sum_le_sum fun f _ =>
        square_flux_le hK hC (hx _ _ (F.adj f 0)) (hx _ _ (F.adj f 1)) (hx _ _ (F.adj f 2))
          (hx _ _ (F.adj f 3))
    _ = C * Fintype.card F.Cell := by
        rw [sum_const, card_univ, nsmul_eq_mul, mul_comm]

/-! ### Four anchors -/

/-- The signed four-cycle `x₀x₁ + x₁x₂ + x₂x₃ + x₀x₃`. -/
def fourK : Fin 4 → Fin 4 → ℝ :=
  ![![0, 1, 0, 1], ![-1, 0, 1, 0], ![0, -1, 0, 1], ![-1, 0, -1, 0]]

theorem fourK_antisymm (i j : Fin 4) : fourK j i = -fourK i j := by
  fin_cases i <;> fin_cases j <;> simp [fourK]

/-- The cut norm of the signed four-cycle is `4`. -/
theorem fourK_cutNorm : CutNormLE fourK 4 := by
  intro p r hp hr
  simp only [bil, Fin.sum_univ_four, fourK, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  rcases hp 0 with a | a <;> rcases hp 1 with b | b <;> rcases hp 2 with c | c <;>
    rcases hp 3 with d | d <;> rcases hr 0 with e | e <;> rcases hr 1 with f | f <;>
    rcases hr 2 with g | g <;> rcases hr 3 with h | h <;>
    · rw [a, b, c, d, e, f, g, h]; norm_num

/-! ### The boundary flux of four equally spaced anchors -/

theorem dist_bdry_of_le {j k : ℕ} (h : j ≤ k) (h2 : k ≤ j + n) :
    (F.graph.dist (F.bdry k) (F.bdry j) : ℝ) = k - j := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [SimpleGraph.dist_comm, F.isometric j d (by omega)]
  push_cast; ring

theorem dist_bdry_of_ge {j k : ℕ} (h : k ≤ j) (h2 : j ≤ k + n) :
    (F.graph.dist (F.bdry k) (F.bdry j) : ℝ) = j - k := by
  rw [SimpleGraph.dist_comm]; exact F.dist_bdry_of_le h h2

theorem dist_bdry_wrap {j k : ℕ} (h : j + n ≤ k) (h2 : k ≤ j + 2 * n) :
    (F.graph.dist (F.bdry k) (F.bdry j) : ℝ) = j + 2 * n - k := by
  rw [← F.periodic j, F.dist_bdry_of_ge h2 (by omega)]
  push_cast; ring

/-- Coordinates: distances to the boundary vertices `0, m, 2m, 3m`. -/
def coord {m : ℕ} (F : OrientedSquareFilling (4 * m)) (v : F.V) (i : Fin 4) : ℝ :=
  F.graph.dist v (F.bdry (m * i.val))

/-- On the arc from `mq` to `m(q+1)` the coordinate `i` is affine. -/
theorem coord_bdry {m : ℕ} (F : OrientedSquareFilling (4 * m)) (i : Fin 4) {q t : ℕ}
    (hq : q < 8) (ht : t ≤ m) :
    coord F (F.bdry (m * q + t)) i =
      if q < i.val then (m : ℝ) * (i.val - q) - t
      else if q < i.val + 4 then (m : ℝ) * (q - i.val) + t
      else (m : ℝ) * (8 + i.val - q) - t := by
  have hi := i.isLt
  unfold coord
  split_ifs with h1 h2
  · have e : m * q + m ≤ m * i.val := by
      calc m * q + m = m * (q + 1) := by ring
        _ ≤ m * i.val := Nat.mul_le_mul_left m h1
    have e2 : m * i.val ≤ m * q + 4 * m := by
      calc m * i.val ≤ m * (q + 4) := Nat.mul_le_mul_left m (by omega)
        _ = m * q + 4 * m := by ring
    rw [F.dist_bdry_of_ge (by omega) (by omega)]
    push_cast; ring
  · push Not at h1
    have e : m * i.val ≤ m * q := Nat.mul_le_mul_left m h1
    have e2 : m * q + m ≤ m * i.val + 4 * m := by
      calc m * q + m = m * (q + 1) := by ring
        _ ≤ m * (i.val + 4) := Nat.mul_le_mul_left m (by omega)
        _ = m * i.val + 4 * m := by ring
    rw [F.dist_bdry_of_le (by omega) (by omega)]
    push_cast; ring
  · push Not at h2
    have e : m * i.val + 4 * m ≤ m * q := by
      calc m * i.val + 4 * m = m * (i.val + 4) := by ring
        _ ≤ m * q := Nat.mul_le_mul_left m h2
    have e2 : m * q + m ≤ m * i.val + 8 * m := by
      calc m * q + m = m * (q + 1) := by ring
        _ ≤ m * (i.val + 8) := Nat.mul_le_mul_left m (by omega)
        _ = m * i.val + 8 * m := by ring
    rw [F.dist_bdry_wrap (by omega) (by omega)]
    push_cast; ring

/-- Flux density of the four-anchor primitive on the eight boundary arcs. -/
def arcFlux : ℕ → ℝ
  | 0 => -1 | 1 => -1 | 2 => -1 | 3 => 3 | 4 => 7 | 5 => 7 | 6 => 7 | _ => 3

theorem primitive_arc {m : ℕ} (F : OrientedSquareFilling (4 * m)) {q t : ℕ} (hq : q < 8)
    (ht : t < m) :
    primitive fourK (coord F (F.bdry (m * q + t))) (coord F (F.bdry (m * q + t + 1))) =
      arcFlux q * m := by
  have h0 := fun i => coord_bdry F i hq ht.le
  have h1 := fun i => coord_bdry F i hq (t := t + 1) ht
  simp only [← add_assoc] at h1
  simp only [primitive, bil, Fin.sum_univ_four, h0, h1, fourK, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  interval_cases q <;> norm_num [arcFlux] <;> ring

theorem sum_range_mul_eq (g : ℕ → ℝ) (m Q : ℕ) :
    ∑ k ∈ range (m * Q), g k = ∑ q ∈ range Q, ∑ t ∈ range m, g (m * q + t) := by
  induction Q with
  | zero => simp
  | succ Q ih => rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ]

/-- The four-anchor boundary flux of `C_{8m}` is `24 m²`. -/
theorem four_anchor_flux {m : ℕ} (F : OrientedSquareFilling (4 * m)) :
    ∑ k ∈ range (2 * (4 * m)), primitive fourK (coord F (F.bdry k)) (coord F (F.bdry (k + 1))) =
      24 * (m : ℝ) ^ 2 := by
  rw [show 2 * (4 * m) = m * 8 by ring, sum_range_mul_eq]
  have h : ∀ q ∈ range 8, ∑ t ∈ range m, primitive fourK (coord F (F.bdry (m * q + t)))
      (coord F (F.bdry (m * q + t + 1))) = arcFlux q * (m : ℝ) ^ 2 := by
    intro q hq
    rw [sum_congr rfl fun t ht => primitive_arc F (mem_range.1 hq) (mem_range.1 ht), sum_const,
      card_range, nsmul_eq_mul]
    ring
  rw [sum_congr rfl h, ← sum_mul]
  congr 1
  simp only [sum_range_succ, sum_range_zero, arcFlux]
  norm_num

/-- **Every oriented square-celled filling of `C_{8m}`, of any genus, has at least `6 m²`
squares.** The conjectured minimum is `2m (4m - 1) = 8 m² - 2m`. -/
theorem six_mul_sq_le_card {m : ℕ} (F : OrientedSquareFilling (4 * m)) :
    6 * m ^ 2 ≤ Fintype.card F.Cell := by
  have h := F.flux_le fourK_antisymm fourK_cutNorm (coord F)
    (fun u v huv i => F.abs_dist_sub_le huv _)
  rw [four_anchor_flux] at h
  have : (6 * m ^ 2 : ℝ) ≤ Fintype.card F.Cell := by linarith
  exact_mod_cast this

/-- **The discrete filling area conjecture for `C_8`, in every genus**: at least
`6 = 4 · 3 / 2` squares. -/
theorem card_ge_six (F : OrientedSquareFilling 4) : 6 ≤ Fintype.card F.Cell :=
  six_mul_sq_le_card (m := 1) F

end OrientedSquareFilling

end

end
