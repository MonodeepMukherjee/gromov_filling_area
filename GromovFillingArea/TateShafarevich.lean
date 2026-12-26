/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import Mathlib.Algebra.Group.MinimalAxioms
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FinCases

/-!
# A Tate–Shafarevich group for fillings: the algebra

The Tate–Shafarevich group collects classes that are trivial at every place but not globally.
For a filling `M` of genus `g` the analogue used in `visualizations/tate_shafarevich` is
`ker (H¹(M; ℝ) → H¹(∂M; ℝ) × ∏ H¹(Uᵢ; ℝ))` for a cover by discs `Uᵢ`. It is `ℝ^(2g)`, written
here as `Sha g = Fin g → ℝ × ℝ` in a symplectic basis. This identification is not formalised.

* `subsingleton_sha_iff`: `Sha g` is trivial exactly for `g = 0`.
* `pairing_self`, `eq_zero_of_pairing_eq_zero`: the intersection pairing is alternating and
  nondegenerate, like the Cassels–Tate pairing modulo divisible elements.
* `twisted_bound`: closed `1`-forms of norm at most `1` on a piecewise flat surface, with
  `∫ α ∧ β = base + pairing a b`, give `base + pairing a b ≤ area`. The integral identity
  (Stokes and Riemann's bilinear relation) is a hypothesis.
* `abs_pairing_le`: short handles make the pairing small, so the gain has no universal
  positive lower bound of this kind.
* `prod_commutator_eq_one`: the boundary word `∏ ⁅aᵢ, bᵢ⁆` is trivial in every abelian group.
* `boundaryWord_not_square`: for `g ≥ 1` it is not a square in the free group. The witness is a
  Heisenberg group of order `64`. So "the boundary loop is a square in `π₁`" fails for every
  oriented surface of positive genus, while "is a product of squares" always holds.
-/

open scoped commutatorElement

@[expose] public section

namespace GromovFillingArea.TateShafarevich

/-! ### The group and its pairing -/

/-- Periods of locally exact forms in a symplectic basis. -/
abbrev Sha (g : ℕ) : Type := Fin g → ℝ × ℝ

theorem subsingleton_sha_iff (g : ℕ) : Subsingleton (Sha g) ↔ g = 0 := by
  constructor
  · intro h
    by_contra hg
    have h1 := congrFun (h.elim (fun _ => (0, 0)) (fun _ => (1, 0))) ⟨0, Nat.pos_of_ne_zero hg⟩
    simp at h1
  · rintro rfl
    infer_instance

/-- The intersection pairing `∑ (aᵢ bᵢ' - aᵢ' bᵢ)`. -/
def pairing {g : ℕ} (a b : Sha g) : ℝ := ∑ i, ((a i).1 * (b i).2 - (a i).2 * (b i).1)

theorem pairing_self {g : ℕ} (a : Sha g) : pairing a a = 0 :=
  Finset.sum_eq_zero fun i _ => by ring

theorem pairing_swap {g : ℕ} (a b : Sha g) : pairing a b = -pairing b a := by
  unfold pairing
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem eq_zero_of_pairing_eq_zero {g : ℕ} (a : Sha g) (h : ∀ b, pairing a b = 0) : a = 0 := by
  have h1 := h fun i => (-(a i).2, (a i).1)
  have h2 : ∑ i, ((a i).1 ^ 2 + (a i).2 ^ 2) = 0 := by
    rw [← h1]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ => by positivity] at h2
  funext i
  have h3 := h2 i (Finset.mem_univ i)
  refine Prod.ext ?_ ?_
  · exact pow_eq_zero_iff two_ne_zero |>.1 (by nlinarith [sq_nonneg (a i).1, sq_nonneg (a i).2])
  · exact pow_eq_zero_iff two_ne_zero |>.1 (by nlinarith [sq_nonneg (a i).1, sq_nonneg (a i).2])

/-- Periods bounded by the lengths `ε i`, `L i` of a symplectic basis bound the pairing. -/
theorem abs_pairing_le {g : ℕ} (a b : Sha g) (ε L : Fin g → ℝ)
    (ha : ∀ i, |(a i).1| ≤ ε i) (ha' : ∀ i, |(a i).2| ≤ L i)
    (hb : ∀ i, |(b i).1| ≤ ε i) (hb' : ∀ i, |(b i).2| ≤ L i) :
    |pairing a b| ≤ 2 * ∑ i, ε i * L i := by
  unfold pairing
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul]
  have h1 := mul_le_mul (ha i) (hb' i) (abs_nonneg _) ((abs_nonneg _).trans (ha i))
  have h2 := mul_le_mul (ha' i) (hb i) (abs_nonneg _) ((abs_nonneg _).trans (ha' i))
  linarith

/-! ### The twisted calibration bound -/

/-- The determinant of two vectors of norm at most `1` is at most `1`. -/
theorem det_le_one (p q : ℝ × ℝ) (hp : p.1 ^ 2 + p.2 ^ 2 ≤ 1) (hq : q.1 ^ 2 + q.2 ^ 2 ≤ 1) :
    p.1 * q.2 - p.2 * q.1 ≤ 1 := by
  nlinarith [sq_nonneg (p.1 - q.2), sq_nonneg (p.2 + q.1)]

/-- **Twisted calibration bound.** `p`, `q` are the constant gradients of two locally defined
functions on the flat faces of a surface, `area` the areas of the faces. -/
theorem twisted_bound {ι : Type*} (F : Finset ι) (area : ι → ℝ) (p q : ι → ℝ × ℝ) {g : ℕ}
    (a b : Sha g) (base : ℝ) (h0 : ∀ t ∈ F, 0 ≤ area t)
    (hp : ∀ t ∈ F, (p t).1 ^ 2 + (p t).2 ^ 2 ≤ 1) (hq : ∀ t ∈ F, (q t).1 ^ 2 + (q t).2 ^ 2 ≤ 1)
    (stokes : ∑ t ∈ F, area t * ((p t).1 * (q t).2 - (p t).2 * (q t).1) = base + pairing a b) :
    base + pairing a b ≤ ∑ t ∈ F, area t := by
  rw [← stokes]
  exact Finset.sum_le_sum fun t ht =>
    mul_le_of_le_one_right (h0 t ht) (det_le_one _ _ (hp t ht) (hq t ht))

/-! ### The boundary word -/

theorem prod_commutator_eq_one {A : Type*} [CommGroup A] (l : List (A × A)) :
    (l.map fun x => ⁅x.1, x.2⁆).prod = 1 := by
  refine List.prod_eq_one fun x hx => ?_
  obtain ⟨y, _, rfl⟩ := List.mem_map.1 hx
  exact commutatorElement_eq_one_iff_mul_comm.2 (mul_comm _ _)

/-- The Heisenberg group over `ℤ/4`. -/
@[ext] structure Heis where
  /-- first coordinate -/
  x : ZMod 4
  /-- second coordinate -/
  y : ZMod 4
  /-- central coordinate -/
  z : ZMod 4
deriving DecidableEq

namespace Heis

instance : Mul Heis := ⟨fun p q => ⟨p.x + q.x, p.y + q.y, p.z + q.z + p.x * q.y⟩⟩
instance : One Heis := ⟨⟨0, 0, 0⟩⟩
instance : Inv Heis := ⟨fun p => ⟨-p.x, -p.y, -p.z + p.x * p.y⟩⟩

@[simp] theorem mul_def (p q : Heis) :
    p * q = ⟨p.x + q.x, p.y + q.y, p.z + q.z + p.x * q.y⟩ := rfl
@[simp] theorem one_def : (1 : Heis) = ⟨0, 0, 0⟩ := rfl
@[simp] theorem inv_def (p : Heis) : p⁻¹ = ⟨-p.x, -p.y, -p.z + p.x * p.y⟩ := rfl

instance : Group Heis :=
  Group.ofLeftAxioms (fun a b c => by ext <;> simp <;> ring)
    (fun a => by ext <;> simp) (fun a => by ext <;> simp)

/-- The generators' commutator is central and is not a square. -/
theorem commutator_not_square (c : Heis) : c * c ≠ ⁅(⟨1, 0, 0⟩ : Heis), ⟨0, 1, 0⟩⁆ := by
  obtain ⟨x, y, z⟩ := c
  intro h
  have h1 : (⟨x + x, y + y, z + z + x * y⟩ : Heis) = ⟨0, 0, 1⟩ :=
    h.trans (by rw [commutatorElement_def]; ext <;> rfl)
  rw [Heis.mk.injEq] at h1
  clear h
  revert x y z
  decide

end Heis

/-- The boundary word `∏ ⁅aᵢ, bᵢ⁆` of a surface of genus `g` with one boundary circle. -/
def boundaryWord (g : ℕ) : FreeGroup (Fin g × Bool) :=
  (List.ofFn fun i : Fin g => ⁅FreeGroup.of (i, false), FreeGroup.of (i, true)⁆).prod

/-- **The boundary of an oriented surface of positive genus is not a square in `π₁`.** -/
theorem boundaryWord_not_square (g : ℕ) (c : FreeGroup (Fin (g + 1) × Bool)) :
    c * c ≠ boundaryWord (g + 1) := by
  intro h
  let f : Fin (g + 1) × Bool → Heis := fun s =>
    if s.1 = 0 then (if s.2 then ⟨0, 1, 0⟩ else ⟨1, 0, 0⟩) else 1
  have h1 := congrArg (FreeGroup.lift f) h
  rw [map_mul, boundaryWord, List.ofFn_succ, List.prod_cons, map_mul, map_list_prod] at h1
  refine Heis.commutator_not_square _ (h1.trans ?_)
  rw [List.prod_eq_one, mul_one, map_commutatorElement, FreeGroup.lift_apply_of,
    FreeGroup.lift_apply_of]
  · simp [f]
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hy
    rw [map_commutatorElement, FreeGroup.lift_apply_of, FreeGroup.lift_apply_of]
    simp [f, Fin.succ_ne_zero]

end GromovFillingArea.TateShafarevich
