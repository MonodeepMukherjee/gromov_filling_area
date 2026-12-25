/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Analysis.Complex.Circle

/-!
# Two tools of the search for counterexamples to Yau's conjecture

**Hopf surfaces.** For a homogeneous `f : ℂ² → ℂ` of degree `N`, the surface `{Re f = 0}` in `S³`
is the starting point of the vortex surfaces in `visualizations/yau_saddle`.

* `fibre_ncard`: a Hopf circle `{u p : |u| = 1}` on which `f` is not zero meets it in exactly
  `2 N` points.
* `fibre_subset`: a Hopf circle on which `f` vanishes lies inside it.
* `rotation_symm`: multiplication by `exp (iπ / N)` maps it to itself and exchanges its two sides.
* `hopf_genus`: so if `f` vanishes on `N` circles, the Euler characteristic is `2 N (2 - N)`, which
  is that of genus `(N - 1)²`. The additivity of the Euler characteristic is the hypothesis.

**The eigenvalue count.** `nonneg_of_one_negative_direction`: if `L - 2 M` has no two-dimensional
negative definite subspace, every vector orthogonal to the constants has Rayleigh quotient at
least `2`. This is why one negative eigenvalue of the mesh matrix `L - 2 M` certifies the bound
`λ₁ ≥ 2` for the mesh.
-/

open Complex

@[expose] public section

noncomputable section

namespace Yau

/-! ### Hopf surfaces -/

/-- `f` is homogeneous of degree `N` under complex scaling. -/
def IsHomogeneousOfDegree (N : ℕ) (f : ℂ × ℂ → ℂ) : Prop := ∀ (c : ℂ) p, f (c • p) = c ^ N * f p

variable {N : ℕ} {f : ℂ × ℂ → ℂ}

/-- A nonzero complex number is imaginary iff its square is minus the square of its norm. -/
theorem re_eq_zero_iff (z : ℂ) : z.re = 0 ↔ z ^ 2 = -((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [← normSq_eq_norm_sq, normSq_apply, Complex.ext_iff]
  simp only [pow_two, mul_re, mul_im, neg_re, neg_im, ofReal_re, ofReal_im]
  constructor
  · intro h; simp [h]
  · rintro ⟨h, -⟩; exact mul_self_eq_zero.1 (by linarith)

/-- **A Hopf circle on which `f` does not vanish meets `{Re f = 0}` in exactly `2 N` points.** -/
theorem fibre_ncard (hf : IsHomogeneousOfDegree N f) (hN : N ≠ 0) {p : ℂ × ℂ} (hp : f p ≠ 0) :
    {u : ℂ | ‖u‖ = 1 ∧ (f (u • p)).re = 0}.ncard = 2 * N := by
  have h2N : 2 * N ≠ 0 := by omega
  set a : ℂ := -((‖f p‖ ^ 2 : ℝ) : ℂ) / f p ^ 2 with ha
  have hn : 0 < ‖f p‖ := norm_pos_iff.2 hp
  have ha1 : ‖a‖ = 1 := by
    rw [ha, norm_div, norm_neg, norm_real, norm_pow, norm_pow, norm_norm]
    exact div_self (pow_pos hn 2).ne'
  have ha0 : a ≠ 0 := by
    intro h; rw [h, norm_zero] at ha1; exact zero_ne_one ha1
  have hz := isPrimitiveRoot_exp (2 * N) h2N
  have hset : {u : ℂ | ‖u‖ = 1 ∧ (f (u • p)).re = 0} =
      ((Polynomial.nthRoots (2 * N) a).toFinset : Set ℂ) := by
    ext u
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Multiset.mem_toFinset,
      Polynomial.mem_nthRoots (Nat.pos_of_ne_zero h2N)]
    have key : ‖u‖ = 1 → ((f (u • p)).re = 0 ↔ u ^ (2 * N) = a) := by
      intro hu
      rw [re_eq_zero_iff, hf, norm_mul, norm_pow, hu, one_pow, one_mul, ha,
        eq_div_iff (pow_ne_zero 2 hp), mul_pow, ← pow_mul, mul_comm N 2]
    constructor
    · rintro ⟨hu, h⟩; exact (key hu).1 h
    · intro h
      have hu : ‖u‖ = 1 := by
        have := congrArg norm h
        rw [norm_pow, ha1] at this
        exact (pow_eq_one_iff_of_nonneg (norm_nonneg u) h2N).1 this
      exact ⟨hu, (key hu).2 h⟩
  rw [hset, Set.ncard_coe_finset, Multiset.toFinset_card_of_nodup (hz.nthRoots_nodup ha0),
    hz.card_nthRoots, ite_eq_left]
  exact IsAlgClosed.exists_pow_nat_eq a (Nat.pos_of_ne_zero h2N)

/-- A Hopf circle on which `f` vanishes lies in `{Re f = 0}`. -/
theorem fibre_subset (hf : IsHomogeneousOfDegree N f) {p : ℂ × ℂ} (hp : f p = 0) (u : ℂ) :
    (f (u • p)).re = 0 := by
  rw [hf, hp, mul_zero, zero_re]

/-- Multiplication by `exp (iπ / N)` changes the sign of `f`: it maps the surface to itself and
exchanges the sides `Re f > 0` and `Re f < 0`. -/
theorem rotation_symm (hf : IsHomogeneousOfDegree N f) (hN : N ≠ 0) (p : ℂ × ℂ) :
    f (exp (Real.pi * I / N) • p) = -f p := by
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN
  rw [hf, ← exp_nat_mul, mul_div_cancel₀ _ hN', exp_pi_mul_I, neg_one_mul]

/-- **Genus of a Hopf surface.** Over the `N` zeros of `f` in `S²` the fibre is a circle, of Euler
characteristic `0`. Over the rest of `S²`, of Euler characteristic `2 - N`, it is `2 N` points.
If these add up to `2 - 2 g`, then `g = (N - 1)²`. -/
theorem hopf_genus {N g : ℤ} (h : 2 - 2 * g = N * 0 + (2 - N) * (2 * N)) : g = (N - 1) ^ 2 := by
  linarith [sq (N - 1)]

/-! ### The eigenvalue count -/

/-- **One negative direction certifies the bound.** Let `L`, `M` be symmetric forms, and let `e`
(the constant function) satisfy `L e = 0` and `M e e > 0`. If no two linearly independent vectors
span a subspace on which `L - c M` is negative definite, then `L v v ≥ c M v v` for all `v` with
`M e v = 0`. Here `c > 0`; the study uses `c = 2`. -/
theorem nonneg_of_one_negative_direction {V : Type*} [AddCommGroup V] [Module ℝ V]
    (L M : LinearMap.BilinForm ℝ V) {c : ℝ} (hc : 0 < c) (hL : L.IsSymm) (hM : M.IsSymm)
    {e : V} (he : ∀ v, L e v = 0) (hMe : 0 < M e e)
    (hneg : ¬ ∃ v w : V, LinearIndependent ℝ ![v, w] ∧
      ∀ a b : ℝ, (a, b) ≠ (0, 0) →
        L (a • v + b • w) (a • v + b • w) < c * M (a • v + b • w) (a • v + b • w))
    {v : V} (hv : M e v = 0) : c * M v v ≤ L v v := by
  by_contra hlt
  push Not at hlt
  have hLs : L v e = 0 := by rw [hL.eq]; simpa using he v
  have hMs : M v e = 0 := by rw [hM.eq]; simpa using hv
  have val : ∀ a b : ℝ, L (a • e + b • v) (a • e + b • v) - c * M (a • e + b • v) (a • e + b • v)
      = -(c * M e e) * a ^ 2 + (L v v - c * M v v) * b ^ 2 := by
    intro a b
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, he,
      hLs, hMs, hv]
    ring
  have neg : ∀ a b : ℝ, (a, b) ≠ (0, 0) →
      L (a • e + b • v) (a • e + b • v) < c * M (a • e + b • v) (a • e + b • v) := by
    intro a b hab
    rw [← sub_neg, val]
    have h1 : 0 < c * M e e := mul_pos hc hMe
    have h2 : 0 < c * M v v - L v v := sub_pos.2 hlt
    by_cases ha : a = 0
    · have hb : b ≠ 0 := fun hb => hab (by rw [ha, hb])
      subst ha
      nlinarith [mul_pos h2 (pow_pos (abs_pos.2 hb) 2), sq_abs b]
    · nlinarith [mul_pos h1 (pow_pos (abs_pos.2 ha) 2), sq_abs a, mul_nonneg h2.le (sq_nonneg b)]
  refine hneg ⟨e, v, ?_, neg⟩
  rw [LinearIndependent.pair_iff]
  intro a b h0
  by_contra hab
  have := neg a b (by simpa [Prod.ext_iff] using hab)
  rw [h0] at this
  simp at this

end Yau
