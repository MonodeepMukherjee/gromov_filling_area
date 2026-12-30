module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic

/-!
# A neighbourhood of the hemisphere for the collar bound: the checked bookkeeping

Section "A neighbourhood, for boundedly many waves" of `results/collar_area/README.md` reduces the
bound to four estimates, proved on paper. This file checks that they close.

* `absorb`: the four estimates force the area excess `T` to be at least `c q / 4`.
* `cube_absorb`: removes the logarithm in the estimate of the symmetric part.
* `kernel_split`: the growing part of the inversion kernel is a polynomial in `cosh u`.
* `cutoff_convex`, `cross_absorb`: switching the bend off near the ends, and the mixed terms.
* `round_length`: the length element of a tilted semicircle in the coordinate `x = tan s`.
-/

@[expose] public section

namespace GromovFillingArea.CollarNeighbourhood

/-- `T` is the area excess, `J` the weighted first-order lengths of the symmetric part, `U` and
`Z` the squared sizes of the symmetric part and of the part seen at first order, `q` that of
the invisible bumps, `e` the size of the deformation. The size allowed for `e` depends only on
the constants `c` and `C`. -/
theorem absorb {c C : ℝ} (hc : 0 < c) (hC : 1 ≤ C) :
    ∃ e₀ > 0, ∀ e T J U Z q : ℝ, 0 ≤ e → e ≤ e₀ → 0 ≤ q → 0 ≤ U → 0 ≤ Z →
      J ≤ T + C * (U + Z + q) → U ≤ C * e * J → Z ≤ C * e * (J + C * (U + Z + q)) →
      c * q - C * e * q - C * (U + Z) ≤ T → c * q / 4 ≤ T ∧ U + Z ≤ T + q := by
  refine ⟨min (1 / (16 * C ^ 2)) (min (c / (64 * C ^ 3)) (1 / (64 * C ^ 2))),
    by positivity, ?_⟩
  intro e T J U Z q he he0 hq hU hZ h1 h2 h3 h4
  have hC0 : 0 < C := by linarith
  have e1 : e * (16 * C ^ 2) ≤ 1 :=
    (le_div_iff₀ (by positivity)).1 (he0.trans (min_le_left _ _))
  have e2 : e * (64 * C ^ 3) ≤ c := (le_div_iff₀ (by positivity)).1
    (he0.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have e3 : e * (64 * C ^ 2) ≤ 1 := (le_div_iff₀ (by positivity)).1
    (he0.trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hCe : 0 ≤ C * e := by positivity
  set S := U + Z with hS
  have hS0 : 0 ≤ S := by positivity
  -- first bound the visible parts by `T` and `q`
  have a1 : C * e * J ≤ C * e * (T + C * (S + q)) := mul_le_mul_of_nonneg_left h1 hCe
  have a2 : S ≤ 2 * (C * e) * T + 3 * (C ^ 2 * e) * (S + q) := by nlinarith
  have a3 : C ^ 2 * e * 64 ≤ 1 := by linarith
  have a4 : C ^ 2 * e * S * 64 ≤ S := by nlinarith
  have a5 : S * (61 / 64) ≤ 2 * (C * e) * T + 3 * (C ^ 2 * e) * q := by linarith
  have b1 : C * e * q * 64 ≤ c * q := by
    have : C * e * 64 ≤ c := by
      have hC2 : 1 ≤ C ^ 2 := one_le_pow₀ hC
      nlinarith [mul_nonneg hCe (sub_nonneg.2 hC2)]
    nlinarith
  have b2 : C ^ 3 * e * q * 64 ≤ c * q := by nlinarith
  have b3 : C * S * (61 / 64) ≤ 2 * (C ^ 2 * e) * T + 3 * (C ^ 3 * e) * q := by
    nlinarith [mul_le_mul_of_nonneg_left a5 hC0.le]
  have hcq : 0 ≤ c * q := by positivity
  have hT : 0 ≤ T := by
    by_contra hneg
    push Not at hneg
    have : C ^ 2 * e * T ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hneg.le
    nlinarith
  have b4 : C ^ 2 * e * T * 64 ≤ T := by nlinarith
  refine ⟨by nlinarith, ?_⟩
  have d1 : C * e * 64 ≤ 1 := by nlinarith [mul_nonneg hCe (sub_nonneg.2 hC)]
  have d2 : C * e * T * 64 ≤ T := by nlinarith
  have d3 : C ^ 2 * e * q * 64 ≤ q := by nlinarith
  linarith

/-- With `U = p³` and `e J = y³`, the dyadic estimate `U ≤ C (e J + U^(1/3) (e J)^(2/3))` gives
`U ≤ (1 + C)³ e J`. -/
theorem cube_absorb {C p y : ℝ} (hC : 0 ≤ C) (hp : 0 ≤ p) (hy : 0 ≤ y)
    (h : p ^ 3 ≤ C * (y ^ 3 + p * y ^ 2)) : p ^ 3 ≤ (1 + C) ^ 3 * y ^ 3 := by
  rw [← mul_pow]
  refine pow_le_pow_left₀ hp ?_ 3
  by_contra hlt
  push Not at hlt
  have hyp : y ≤ p := by nlinarith [mul_nonneg hC hy]
  have hpos : 0 < p := lt_of_le_of_lt (by positivity) hlt
  have h1 : ((1 + C) * y) ^ 2 ≤ p ^ 2 := pow_le_pow_left₀ (by positivity) hlt.le 2
  have h2 : p * ((1 + C) ^ 2 * y ^ 2) ≤ p ^ 3 := by nlinarith
  have h3 : y ^ 3 ≤ p * y ^ 2 := by nlinarith [mul_le_mul_of_nonneg_right hyp (sq_nonneg y)]
  have h4 : p * y ^ 2 * (1 + C ^ 2) ≤ 0 := by nlinarith
  have h5 : p * y ^ 2 = 0 := le_antisymm
    (by nlinarith [mul_nonneg (mul_nonneg hp (sq_nonneg y)) (sq_nonneg C)]) (by positivity)
  have h6 : p ^ 3 ≤ 0 := by nlinarith
  exact absurd h6 (not_le.2 (pow_pos hpos 3))

/-- `T_m(cosh u) / sinh u = e^(-mu) / sinh u + U_{m-1}(cosh u)`; the last quotient below is that
polynomial. -/
theorem kernel_split (m u : ℝ) :
    Real.cosh (m * u) / Real.sinh u =
      Real.exp (-(m * u)) / Real.sinh u + Real.sinh (m * u) / Real.sinh u := by
  rw [← add_div, ← Real.cosh_sub_sinh]
  ring_nf

/-- The second-order length `a + l + k` (quadratic part `a ≥ 0`, linear part `l`, constant `k`) is
convex in the bend, so a bend scaled by `x ∈ [0, 1]` keeps the fraction `x` of the gain. -/
theorem cutoff_convex {a x : ℝ} (l k : ℝ) (ha : 0 ≤ a) (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    x ^ 2 * a + x * l + k ≤ (1 - x) * k + x * (a + l + k) := by
  nlinarith [mul_nonneg (mul_nonneg h0 (sub_nonneg.2 h1)) ha]

/-- Mixed terms cost an arbitrarily small part of the gain. -/
theorem cross_absorb {d : ℝ} (hd : 0 < d) (b p z : ℝ) :
    b * p * z ≤ d * p ^ 2 + b ^ 2 / (4 * d) * z ^ 2 := by
  have h : d * p ^ 2 + b ^ 2 / (4 * d) * z ^ 2 - b * p * z =
      (2 * d * p - b * z) ^ 2 / (4 * d) := by
    field_simp
    ring
  have : 0 ≤ (2 * d * p - b * z) ^ 2 / (4 * d) := by positivity
  linarith

/-- On `x = B sin t` the length element `√(x'² + 1 + x²) / (1 + x²)` has constant numerator. -/
theorem round_length {B s k : ℝ} (h : s ^ 2 + k ^ 2 = 1) :
    √((B * k) ^ 2 + 1 + (B * s) ^ 2) = √(1 + B ^ 2) := by
  congr 1
  linear_combination B ^ 2 * h

end GromovFillingArea.CollarNeighbourhood
