module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-!
# A neighbourhood of the hemisphere for the collar bound: the checked bookkeeping

Section "A neighbourhood, for boundedly many waves" of `results/collar_area/README.md` reduces the
bound to four estimates, proved on paper. This file checks that they close.

* `absorb`: the four estimates force the area excess `T` to be at least `c q / 4`.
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

/-- On `x = B sin t` the length element `√(x'² + 1 + x²) / (1 + x²)` has constant numerator. -/
theorem round_length {B s k : ℝ} (h : s ^ 2 + k ^ 2 = 1) :
    √((B * k) ^ 2 + 1 + (B * s) ^ 2) = √(1 + B ^ 2) := by
  congr 1
  linear_combination B ^ 2 * h

end GromovFillingArea.CollarNeighbourhood
