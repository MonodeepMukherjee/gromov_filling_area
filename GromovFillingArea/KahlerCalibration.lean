/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Kähler calibrations: the algebra behind the Calabi–Yau route

On a complex inner product space `E` the Kähler form of a real 2-plane spanned by `u, v` is
`ω(u, v) = Im ⟪u, v⟫` and the plane's squared area is the Gram determinant
`‖u‖² ‖v‖² - (Re ⟪u, v⟫)²`.

* `wirtinger`: `ω(u, v)² ≤ ‖u‖² ‖v‖² - (Re ⟪u, v⟫)²` (Wirtinger's inequality: the Kähler form
  has comass `1`). It is Cauchy–Schwarz, since `|⟪u, v⟫|² = Re² + Im²`.
* `wirtinger_complex_line`: equality for complex lines, `v = I • u`. So complex curves are
  calibrated: their area is `∫ ω`, which only depends on the homology class.
* `abs_kahler_le_area`, `abs_sum_kahler_le_sum_area`: the same for one triangle and for a
  triangulated (piecewise linear) surface: `|∑ ω| ≤ ∑ area`.
* `two_pi_le_abs_period`: `2π ≤ |2π + 4πk|` for every integer `k`.
* `eguchi_hanson_bound`: a surface with area at least `|∫ ω|` and `∫ ω ∈ 2π + 4πℤ` has area at
  least `2π`.

The last two are the arithmetic of the Eguchi–Hanson argument (see
`visualizations/calabi_yau/README.md`): in the Eguchi–Hanson Calabi–Yau surface, scaled so the
exceptional sphere is round of radius `1`, a surface bounded once by the equator of the sphere
has `∫ ω = 2π + 4πk`, because the two hemispheres have `∫ ω = 2π` and the sphere has `4π`.
Stokes' theorem, the homology of the Eguchi–Hanson space and the passage from smooth surfaces
to triangulations are not formalised here.

* `one_le_genus_of_nonpos_curvature`: if `∫ K + ∫ κ = 2π (1 - 2g)` (Gauss–Bonnet for a surface
  of genus `g` with one boundary circle) with `∫ K ≤ 0` and `∫ κ ≤ 0`, then `g ≥ 1`. Complex
  curves in a flat Calabi–Yau space have `K ≤ 0`, and a boundary with no shortcut has `κ ≤ 0`,
  so no holomorphic disk in `ℂⁿ` or a flat torus is a filling.
-/

open Real

@[expose] public section

namespace GromovFillingArea.KahlerCalibration

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The Kähler form of the standard Hermitian structure. -/
noncomputable def kahler (u v : E) : ℝ := (inner ℂ u v).im

/-- The area of the parallelogram spanned by `u` and `v`. -/
noncomputable def area (u v : E) : ℝ := √(‖u‖ ^ 2 * ‖v‖ ^ 2 - (inner ℂ u v).re ^ 2)

lemma sq_norm_inner (u v : E) :
    ‖inner ℂ u v‖ ^ 2 = (inner ℂ u v).re ^ 2 + (inner ℂ u v).im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring

/-- **Wirtinger's inequality.** The Kähler form is bounded by the area form. -/
theorem wirtinger (u v : E) :
    kahler u v ^ 2 ≤ ‖u‖ ^ 2 * ‖v‖ ^ 2 - (inner ℂ u v).re ^ 2 := by
  have h := norm_inner_le_norm (𝕜 := ℂ) u v
  have h0 : 0 ≤ ‖inner ℂ u v‖ := norm_nonneg _
  have hsq : ‖inner ℂ u v‖ ^ 2 ≤ (‖u‖ * ‖v‖) ^ 2 := pow_le_pow_left₀ h0 h 2
  have := sq_norm_inner u v
  unfold kahler
  nlinarith

/-- The Gram determinant is nonnegative. -/
lemma gram_nonneg (u v : E) : 0 ≤ ‖u‖ ^ 2 * ‖v‖ ^ 2 - (inner ℂ u v).re ^ 2 :=
  le_trans (sq_nonneg _) (wirtinger u v)

/-- Complex lines are calibrated: the Kähler form equals the area. -/
theorem wirtinger_complex_line (u : E) :
    kahler u (Complex.I • u) = ‖u‖ ^ 2 ∧ (inner ℂ u (Complex.I • u)).re = 0 ∧
      area u (Complex.I • u) = ‖u‖ ^ 2 := by
  have hin : inner ℂ u (Complex.I • u) = Complex.I * ((‖u‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_smul_right, inner_self_eq_norm_sq_to_K]
    norm_cast
  have hn : ‖Complex.I • u‖ = ‖u‖ := by
    rw [norm_smul, Complex.norm_I, one_mul]
  refine ⟨?_, ?_, ?_⟩
  · unfold kahler
    rw [hin, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    simp
  · rw [hin, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    simp
  · unfold area
    rw [hn, hin]
    simp only [Complex.mul_re, Complex.I_re, Complex.ofReal_re, Complex.I_im,
      Complex.ofReal_im]
    rw [show ‖u‖ ^ 2 * ‖u‖ ^ 2 - (0 * (‖u‖ ^ 2) - 1 * 0) ^ 2 = (‖u‖ ^ 2) ^ 2 by ring]
    exact Real.sqrt_sq (sq_nonneg _)

/-- One triangle: `|ω| ≤ area`. -/
theorem abs_kahler_le_area (u v : E) : |kahler u v| ≤ area u v :=
  Real.abs_le_sqrt (wirtinger u v)

/-- **Discrete calibration.** For a triangulated surface with edge vectors `u i, v i` at one
corner of each triangle, the total Kähler flux is at most the total area. -/
theorem abs_sum_kahler_le_sum_area {ι : Type*} (s : Finset ι) (u v : ι → E) :
    |∑ i ∈ s, kahler (u i) (v i) / 2| ≤ ∑ i ∈ s, area (u i) (v i) / 2 := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_div, abs_two]
  exact div_le_div_of_nonneg_right (abs_kahler_le_area _ _) zero_le_two

/-- The relative periods `2π + 4πk` of the Eguchi–Hanson space never come closer to `0`
than `2π`. -/
theorem two_pi_le_abs_period (k : ℤ) : 2 * π ≤ |2 * π + 4 * π * k| := by
  have hp := pi_pos
  rcases le_or_gt 0 k with hk | hk
  · have hk' : (0 : ℝ) ≤ k := by exact_mod_cast hk
    rw [abs_of_nonneg (by positivity)]
    nlinarith
  · have hk' : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hk
    rw [abs_of_neg (by nlinarith)]
    nlinarith

/-- **Calibration bound.** Area at least `|∫ ω|` and `∫ ω ∈ 2π + 4πℤ` give area `≥ 2π`. -/
theorem eguchi_hanson_bound {A P : ℝ} (k : ℤ) (hA : |P| ≤ A) (hP : P = 2 * π + 4 * π * k) :
    2 * π ≤ A := by
  rw [hP] at hA
  exact (two_pi_le_abs_period k).trans hA

/-- **No holomorphic disk in a flat Calabi–Yau space is a filling.** With Gauss–Bonnet
`∫ K + ∫ κ = 2π (1 - 2g)`, nonpositive curvature and a boundary with `κ ≤ 0` force `g ≥ 1`. -/
theorem one_le_genus_of_nonpos_curvature (g : ℕ) {TK Tκ : ℝ} (hK : TK ≤ 0) (hκ : Tκ ≤ 0)
    (hGB : TK + Tκ = 2 * π * (1 - 2 * g)) : 1 ≤ g := by
  by_contra h
  have hg : g = 0 := by omega
  subst hg
  have hp := pi_pos
  simp at hGB
  linarith

end GromovFillingArea.KahlerCalibration
