/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.YauClifford
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.GroupTheory.OrderOfElement

/-!
# Yau's conjecture needs embeddedness: Lawson's immersed tori

Lawson's surface `τ(m, k)` is
`(cos mx cos y, sin mx cos y, cos kx sin y, sin kx sin y)`. For all `m > k ≥ 1`:

* `tau_isMinimalInSphere`: it lies in `S³` and its coordinates satisfy `Δ X = -2 X`.
* `tau_crossing`: it crosses itself transversally, so it is immersed but not embedded.
* `tau_violates`: its first eigenvalue is below `2`. The test function is `cos 2x`.
* `tau_testFunction_descends`: for coprime `m, k`, `cos 2x` takes equal values at parameters
  with the same image, away from the circles `sin 2y = 0`. So it is a function on Lawson's
  surface itself, also when the parametrisation covers that surface twice.

So "embedded" cannot be dropped from Yau's conjecture (`yau_needs_embeddedness`).
-/

open MeasureTheory Set Real intervalIntegral Function

@[expose] public section

noncomputable section

namespace Yau

variable (m k : ℕ)

/-- Lawson's torus `τ(m, k)`. -/
def tau : Fin 4 → ℝ → ℝ → ℝ :=
  ![fun x y => cos (m * x) * cos y, fun x y => sin (m * x) * cos y,
    fun x y => cos (k * x) * sin y, fun x y => sin (k * x) * sin y]

/-- `|X_x|² = m² cos² y + k² sin² y`. -/
def tauQ (y : ℝ) : ℝ := m ^ 2 * cos y ^ 2 + k ^ 2 * sin y ^ 2

theorem hasDerivAt_cos_mul (n x : ℝ) :
    HasDerivAt (fun s => cos (n * s)) (-(n * sin (n * x))) x := by
  have := ((hasDerivAt_id x).const_mul n).cos
  simpa [mul_comm] using this

theorem hasDerivAt_sin_mul (n x : ℝ) : HasDerivAt (fun s => sin (n * s)) (n * cos (n * x)) x := by
  have := ((hasDerivAt_id x).const_mul n).sin
  simpa [mul_comm] using this

theorem tau_px (x y : ℝ) : (fun i => px (tau m k i) x y) =
    ![-(m * sin (m * x)) * cos y, m * cos (m * x) * cos y,
      -(k * sin (k * x)) * sin y, k * cos (k * x) * sin y] := by
  ext i
  fin_cases i
  · exact ((hasDerivAt_cos_mul m x).mul_const _).deriv
  · exact ((hasDerivAt_sin_mul m x).mul_const _).deriv
  · exact ((hasDerivAt_cos_mul k x).mul_const _).deriv
  · exact ((hasDerivAt_sin_mul k x).mul_const _).deriv

theorem tau_py (x y : ℝ) : (fun i => py (tau m k i) x y) =
    ![cos (m * x) * -sin y, sin (m * x) * -sin y, cos (k * x) * cos y, sin (k * x) * cos y] := by
  ext i
  fin_cases i
  · exact ((hasDerivAt_cos y).const_mul _).deriv
  · exact ((hasDerivAt_cos y).const_mul _).deriv
  · exact ((hasDerivAt_sin y).const_mul _).deriv
  · exact ((hasDerivAt_sin y).const_mul _).deriv

theorem tau_gE (x y : ℝ) : gE (tau m k) x y = tauQ m k y := by
  have h := congrFun (tau_px m k x y)
  simp only [gE, h, Fin.sum_univ_four, tauQ]
  simp only [Matrix.cons_val]
  linear_combination m ^ 2 * cos y ^ 2 * sin_sq_add_cos_sq (m * x) +
    k ^ 2 * sin y ^ 2 * sin_sq_add_cos_sq (k * x)

theorem tau_gF (x y : ℝ) : gF (tau m k) x y = 0 := by
  have h := congrFun (tau_px m k x y)
  have h' := congrFun (tau_py m k x y)
  simp only [gF, h, h', Fin.sum_univ_four]
  simp only [Matrix.cons_val]
  ring

theorem tau_gG (x y : ℝ) : gG (tau m k) x y = 1 := by
  have h := congrFun (tau_py m k x y)
  simp only [gG, h, Fin.sum_univ_four]
  simp only [Matrix.cons_val]
  linear_combination sin y ^ 2 * sin_sq_add_cos_sq (m * x) +
    cos y ^ 2 * sin_sq_add_cos_sq (k * x) + sin_sq_add_cos_sq y

theorem tau_areaDensity (x y : ℝ) : areaDensity (tau m k) x y = √(tauQ m k y) := by
  rw [areaDensity, tau_gE, tau_gF, tau_gG]; norm_num

variable {m k}

theorem tauQ_pos (hk : 1 ≤ k) (hkm : k < m) (y : ℝ) : 0 < tauQ m k y := by
  have h1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h2 : (k : ℝ) < m := by exact_mod_cast hkm
  have : tauQ m k y = k ^ 2 + (m ^ 2 - k ^ 2) * cos y ^ 2 := by rw [tauQ, sin_sq]; ring
  rw [this]
  have : (0 : ℝ) ≤ m ^ 2 - k ^ 2 := by nlinarith
  positivity

theorem hasDerivAt_tauQ (y : ℝ) :
    HasDerivAt (tauQ m k) (2 * (k ^ 2 - m ^ 2) * (sin y * cos y)) y := by
  have h := (((hasDerivAt_cos y).pow 2).const_mul ((m : ℝ) ^ 2)).add
    (((hasDerivAt_sin y).pow 2).const_mul ((k : ℝ) ^ 2))
  refine (h.congr_deriv ?_)
  push_cast; ring

/-! ### Minimality -/

/-- The Laplacian of a product `a(x) b(y)` on `τ(m, k)`. -/
theorem tau_laplacian (hk : 1 ≤ k) (hkm : k < m) {a a' b b' : ℝ → ℝ} {a'' b'' x y : ℝ}
    (ha : ∀ s, HasDerivAt a (a' s) s) (ha' : HasDerivAt a' a'' x)
    (hb : ∀ t, HasDerivAt b (b' t) t) (hb' : HasDerivAt b' b'' y) :
    laplacian (tau m k) (fun s t => a s * b t) x y =
      (a'' * b y + (k ^ 2 - m ^ 2) * (sin y * cos y) * (a x * b' y)) / tauQ m k y + a x * b'' := by
  have hQ := tauQ_pos hk hkm
  have e1 : ∀ s t, px (fun s t => a s * b t) s t = a' s * b t :=
    fun s t => ((ha s).mul_const _).deriv
  have e2 : ∀ s t, py (fun s t => a s * b t) s t = a s * b' t :=
    fun s t => ((hb t).const_mul _).deriv
  simp only [laplacian, tau_gE, tau_gF, tau_gG, tau_areaDensity, e1, e2, one_mul, zero_mul,
    sub_zero]
  have d1 : px (fun s t => a' s * b t / √(tauQ m k t)) x y = a'' * b y / √(tauQ m k y) :=
    ((ha'.mul_const _).div_const _).deriv
  have hs : ∀ t, tauQ m k t * (a x * b' t) / √(tauQ m k t) = √(tauQ m k t) * (a x * b' t) := by
    intro t
    have h := mul_self_sqrt (hQ t).le
    have h' := (sqrt_pos.2 (hQ t)).ne'
    rw [div_eq_iff h']
    linear_combination -(a x * b' t) * h
  have d2 : py (fun s t => tauQ m k t * (a s * b' t) / √(tauQ m k t)) x y =
      2 * (k ^ 2 - m ^ 2) * (sin y * cos y) / (2 * √(tauQ m k y)) * (a x * b' y) +
        √(tauQ m k y) * (a x * b'') := by
    rw [py]
    simp only [hs]
    exact ((HasDerivAt.sqrt (hasDerivAt_tauQ y) (hQ y).ne').mul (hb'.const_mul _)).deriv
  rw [d1, d2]
  have h' := (sqrt_pos.2 (hQ y)).ne'
  have h := sq_sqrt (hQ y).le
  have hQ' := (hQ y).ne'
  rw [← h] at hQ' ⊢
  rw [sqrt_sq (sqrt_nonneg _)]
  field_simp
  ring

/-- `τ(m, k)` lies in `S³` and satisfies `Δ X = -2 X`. -/
theorem tau_isMinimalInSphere (hk : 1 ≤ k) (hkm : k < m) : IsMinimalInSphere (tau m k) := by
  have hQ := tauQ_pos hk hkm
  have cs : ∀ s, HasDerivAt (fun t => -sin t) (-cos s) s := fun s => (hasDerivAt_sin s).neg
  refine ⟨fun x y => ?_, fun x y => by rw [tau_areaDensity]; exact sqrt_pos.2 (hQ y),
    fun i x y => ?_⟩
  · simp only [Fin.sum_univ_four, tau, Matrix.cons_val]
    linear_combination cos y ^ 2 * sin_sq_add_cos_sq (m * x) +
      sin y ^ 2 * sin_sq_add_cos_sq (k * x) + sin_sq_add_cos_sq y
  · have hy := sin_sq_add_cos_sq y
    have q : tauQ m k y ≠ 0 := (hQ y).ne'
    have c2 : ∀ n : ℝ, HasDerivAt (fun s => -(n * sin (n * s))) (-(n * (n * cos (n * x)))) x :=
      fun n => ((hasDerivAt_sin_mul n x).const_mul n).neg
    have s2 : ∀ n : ℝ, HasDerivAt (fun s => n * cos (n * s)) (n * -(n * sin (n * x))) x :=
      fun n => (hasDerivAt_cos_mul n x).const_mul n
    fin_cases i
    · refine (tau_laplacian hk hkm (hasDerivAt_cos_mul m) (c2 m) hasDerivAt_cos (cs y)).trans ?_
      simp only [tau, Matrix.cons_val, Fin.zero_eta]
      field_simp
      rw [tauQ]
      linear_combination (m ^ 2 * (cos (m * x) * cos y)) * hy
    · refine (tau_laplacian hk hkm (hasDerivAt_sin_mul m) (s2 m) hasDerivAt_cos (cs y)).trans ?_
      simp only [tau, Matrix.cons_val, Fin.mk_one]
      field_simp
      rw [tauQ]
      linear_combination (m ^ 2 * (sin (m * x) * cos y)) * hy
    · refine (tau_laplacian hk hkm (hasDerivAt_cos_mul k) (c2 k) hasDerivAt_sin
        (hasDerivAt_cos y)).trans ?_
      simp only [tau, Matrix.cons_val, Fin.reduceFinMk]
      field_simp
      rw [tauQ]
      linear_combination (k ^ 2 * (cos (k * x) * sin y)) * hy
    · refine (tau_laplacian hk hkm (hasDerivAt_sin_mul k) (s2 k) hasDerivAt_sin
        (hasDerivAt_cos y)).trans ?_
      simp only [tau, Matrix.cons_val, Fin.reduceFinMk]
      field_simp
      rw [tauQ]
      linear_combination (k ^ 2 * (sin (k * x) * sin y)) * hy

/-! ### Self-crossing -/

/-- **`τ(m, k)` crosses itself transversally** when `m > k ≥ 1`: the parameters `(0, 0)` and
`(π / m, π)` have the same image, and the two tangent planes there span three dimensions. -/
theorem tau_crossing (hk : 1 ≤ k) (hkm : k < m) :
    (∀ i, tau m k i 0 0 = tau m k i (π / m) π) ∧
      LinearIndependent ℝ ![fun i => px (tau m k i) 0 0, fun i => py (tau m k i) 0 0,
        fun i => py (tau m k i) (π / m) π] := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hm : (m : ℝ) ≠ 0 := hm0.ne'
  have hkm' : (k : ℝ) < m := by exact_mod_cast hkm
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have e : (m : ℝ) * (π / m) = π := by field_simp
  constructor
  · intro i
    fin_cases i <;> simp [tau, e]
  · have hs : 0 < sin (k * (π / m)) := by
      apply sin_pos_of_pos_of_lt_pi (by positivity)
      rw [← mul_div_assoc, div_lt_iff₀ (by positivity), mul_comm]
      exact mul_lt_mul_of_pos_left hkm' pi_pos
    rw [tau_px, tau_py, tau_py, Fintype.linearIndependent_iff]
    intro g hg
    have h1 := congrFun hg 1
    have h2 := congrFun hg 2
    have h3 := congrFun hg 3
    have g0 : g 0 = 0 := by simpa [Fin.sum_univ_three, e, hm] using h1
    have g2 : g 2 = 0 := by simpa [Fin.sum_univ_three, e, hs.ne'] using h3
    have g1 : g 1 = 0 := by simpa [Fin.sum_univ_three, e, g2] using h2
    intro i
    fin_cases i
    exacts [g0, g1, g2]

/-! ### The first eigenvalue is below `2` -/

/-- The chord identity behind the bound: it shows that `w - 2 / w` lies above its chord, as a
function of `w²`, between `k` and `m`. -/
theorem chord_identity {m k w : ℝ} (hk : 0 < k) (hm : 0 < m) (hw : 0 < w) :
    w - 2 / w - (k - 2 / k + (w ^ 2 - k ^ 2) / (m + k) * (1 + 2 / (m * k))) =
      (w - k) * (m - w) * (m * k * w + 2 * (m + w + k)) / (w * m * k * (m + k)) := by
  have : m + k ≠ 0 := by positivity
  field_simp
  ring

/-- `∫ 2 / √Q < ∫ √Q` over a period: the inequality behind `λ₁ < 2`. -/
theorem integral_inv_lt (hk : 1 ≤ k) (hkm : k < m) :
    ∫ y in (0 : ℝ)..2 * π, 2 / √(tauQ m k y) < ∫ y in (0 : ℝ)..2 * π, √(tauQ m k y) := by
  have hQ := tauQ_pos hk hkm
  have k1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have km : (k : ℝ) + 1 ≤ m := by exact_mod_cast hkm
  have k0 : (0 : ℝ) < k := by linarith
  have m0 : (0 : ℝ) < m := by linarith
  set w : ℝ → ℝ := fun y => √(tauQ m k y) with hw
  have w0 : ∀ y, 0 < w y := fun y => sqrt_pos.2 (hQ y)
  have w2 : ∀ y, w y ^ 2 = k ^ 2 + (m ^ 2 - k ^ 2) * cos y ^ 2 := fun y => by
    rw [hw]; simp only; rw [sq_sqrt (hQ y).le, tauQ, sin_sq]; ring
  have wc : Continuous w := by
    have : Continuous (tauQ m k) := by unfold tauQ; fun_prop
    exact this.sqrt
  have wic : Continuous fun y => 2 / w y := continuous_const.div wc fun y => (w0 y).ne'
  have mk : (0 : ℝ) < m ^ 2 - k ^ 2 := by nlinarith
  have kw : ∀ y, (k : ℝ) ≤ w y := fun y =>
    (pow_le_pow_iff_left₀ k0.le (w0 y).le two_ne_zero).1 (by
      rw [w2]; nlinarith [sq_nonneg (cos y)])
  have wm : ∀ y, w y ≤ m := fun y =>
    (pow_le_pow_iff_left₀ (w0 y).le m0.le two_ne_zero).1 (by
      rw [w2]; nlinarith [cos_sq_le_one y])
  let c : ℝ := (m - k) * (1 + 2 / (m * k))
  have chord : ∀ y, w y - 2 / w y - (k - 2 / k + c * cos y ^ 2) =
      (w y - k) * (m - w y) * (m * k * w y + 2 * (m + w y + k)) / (w y * m * k * (m + k)) := by
    intro y
    rw [← chord_identity k0 m0 (w0 y), w2]
    have : (m : ℝ) + k ≠ 0 := by positivity
    simp only [c]
    field_simp
    ring
  have int : ∫ y in (0 : ℝ)..2 * π, (k - 2 / k + c * cos y ^ 2) =
      π * ((k - 2 / k) + (m - 2 / m)) := by
    rw [intervalIntegral.integral_add (by simp)
        ((by fun_prop : Continuous fun y => c * cos y ^ 2).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, integral_cos_sq]
    simp only [intervalIntegral.integral_const, sin_two_pi, sin_zero, smul_eq_mul, c]
    field_simp
    ring
  have pos : 0 ≤ π * ((k - 2 / k) + (m - 2 / m)) := by
    refine mul_nonneg pi_pos.le ?_
    have a1 : 2 / (k : ℝ) ≤ 2 := (div_le_iff₀ k0).2 (by linarith)
    have a2 : 2 / (m : ℝ) ≤ 1 := (div_le_iff₀ m0).2 (by linarith)
    linarith
  have key : ∫ y in (0 : ℝ)..2 * π, (k - 2 / k + c * cos y ^ 2) <
      ∫ y in (0 : ℝ)..2 * π, (w y - 2 / w y) := by
    refine integral_lt_integral_of_continuousOn_of_le_of_exists_lt two_pi_pos
      (by fun_prop) (wc.sub wic).continuousOn (fun y _ => ?_)
      ⟨π / 4, ⟨by positivity, by linarith [pi_pos]⟩, ?_⟩
    · rw [← sub_nonneg, chord]
      have := kw y; have := wm y; have := w0 y
      exact div_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity))
        (by positivity)
    · rw [← sub_pos, chord]
      have hc : cos (π / 4) ^ 2 = 1 / 2 := by
        rw [cos_pi_div_four, div_pow, sq_sqrt zero_le_two]; norm_num
      have h1 : (k : ℝ) < w (π / 4) :=
        (pow_lt_pow_iff_left₀ k0.le (w0 _).le two_ne_zero).1 (by rw [w2, hc]; linarith)
      have h2 : w (π / 4) < m :=
        (pow_lt_pow_iff_left₀ (w0 _).le m0.le two_ne_zero).1 (by rw [w2, hc]; linarith)
      have := w0 (π / 4)
      exact div_pos (mul_pos (mul_pos (by linarith) (by linarith)) (by positivity)) (by positivity)
  rw [int, intervalIntegral.integral_sub (wc.intervalIntegrable _ _)
    (wic.intervalIntegrable _ _)] at key
  linarith

/-- The test function `cos 2x`. -/
def lowMode (x _y : ℝ) : ℝ := cos (2 * x)

theorem sin_four_pi : sin (2 * (2 * π)) = 0 := by rw [sin_two_mul, sin_two_pi]; ring

theorem integral_cos_two : ∫ x in (0 : ℝ)..2 * π, cos (2 * x) = 0 := by
  rw [intervalIntegral.integral_comp_mul_left (fun x => cos x) two_ne_zero, integral_cos,
    sin_four_pi]
  simp

theorem integral_cos_two_sq : ∫ x in (0 : ℝ)..2 * π, cos (2 * x) ^ 2 = π := by
  rw [intervalIntegral.integral_comp_mul_left (fun x => cos x ^ 2) two_ne_zero, integral_cos_sq,
    sin_four_pi]
  simp

theorem integral_sin_two_sq : ∫ x in (0 : ℝ)..2 * π, sin (2 * x) ^ 2 = π := by
  rw [intervalIntegral.integral_comp_mul_left (fun x => sin x ^ 2) two_ne_zero, integral_sin_sq,
    sin_four_pi]
  simp

theorem lowMode_isTest : IsTest (tau m k) lowMode := by
  refine ⟨?_, fun x y => ?_, fun _ _ => rfl, ?_⟩
  · exact contDiff_cos.comp (contDiff_const.mul contDiff_fst)
  · rw [lowMode, lowMode, show 2 * (x + 2 * π) = 2 * x + 2 * π + 2 * π by ring, cos_add_two_pi,
      cos_add_two_pi]
  · simp only [surfaceIntegral, tau_areaDensity, lowMode, intervalIntegral.integral_mul_const,
      integral_cos_two, zero_mul]
    simp

theorem mass_lowMode : mass (tau m k) lowMode = π * ∫ y in (0 : ℝ)..2 * π, √(tauQ m k y) := by
  simp only [mass, surfaceIntegral, tau_areaDensity, lowMode, intervalIntegral.integral_mul_const,
    integral_cos_two_sq, intervalIntegral.integral_const_mul]

theorem energy_lowMode (hk : 1 ≤ k) (hkm : k < m) :
    energy (tau m k) lowMode = 2 * π * ∫ y in (0 : ℝ)..2 * π, 2 / √(tauQ m k y) := by
  have hQ := tauQ_pos hk hkm
  have h1 : ∀ x y, px lowMode x y = -(2 * sin (2 * x)) := fun x y => (hasDerivAt_cos_mul 2 x).deriv
  have h2 : ∀ x y, py lowMode x y = 0 := fun x y => deriv_const _ _
  have h3 : ∀ x y, gradSq (tau m k) lowMode x y * √(tauQ m k y) =
      sin (2 * x) ^ 2 * (4 / √(tauQ m k y)) := by
    intro x y
    have h' := (sqrt_pos.2 (hQ y)).ne'
    rw [gradSq, tau_gE, tau_gF, tau_gG, tau_areaDensity, h1, h2]
    field_simp
    ring
  simp only [energy, surfaceIntegral, tau_areaDensity, h3, intervalIntegral.integral_mul_const,
    integral_sin_two_sq]
  rw [← intervalIntegral.integral_const_mul]
  congr 1; ext y; ring

/-- **The immersed minimal torus `τ(m, k)`, `m > k ≥ 1`, violates Yau's bound:** a function with
integral zero has energy strictly below `2` times its mass. -/
theorem tau_violates (hk : 1 ≤ k) (hkm : k < m) :
    ∃ f, IsTest (tau m k) f ∧ 0 < mass (tau m k) f ∧
      energy (tau m k) f < 2 * mass (tau m k) f := by
  have h := integral_inv_lt hk hkm
  have h0 : 0 ≤ ∫ y in (0 : ℝ)..2 * π, 2 / √(tauQ m k y) :=
    integral_nonneg two_pi_pos.le fun y _ => by positivity
  refine ⟨lowMode, lowMode_isTest, ?_, ?_⟩
  · rw [mass_lowMode]; exact mul_pos pi_pos (by linarith)
  · rw [mass_lowMode, energy_lowMode hk hkm]
    nlinarith [mul_lt_mul_of_pos_left h two_pi_pos]

/-- `cos 2x` is a function on the surface itself, not only on the parameter torus: parameters with
the same image have the same `cos 2x`, away from the curves `cos y = 0` and `sin y = 0`. -/
theorem tau_testFunction_descends (hmk : Nat.Coprime m k) {x y x' y' : ℝ} (hc : cos y ≠ 0)
    (hs : sin y ≠ 0) (h : ∀ i, tau m k i x y = tau m k i x' y') :
    lowMode x y = lowMode x' y' := by
  -- each pair of coordinates fixes the angle `n x` up to sign, hence `2 n x` exactly
  have rot : ∀ (n : ℕ) (p q : ℝ), p ≠ 0 → cos (n * x) * p = cos (n * x') * q →
      sin (n * x) * p = sin (n * x') * q → Complex.exp (2 * (x' - x : ℝ) * Complex.I) ^ n = 1 := by
    intro n p q hp e1 e2
    have hq : q ^ 2 = p ^ 2 := by
      have a := sin_sq_add_cos_sq (n * x); have b := sin_sq_add_cos_sq (n * x')
      linear_combination -(cos (n * x) * p + cos (n * x') * q) * e1 -
        (sin (n * x) * p + sin (n * x') * q) * e2 + p ^ 2 * a - q ^ 2 * b
    have hp2 : p ^ 2 ≠ 0 := pow_ne_zero 2 hp
    have c1 : (cos (n * x') * cos (n * x) + sin (n * x') * sin (n * x)) ^ 2 = 1 := by
      have : (cos (n * x') * cos (n * x) + sin (n * x') * sin (n * x)) * (p * q) = p ^ 2 := by
        have a := sin_sq_add_cos_sq (n * x)
        linear_combination -(cos (n * x) * p) * e1 - (sin (n * x) * p) * e2 + p ^ 2 * a
      have h4 := congrArg (· ^ 2) this
      simp only [mul_pow, hq] at h4
      have h5 : p ^ 2 * p ^ 2 ≠ 0 := mul_ne_zero hp2 hp2
      apply mul_right_cancel₀ h5
      linear_combination h4
    rw [← cos_sub] at c1
    have c2 : cos (2 * (n * x' - n * x)) = 1 := by rw [cos_two_mul, c1]; norm_num
    have c3 : sin (2 * (n * x' - n * x)) = 0 := by
      have := sin_sq_add_cos_sq (2 * (n * x' - n * x))
      rw [c2] at this
      exact pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
    rw [← Complex.exp_nat_mul]
    rw [show (n : ℂ) * (2 * (x' - x : ℝ) * Complex.I) =
      ((2 * (n * x' - n * x) : ℝ) : ℂ) * Complex.I by push_cast; ring]
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, c2, c3]
    simp
  have zm := rot m (cos y) (cos y') hc (h 0) (h 1)
  have zk := rot k (sin y) (sin y') hs (h 2) (h 3)
  have z1 : Complex.exp (2 * (x' - x : ℝ) * Complex.I) = 1 := by
    have := pow_gcd_eq_one.2 ⟨zm, zk⟩
    rwa [hmk.gcd_eq_one, pow_one] at this
  have hcos := congrArg Complex.re z1
  have hsin := congrArg Complex.im z1
  rw [show (2 : ℂ) * (x' - x : ℝ) * Complex.I = ((2 * (x' - x) : ℝ) : ℂ) * Complex.I by
    push_cast; ring] at hcos hsin
  rw [Complex.exp_ofReal_mul_I_re, Complex.one_re] at hcos
  rw [Complex.exp_ofReal_mul_I_im, Complex.one_im] at hsin
  rw [lowMode, lowMode, show 2 * x' = 2 * x + 2 * (x' - x) by ring, cos_add, hcos, hsin]
  ring

/-- **Embeddedness is needed in Yau's conjecture.** For all `m > k ≥ 1` the torus `τ(m, k)` is
minimal in `S³`, crosses itself, and its first eigenvalue is not `2`. -/
theorem yau_needs_embeddedness (hk : 1 ≤ k) (hkm : k < m) :
    IsMinimalInSphere (tau m k) ∧ (∀ i, tau m k i 0 0 = tau m k i (π / m) π) ∧
      ¬ IsFirstEigenvalue (tau m k) 2 := by
  refine ⟨tau_isMinimalInSphere hk hkm, (tau_crossing hk hkm).1, fun h => ?_⟩
  obtain ⟨f, hf, -, hlt⟩ := tau_violates hk hkm
  exact absurd (h.1 f hf) (not_le.2 hlt)

end Yau
