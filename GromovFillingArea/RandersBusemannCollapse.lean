/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.FinslerAreaDensities
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# A non-reversible Finsler metric that empties the Busemann area of the hemisphere

Let `g` be the round metric of the hemisphere and `h` a function that vanishes on the rim, with
`|dh| < 1`. The Randers metric `F(v) = |v|_g + dh(v)` is a non-reversible Finsler metric. In a
chart where `g = E da² + G db²` and `dh = q db` its unit ball is `ball E G q`.

* `volume_ball`: the ball is an ellipse of area `π G / (√E √(G - q²)³)`, so its Busemann density
  is the Riemannian density times `(1 - |dh|²)^(3/2)`.
* `volume_coball`: the dual ball is the dual ball of `g`, translated by `q`. Its area `π √E √G`,
  and with it the Holmes–Thompson density, does not depend on `q`.
* `length_eq_of_rim`: a path between two rim points has the same `F`-length and `g`-length. So `F`
  fills the circle isometrically whenever `g` does.
* `busemannAreaLat_eq`, `exists_busemannAreaLat_lt`: for `h = s · latitude` the Busemann area is
  `2π (1 - s²)^(3/2)`. It is as small as we like, while the Holmes–Thompson area stays `2π`.
* `busemannAreaHeight_lt`, `tendsto_busemannAreaHeight`: for the smooth choice `h = s · height` the
  Busemann area is less than `2π` for every `0 < s < 1`, and it tends to `π / 2` as `s → 1`.
-/

open MeasureTheory Set PlanarPolar FinslerArea Filter Topology

@[expose] public section

noncomputable section

namespace RandersCollapse

/-! ### The unit ball of a Randers norm and its dual -/

/-- Unit ball of the Randers norm `√(E a² + G b²) + q b`. -/
def ball (E G q : ℝ) : Set (Fin 2 → ℝ) := {v | √(E * v 0 ^ 2 + G * v 1 ^ 2) + q * v 1 ≤ 1}

/-- One-sided dual ball `{ξ | ξ(v) ≤ 1 for all v ∈ B}`, the right notion if `-B ≠ B`. -/
def coball (B : Set (Fin 2 → ℝ)) : Set (Fin 2 → ℝ) := {ξ | ∀ v ∈ B, dot v ξ ≤ 1}

/-- Holmes–Thompson density of a norm that need not be reversible. -/
def holmesThompsonDensityDir (B : Set (Fin 2 → ℝ)) : ℝ := (volume (coball B)).toReal / Real.pi

theorem volume_disk {r : ℝ} (hr : 0 ≤ r) :
    volume {v : Fin 2 → ℝ | v 0 ^ 2 + v 1 ^ 2 ≤ r ^ 2} = ENNReal.ofReal (Real.pi * r ^ 2) := by
  rw [← Complex.volume_preserving_equiv_pi.measure_preimage_equiv]
  have h : Complex.measurableEquivPi ⁻¹' {v : Fin 2 → ℝ | v 0 ^ 2 + v 1 ^ 2 ≤ r ^ 2} =
      Metric.closedBall 0 r := by
    ext z
    simp only [mem_preimage, mem_ofPred_eq, Complex.measurableEquivPi_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, mem_closedBall_zero_iff]
    rw [← Real.sqrt_le_left hr, Complex.norm_eq_sqrt_sq_add_sq]
  rw [h, Complex.volume_closedBall, ← ENNReal.ofReal_coe_nnreal, NNReal.coe_real_pi,
    ← ENNReal.ofReal_pow hr, ← ENNReal.ofReal_mul (by positivity), mul_comm]

theorem volume_ellipse {α β r : ℝ} (hα : 0 < α) (hβ : 0 < β) (hr : 0 ≤ r) (c : ℝ) :
    volume {v : Fin 2 → ℝ | (α * v 0) ^ 2 + (β * (v 1 - c)) ^ 2 ≤ r ^ 2} =
      ENNReal.ofReal (Real.pi * r ^ 2 / (α * β)) := by
  have hdet : LinearMap.det (Matrix.toLin' !![α, 0; 0, β]) = α * β := by
    rw [LinearMap.det_toLin', Matrix.det_fin_two_of]; ring
  have h : {v : Fin 2 → ℝ | (α * v 0) ^ 2 + (β * (v 1 - c)) ^ 2 ≤ r ^ 2} =
      (fun v => v + ![0, -c]) ⁻¹' (Matrix.toLin' !![α, 0; 0, β] ⁻¹'
        {v : Fin 2 → ℝ | v 0 ^ 2 + v 1 ^ 2 ≤ r ^ 2}) := by
    ext v
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, sub_eq_add_neg, Matrix.vecHead,
      Matrix.vecTail]
  rw [h, measure_preimage_add_right, Measure.addHaar_preimage_linearMap _
    (by rw [hdet]; positivity), hdet, volume_disk hr, ← ENNReal.ofReal_mul (abs_nonneg _),
    abs_of_pos (by positivity)]
  congr 1
  field_simp

/-- The Randers ball is an ellipse with centre `(0, -q / (G - q²))`. -/
theorem ball_eq_ellipse {E G q : ℝ} (hE : 0 < E) (hq : q ^ 2 < G) :
    ball E G q = {v | (√E * v 0) ^ 2 + (√(G - q ^ 2) * (v 1 - -q / (G - q ^ 2))) ^ 2 ≤
      √(G / (G - q ^ 2)) ^ 2} := by
  have hk : 0 < G - q ^ 2 := by linarith
  have hG : 0 < G := by nlinarith [sq_nonneg q]
  ext v
  have key : (√E * v 0) ^ 2 + (√(G - q ^ 2) * (v 1 - -q / (G - q ^ 2))) ^ 2 -
      √(G / (G - q ^ 2)) ^ 2 = E * v 0 ^ 2 + G * v 1 ^ 2 - (1 - q * v 1) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hE.le, Real.sq_sqrt hk.le, Real.sq_sqrt (by positivity)]
    field_simp
    ring
  simp only [ball, mem_ofPred_eq]
  constructor
  · intro h
    have h1 : √(E * v 0 ^ 2 + G * v 1 ^ 2) ≤ 1 - q * v 1 := by linarith
    have h2 := Real.sqrt_le_iff.1 h1
    linarith [h2.2]
  · intro h
    have h2 : E * v 0 ^ 2 + G * v 1 ^ 2 ≤ (1 - q * v 1) ^ 2 := by linarith
    have h1 : 0 ≤ 1 - q * v 1 := by
      by_contra hc
      have hc' : 1 < q * v 1 := by linarith [not_le.1 hc]
      nlinarith [mul_nonneg hE.le (sq_nonneg (v 0)), mul_nonneg hk.le (sq_nonneg (v 1))]
    linarith [Real.sqrt_le_iff.2 ⟨h1, h2⟩]

/-- **Area of the Randers ball.** -/
theorem volume_ball {E G q : ℝ} (hE : 0 < E) (hq : q ^ 2 < G) :
    volume (ball E G q) = ENNReal.ofReal (Real.pi * G / (√E * √(G - q ^ 2) ^ 3)) := by
  have hk : 0 < G - q ^ 2 := by linarith
  have hG : 0 < G := by nlinarith [sq_nonneg q]
  have hs : 0 < √(G - q ^ 2) := Real.sqrt_pos.2 hk
  rw [ball_eq_ellipse hE hq, volume_ellipse (Real.sqrt_pos.2 hE) hs (Real.sqrt_nonneg _),
    Real.sq_sqrt (by positivity)]
  congr 1
  have e : G - q ^ 2 = √(G - q ^ 2) ^ 2 := (Real.sq_sqrt hk.le).symm
  rw [show Real.pi * (G / (G - q ^ 2)) = Real.pi * (G / √(G - q ^ 2) ^ 2) by rw [← e]]
  field_simp

/-- **Busemann density of a Randers norm**: with `β² = q² / G` this is `√(E G) (1 - β²)^(3/2)`. -/
theorem busemannDensity_ball {E G q : ℝ} (hE : 0 < E) (hq : q ^ 2 < G) :
    busemannDensity (ball E G q) = √E * √(G - q ^ 2) ^ 3 / G := by
  have hk : 0 < G - q ^ 2 := by linarith
  have hG : 0 < G := by nlinarith [sq_nonneg q]
  have hs : 0 < √(G - q ^ 2) := Real.sqrt_pos.2 hk
  have hs' : 0 < √E := Real.sqrt_pos.2 hE
  rw [busemannDensity, volume_ball hE hq, ENNReal.toReal_ofReal (by positivity)]
  field_simp

/-- The dual ball of a Randers norm is a translate of the dual ball of the Riemannian part. -/
theorem coball_ball {E G q : ℝ} (hE : 0 < E) (hq : q ^ 2 < G) :
    coball (ball E G q) = {ξ | (√E⁻¹ * ξ 0) ^ 2 + (√G⁻¹ * (ξ 1 - q)) ^ 2 ≤ 1 ^ 2} := by
  have hG : 0 < G := by nlinarith [sq_nonneg q]
  ext ξ
  simp only [coball, mem_ofPred_eq, dot]
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), one_pow]
  set η := ξ 1 - q with hη
  have hξ : ξ 1 = η + q := by rw [hη]; ring
  constructor
  · intro h
    by_contra hc
    have hc' : 1 < E⁻¹ * ξ 0 ^ 2 + G⁻¹ * η ^ 2 := not_le.1 hc
    set r := √(E⁻¹ * ξ 0 ^ 2 + G⁻¹ * η ^ 2) with hr
    have hr2 : r ^ 2 = E⁻¹ * ξ 0 ^ 2 + G⁻¹ * η ^ 2 := Real.sq_sqrt (by positivity)
    have hr1 : 1 < r := by
      rw [hr, show (1 : ℝ) = √1 by simp]
      exact Real.sqrt_lt_sqrt (by norm_num) hc'
    have hd : 0 < r + q * (G⁻¹ * η) := by
      have h1 : (q * (G⁻¹ * η)) ^ 2 < r ^ 2 := by
        have h3 : (q * (G⁻¹ * η)) ^ 2 = q ^ 2 / G * (G⁻¹ * η ^ 2) := by field_simp
        have h4 : q ^ 2 / G < 1 := (div_lt_one hG).2 hq
        have h5 : 0 ≤ G⁻¹ * η ^ 2 := by positivity
        have h6 : 0 ≤ E⁻¹ * ξ 0 ^ 2 := by positivity
        rcases h5.eq_or_lt with h7 | h7
        · rw [h3, ← h7, mul_zero]; positivity
        · rw [h3, hr2]; nlinarith
      nlinarith [abs_lt_of_sq_lt_sq h1 (by linarith), (abs_lt.1 (abs_lt_of_sq_lt_sq h1
        (by linarith))).1]
    set d := r + q * (G⁻¹ * η) with hd'
    have hmem : ![d⁻¹ * (E⁻¹ * ξ 0), d⁻¹ * (G⁻¹ * η)] ∈ ball E G q := by
      simp only [ball, mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one]
      have e1 : E * (d⁻¹ * (E⁻¹ * ξ 0)) ^ 2 + G * (d⁻¹ * (G⁻¹ * η)) ^ 2 = (d⁻¹ * r) ^ 2 := by
        rw [mul_pow, mul_pow, mul_pow d⁻¹ r, hr2]; field_simp
      rw [e1, Real.sqrt_sq (by positivity)]
      apply le_of_eq
      rw [show d⁻¹ * r + q * (d⁻¹ * (G⁻¹ * η)) = d⁻¹ * d by rw [hd']; ring]
      exact inv_mul_cancel₀ hd.ne'
    have h8 := h _ hmem
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h8
    rw [show d⁻¹ * (E⁻¹ * ξ 0) * ξ 0 + d⁻¹ * (G⁻¹ * η) * ξ 1 =
      d⁻¹ * (r ^ 2 + q * (G⁻¹ * η)) by rw [hr2, hξ]; ring, inv_mul_le_iff₀ hd, mul_one] at h8
    nlinarith
  · intro h v hv
    simp only [ball, mem_ofPred_eq] at hv
    have hcs : v 0 * ξ 0 + v 1 * η ≤ √(E * v 0 ^ 2 + G * v 1 ^ 2) := by
      apply Real.le_sqrt_of_sq_le
      have h1 : (v 0 * ξ 0 + v 1 * η) ^ 2 ≤
          (E * v 0 ^ 2 + G * v 1 ^ 2) * (E⁻¹ * ξ 0 ^ 2 + G⁻¹ * η ^ 2) := by
        have h2 : (E * v 0 ^ 2 + G * v 1 ^ 2) * (E⁻¹ * ξ 0 ^ 2 + G⁻¹ * η ^ 2) -
            (v 0 * ξ 0 + v 1 * η) ^ 2 = (E * v 0 * η - G * v 1 * ξ 0) ^ 2 / (E * G) := by
          field_simp
          ring
        have h3 : 0 ≤ (E * v 0 * η - G * v 1 * ξ 0) ^ 2 / (E * G) := by positivity
        linarith
      have h4 : 0 ≤ E * v 0 ^ 2 + G * v 1 ^ 2 := by positivity
      nlinarith
    rw [hξ]
    linarith

/-- **The Holmes–Thompson density does not feel the wind.** -/
theorem holmesThompsonDensityDir_ball {E G q : ℝ} (hE : 0 < E) (hq : q ^ 2 < G) :
    holmesThompsonDensityDir (ball E G q) = √E * √G := by
  have hG : 0 < G := by nlinarith [sq_nonneg q]
  have h1 : 0 < √E := Real.sqrt_pos.2 hE
  have h2 : 0 < √G := Real.sqrt_pos.2 hG
  rw [holmesThompsonDensityDir, coball_ball hE hq,
    volume_ellipse (Real.sqrt_pos.2 (inv_pos.2 hE)) (Real.sqrt_pos.2 (inv_pos.2 hG)) zero_le_one,
    ENNReal.toReal_ofReal (by positivity), Real.sqrt_inv, Real.sqrt_inv]
  field_simp

/-! ### Rim distances are unchanged -/

/-- A path whose height function `h ∘ γ` has derivative `h'`: its Randers length `∫ (σ + h')` is
its Riemannian length `∫ σ` plus the change of `h`. -/
theorem length_eq {σ hγ h' : ℝ → ℝ} {a b : ℝ} (hd : ∀ t ∈ uIcc a b, HasDerivAt hγ (h' t) t)
    (hσ : IntervalIntegrable σ volume a b) (hh : IntervalIntegrable h' volume a b) :
    ∫ t in a..b, (σ t + h' t) = (∫ t in a..b, σ t) + (hγ b - hγ a) := by
  rw [intervalIntegral.integral_add hσ hh, intervalIntegral.integral_eq_sub_of_hasDerivAt hd hh]

/-- **No rim distance changes.** A path that starts and ends on the rim, where `h = 0`, has equal
Randers and Riemannian length. -/
theorem length_eq_of_rim {σ hγ h' : ℝ → ℝ} {a b : ℝ}
    (hd : ∀ t ∈ uIcc a b, HasDerivAt hγ (h' t) t)
    (hσ : IntervalIntegrable σ volume a b) (hh : IntervalIntegrable h' volume a b)
    (ha : hγ a = 0) (hb : hγ b = 0) : ∫ t in a..b, (σ t + h' t) = ∫ t in a..b, σ t := by
  rw [length_eq hd hσ hh, ha, hb]; ring

/-! ### The hemisphere in latitude coordinates: collapse to zero -/

/-- Busemann area of the round hemisphere `cos² φ dθ² + dφ²` with the wind `s dφ`. -/
def busemannAreaLat (s : ℝ) : ℝ :=
  ∫ φ in (0 : ℝ)..(Real.pi / 2), ∫ _θ in (0 : ℝ)..(2 * Real.pi),
    busemannDensity (ball (Real.cos φ ^ 2) 1 s)

/-- Holmes–Thompson area of the same metric. -/
def holmesThompsonAreaLat (s : ℝ) : ℝ :=
  ∫ φ in (0 : ℝ)..(Real.pi / 2), ∫ _θ in (0 : ℝ)..(2 * Real.pi),
    holmesThompsonDensityDir (ball (Real.cos φ ^ 2) 1 s)

theorem cos_pos_of_mem {φ : ℝ} (h : φ ∈ uIoc 0 (Real.pi / 2)) (hne : φ ≠ Real.pi / 2) :
    0 < Real.cos φ := by
  rw [uIoc_of_le (by positivity)] at h
  exact Real.cos_pos_of_mem_Ioo ⟨by linarith [h.1, Real.pi_pos], lt_of_le_of_ne h.2 hne⟩

theorem ae_ne (x : ℝ) : ∀ᵐ y : ℝ, y ≠ x := by
  rw [ae_iff]; simp

/-- **Busemann area with a wind of constant strength `s`** along the meridians. -/
theorem busemannAreaLat_eq {s : ℝ} (hs : s ^ 2 < 1) :
    busemannAreaLat s = 2 * Real.pi * √(1 - s ^ 2) ^ 3 := by
  have h : busemannAreaLat s = ∫ φ in (0 : ℝ)..(Real.pi / 2),
      2 * Real.pi * √(1 - s ^ 2) ^ 3 * Real.cos φ := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [ae_ne (Real.pi / 2)] with φ hne hφ
    have hc := cos_pos_of_mem hφ hne
    rw [busemannDensity_ball (by positivity) hs, Real.sqrt_sq hc.le,
      intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [h, intervalIntegral.integral_const_mul, integral_cos]
  simp

/-- The Holmes–Thompson area is `2π` for every wind. -/
theorem holmesThompsonAreaLat_eq {s : ℝ} (hs : s ^ 2 < 1) :
    holmesThompsonAreaLat s = 2 * Real.pi := by
  have h : holmesThompsonAreaLat s = ∫ φ in (0 : ℝ)..(Real.pi / 2), 2 * Real.pi * Real.cos φ := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [ae_ne (Real.pi / 2)] with φ hne hφ
    have hc := cos_pos_of_mem hφ hne
    rw [holmesThompsonDensityDir_ball (by positivity) hs, Real.sqrt_sq hc.le,
      intervalIntegral.integral_const, smul_eq_mul]
    simp
  rw [h, intervalIntegral.integral_const_mul, integral_cos]
  simp

/-- **Collapse.** Non-reversible Finsler metrics on the hemisphere, all with the rim distances of
the round one, have arbitrarily small Busemann area. The Holmes–Thompson area is always `2π`. -/
theorem exists_busemannAreaLat_lt {ε : ℝ} (hε : 0 < ε) :
    ∃ s, 0 < s ∧ s < 1 ∧ busemannAreaLat s < ε ∧ holmesThompsonAreaLat s = 2 * Real.pi := by
  have hcont : Continuous fun s : ℝ => 2 * Real.pi * √(1 - s ^ 2) ^ 3 := by fun_prop
  have h0 : Tendsto (fun s : ℝ => 2 * Real.pi * √(1 - s ^ 2) ^ 3) (𝓝[<] 1) (𝓝 0) := by
    have := (hcont.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Iio 1))
    simpa using this
  have h1 : ∀ᶠ s : ℝ in 𝓝[<] 1, 0 < s := by
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with s hs using hs.1
  obtain ⟨s, hlt, hpos, hs1⟩ := ((h0.eventually (gt_mem_nhds hε)).and
    (h1.and self_mem_nhdsWithin)).exists
  have hs : s ^ 2 < 1 := by nlinarith [show s < 1 from hs1]
  exact ⟨s, hpos, hs1, by rwa [busemannAreaLat_eq hs], holmesThompsonAreaLat_eq hs⟩

/-! ### The hemisphere in height coordinates: a smooth wind -/

/-- Busemann area of the round hemisphere `(1 - z²) dθ² + dz² / (1 - z²)` with the wind `s dz`. The
function `h = s z` is smooth on the whole hemisphere and vanishes on the rim. -/
def busemannAreaHeight (s : ℝ) : ℝ :=
  ∫ z in (0 : ℝ)..1, ∫ _θ in (0 : ℝ)..(2 * Real.pi),
    busemannDensity (ball (1 - z ^ 2) (1 / (1 - z ^ 2)) s)

/-- The integrand after computing the density. -/
def heightProfile (s z : ℝ) : ℝ := √(1 - s ^ 2 * (1 - z ^ 2)) ^ 3

theorem continuous_heightProfile : Continuous (Function.uncurry heightProfile) := by
  unfold heightProfile Function.uncurry
  fun_prop

theorem busemannAreaHeight_eq {s : ℝ} (hs : s ^ 2 < 1) :
    busemannAreaHeight s = 2 * Real.pi * ∫ z in (0 : ℝ)..1, heightProfile s z := by
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [ae_ne 1] with z hne hz
  rw [uIoc_of_le zero_le_one] at hz
  have hz1 : z < 1 := lt_of_le_of_ne hz.2 hne
  have hE : 0 < 1 - z ^ 2 := by nlinarith [hz.1]
  have hq : s ^ 2 < 1 / (1 - z ^ 2) := by
    rw [lt_div_iff₀ hE]
    nlinarith [sq_nonneg s, sq_nonneg z, mul_nonneg (sq_nonneg s) (sq_nonneg z)]
  have e : 1 / (1 - z ^ 2) - s ^ 2 = (1 - s ^ 2 * (1 - z ^ 2)) / (1 - z ^ 2) := by field_simp
  have hs' : 0 < √(1 - z ^ 2) := Real.sqrt_pos.2 hE
  rw [busemannDensity_ball hE hq, intervalIntegral.integral_const, smul_eq_mul, sub_zero, e,
    Real.sqrt_div' _ hE.le, heightProfile]
  congr 1
  have e2 : 1 - z ^ 2 = √(1 - z ^ 2) ^ 2 := (Real.sq_sqrt hE.le).symm
  rw [show √(1 - z ^ 2) * (√(1 - s ^ 2 * (1 - z ^ 2)) / √(1 - z ^ 2)) ^ 3 / (1 / (1 - z ^ 2)) =
    √(1 - z ^ 2) * (√(1 - s ^ 2 * (1 - z ^ 2)) / √(1 - z ^ 2)) ^ 3 * √(1 - z ^ 2) ^ 2 by
      rw [← e2]; field_simp]
  field_simp

/-- **A smooth non-reversible filling with Busemann area below the hemisphere.** -/
theorem busemannAreaHeight_lt {s : ℝ} (h0 : 0 < s) (h1 : s < 1) :
    busemannAreaHeight s < 2 * Real.pi := by
  have hs : s ^ 2 < 1 := by nlinarith
  have hc : Continuous (heightProfile s) :=
    continuous_heightProfile.comp (by fun_prop : Continuous fun z : ℝ => (s, z))
  have hle : ∀ z ∈ Ioc (0 : ℝ) 1, heightProfile s z ≤ 1 := fun z hz => by
    have hz2 : 0 ≤ 1 - z ^ 2 := by nlinarith [hz.1, hz.2]
    have h2 : √(1 - s ^ 2 * (1 - z ^ 2)) ≤ 1 :=
      Real.sqrt_le_one.2 (by nlinarith [mul_nonneg (sq_nonneg s) hz2])
    exact pow_le_one₀ (Real.sqrt_nonneg _) h2
  have hlt : heightProfile s 0 < 1 := by
    have h2 : √(1 - s ^ 2 * (1 - 0 ^ 2)) < 1 := by
      have h5 := Real.sqrt_lt_sqrt (show 0 ≤ 1 - s ^ 2 * (1 - 0 ^ 2) by nlinarith)
        (show 1 - s ^ 2 * (1 - 0 ^ 2) < 1 by nlinarith [pow_pos h0 2])
      rwa [Real.sqrt_one] at h5
    exact pow_lt_one₀ (Real.sqrt_nonneg _) h2 (by norm_num)
  have h3 : ∫ z in (0 : ℝ)..1, heightProfile s z < ∫ _z in (0 : ℝ)..1, (1 : ℝ) :=
    intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt zero_lt_one
      hc.continuousOn continuousOn_const hle ⟨0, by simp, hlt⟩
  rw [busemannAreaHeight_eq hs]
  have h4 : ∫ _z in (0 : ℝ)..1, (1 : ℝ) = 1 := by simp
  rw [h4] at h3
  nlinarith [Real.pi_pos]

/-- **A quarter of the hemisphere is left** in the limit of the smooth wind `s dz`, `s → 1`. -/
theorem tendsto_busemannAreaHeight :
    Tendsto busemannAreaHeight (𝓝[<] 1) (𝓝 (Real.pi / 2)) := by
  have hc : Continuous fun s : ℝ => 2 * Real.pi * ∫ z in (0 : ℝ)..1, heightProfile s z :=
    continuous_const.mul
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        continuous_heightProfile 0 1)
  have hval : 2 * Real.pi * ∫ z in (0 : ℝ)..1, heightProfile 1 z = Real.pi / 2 := by
    have h : ∫ z in (0 : ℝ)..1, heightProfile 1 z = ∫ z in (0 : ℝ)..1, z ^ 3 := by
      refine intervalIntegral.integral_congr fun z hz => ?_
      rw [uIcc_of_le zero_le_one] at hz
      simp only [heightProfile]
      rw [show 1 - (1 : ℝ) ^ 2 * (1 - z ^ 2) = z ^ 2 by ring, Real.sqrt_sq hz.1]
    rw [h, integral_pow]
    norm_num
    ring
  have h := (hc.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Iio 1))
  rw [hval] at h
  refine h.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with s hs
  exact (busemannAreaHeight_eq (by nlinarith [hs.1, hs.2])).symm

end RandersCollapse

end

end
