/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.RiemannianPairArea
public import GromovFillingArea.StabilityTile

/-!
# Stability of the hemisphere among fillings of any genus

Suppose that every point of an isometric filling `M` of the circle has a partner on the round
hemisphere with the same distances to the rim, up to `ε` (`ProfileClose F ε`). Then the area of
`M` is at least `2π - 78 ε^(2/3)`.

* `metric_stability`: for every compact metric filling `M`, with `μH[2]` as the area.
* `riemannian_stability`: for every compact `C¹` surface `M` with a continuous Riemannian metric,
  of any genus, with the Riemannian area `(π/4) μH[2]`.
* `metric_of_exact_profiles`, `riemannian_of_exact_profiles`: for `ε = 0` the area is at least
  `2π`, the area of the hemisphere.

The proof cuts the hemisphere into dyadic height bands `(2^-(k+1), 2^-k]`, and cuts band `k` into
`⌈9/(4 δ) (8/5)^k⌉` equal sectors, where `δ = ε^(1/3)`. In each tile the area is measured with the
distances to two rim points a quarter turn apart, chosen for that tile. The bound is positive for
`ε < 0.022`, and it exceeds `5.917` for `ε ≤ 3 · 10⁻⁴`. The constant `78` is close to what this
choice of tiles gives; it is not the best possible.
-/

open MeasureTheory Metric Set Real
open scoped ENNReal NNReal

@[expose] public section

noncomputable section

namespace Stability

/-! ### One tile and one band -/

/-- The part of the arcsine used in the band `(w, 2w]`, for `w = 2^-(k+1)`. -/
def arcPart (k : ℕ) : ℝ := 1.155 * (1 / 2) ^ (k + 1) + if k = 0 then 0.47 else 0

theorem arcsin_sub_le {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1 / 2) :
    arcsin y - arcsin x ≤ 1.155 * (y - x) := by
  have hd : ∀ t ∈ interior (Icc (0 : ℝ) (1 / 2)), deriv arcsin t ≤ 1.155 := fun t ht => by
    rw [interior_Icc] at ht
    rw [deriv_arcsin]
    have h1 : 0.866 ≤ √(1 - t ^ 2) := le_sqrt_of_sq_le (by nlinarith [ht.1, ht.2])
    calc 1 / √(1 - t ^ 2) ≤ 1 / 0.866 := by gcongr
      _ ≤ 1.155 := by norm_num
  have hdiff : DifferentiableOn ℝ arcsin (interior (Icc (0 : ℝ) (1 / 2))) := fun t ht => by
    rw [interior_Icc] at ht
    exact (hasDerivAt_arcsin (by linarith [ht.1]) (by linarith [ht.2])).differentiableAt
      |>.differentiableWithinAt
  exact (convex_Icc (0 : ℝ) (1 / 2)).image_sub_le_mul_sub_of_deriv_le
    continuous_arcsin.continuousOn hdiff hd x ⟨hx, hxy.trans hy⟩ y ⟨hx.trans hxy, hy⟩ hxy

theorem arcsin_band_le (k : ℕ) :
    arcsin (2 * (1 / 2) ^ (k + 1)) - arcsin ((1 / 2) ^ (k + 1)) ≤ arcPart k := by
  unfold arcPart
  rcases Nat.eq_zero_or_pos k with h | h
  · subst h
    have h1 : arcsin (1 / 2) = π / 6 := by
      rw [← sin_pi_div_six]
      exact arcsin_sin (by linarith [pi_pos]) (by linarith [pi_pos])
    norm_num
    rw [h1]
    linarith [pi_lt_d4]
  · have hw : (1 / 2 : ℝ) ^ (k + 1) ≤ 1 / 4 := by
      calc (1 / 2 : ℝ) ^ (k + 1) ≤ (1 / 2) ^ 2 :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        _ = _ := by norm_num
    have h0 : (0 : ℝ) < (1 / 2) ^ (k + 1) := by positivity
    have := arcsin_sub_le h0.le (by linarith : _ ≤ 2 * (1 / 2 : ℝ) ^ (k + 1)) (by linarith)
    rw [ite_eq_right h.ne']
    linarith

/-- The area seen in one tile of the band `(w, 2w]`. -/
theorem tile_bound {w ε ϑ r A : ℝ} (hw : 0 < w) (hw' : w ≤ 1 / 2) (hϑ : 0 ≤ ϑ)
    (hϑ' : ϑ ≤ π / 2) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hε : 0 < ε) (hεw : ε ≤ 0.092 * w)
    (hA : arcsin (2 * w) - arcsin w ≤ A) :
    ENNReal.ofReal (2 * ϑ * w - 2 * ϑ * (4.26 + 3.17 * r) * ε - 5.8 * ε * A - ϑ ^ 3 / (6 * w)) ≤
      volume (rimChart '' tileSet (w + (2.16 + 1.75 * r) * ε) (2 * w - (2.1 + 1.415 * r) * ε) ϑ
        (2.9 * ε)) := by
  have hrε : 0 ≤ r * ε := by positivity
  have hrε' : r * ε ≤ ε := mul_le_of_le_one_left hε.le hr1
  have ha : w ≤ w + (2.16 + 1.75 * r) * ε := le_add_of_nonneg_right (by positivity)
  have hb : 2 * w - (2.1 + 1.415 * r) * ε < 2 * w := sub_lt_self _ (by positivity)
  have hab : w + (2.16 + 1.75 * r) * ε ≤ 2 * w - (2.1 + 1.415 * r) * ε := by linarith
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) (volume_rimChart_image_ge (hw.trans_le ha) hab
    (by linarith) hϑ hϑ' (by positivity))
  have h1 := monotone_arcsin ha
  have h2 := monotone_arcsin hb.le
  have h3 : 2 * (2.9 * ε) * (arcsin (2 * w - (2.1 + 1.415 * r) * ε) -
      arcsin (w + (2.16 + 1.75 * r) * ε)) ≤ 2 * (2.9 * ε) * A := by
    gcongr
    linarith
  have h4 : 1 / (w + (2.16 + 1.75 * r) * ε) - 1 / (2 * w - (2.1 + 1.415 * r) * ε) ≤
      1 / w - 1 / (2 * w) := by
    have hb0 : 0 < 2 * w - (2.1 + 1.415 * r) * ε := by linarith
    exact sub_le_sub (one_div_le_one_div_of_le hw ha) (one_div_le_one_div_of_le hb0 hb.le)
  have h5 : ϑ ^ 3 / 3 * (1 / (w + (2.16 + 1.75 * r) * ε) -
      1 / (2 * w - (2.1 + 1.415 * r) * ε)) ≤ ϑ ^ 3 / 3 * (1 / w - 1 / (2 * w)) := by gcongr
  have e : ϑ ^ 3 / 3 * (1 / w - 1 / (2 * w)) = ϑ ^ 3 / (6 * w) := by
    field_simp
    ring
  rw [e] at h5
  have h6 : 0 ≤ ϑ * (r * ε) := by positivity
  linarith

/-- The number of sectors in band `k`. -/
def sectors (δ : ℝ) (k : ℕ) : ℕ := ⌈9 / 4 / δ * (8 / 5) ^ k⌉₊

/-- The ratio of the sector width to the height in band `k`, slightly rounded up. -/
def ratio (δ : ℝ) (k : ℕ) : ℝ := 2.7926 * δ * (5 / 4) ^ k

theorem le_sectors (δ : ℝ) (k : ℕ) : 9 / 4 / δ * (8 / 5) ^ k ≤ sectors δ k := Nat.le_ceil _

theorem sectors_le {δ : ℝ} (hδ : 0 < δ) (k : ℕ) :
    (sectors δ k : ℝ) ≤ 9 / 4 / δ * (8 / 5) ^ k + 1 :=
  (Nat.ceil_lt_add_one (by positivity)).le

theorem eight_le_sectors {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 0.284) (k : ℕ) :
    (8 : ℝ) ≤ sectors δ k := by
  have h2 : (1 : ℝ) ≤ (8 / 5) ^ k := one_le_pow₀ (by norm_num)
  have h3 : (7 : ℝ) < 9 / 4 / δ := by
    rw [lt_div_iff₀ hδ]
    linarith
  have h4 : ((7 : ℕ) : ℝ) < sectors δ k := by
    refine lt_of_lt_of_le ?_ (le_sectors δ k)
    push_cast
    nlinarith
  have h5 : 8 ≤ sectors δ k := Nat.succ_le_of_lt (by exact_mod_cast h4)
  exact_mod_cast h5

/-- The loss in band `k`: height errors, longitude errors, Jacobian. -/
def bandLoss (δ : ℝ) (k : ℕ) : ℝ :=
  6.2832 * (4.26 + 3.17 * ratio δ k) * δ ^ 3 +
    5.8 * δ ^ 2 * ((9 / 4 * (8 / 5) ^ k + δ) * arcPart k) + 2.042 * δ ^ 2 * (25 / 32) ^ k

theorem arcPart_nonneg (k : ℕ) : 0 ≤ arcPart k := by
  unfold arcPart
  split_ifs <;> positivity

/-- The area seen in the whole band `k`. -/
theorem band_bound {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 0.284) (k : ℕ) :
    2 * π * (1 / 2) ^ (k + 1) - bandLoss δ k ≤
      sectors δ k * (2 * (π / sectors δ k) * (1 / 2) ^ (k + 1) -
        2 * (π / sectors δ k) * (4.26 + 3.17 * ratio δ k) * δ ^ 3 - 5.8 * δ ^ 3 * arcPart k -
        (π / sectors δ k) ^ 3 / (6 * (1 / 2) ^ (k + 1))) := by
  have hπ := pi_pos
  have hπ4 := pi_lt_d4
  have hm : (0 : ℝ) < sectors δ k := by linarith [eight_le_sectors hδ hδ' k]
  have h1 := le_sectors δ k
  have h2 := sectors_le hδ k
  have hA := arcPart_nonneg k
  have hR : 0 ≤ ratio δ k := by unfold ratio; positivity
  have e1 : (25 / 32 : ℝ) ^ k * (((8 / 5) ^ k) ^ 2 * (1 / 2) ^ k) = 1 := by
    rw [← pow_mul, mul_comm k 2, pow_mul, ← mul_pow, ← mul_pow]
    norm_num
  unfold bandLoss
  rw [pow_succ (1 / 2 : ℝ) k]
  have hx : (0 : ℝ) < (8 / 5) ^ k := by positivity
  have hy : (0 : ℝ) < (1 / 2) ^ k := by positivity
  have hq : (25 / 32 : ℝ) ^ k = 1 / (((8 / 5) ^ k) ^ 2 * (1 / 2) ^ k) := by
    rw [eq_div_iff (by positivity), e1]
  rw [hq]
  generalize (8 / 5 : ℝ) ^ k = x at *
  generalize (1 / 2 : ℝ) ^ k = y at *
  generalize (sectors δ k : ℝ) = m at *
  generalize arcPart k = A at *
  generalize ratio δ k = R at *
  have hπ3 : π ^ 3 ≤ 31.007 := by
    calc π ^ 3 ≤ 3.1416 ^ 3 := pow_le_pow_left₀ hπ.le hπ4.le 3
      _ ≤ _ := by norm_num
  have a1 : π ^ 3 / (m ^ 2 * (6 * (y * (1 / 2)))) ≤ 2.042 * δ ^ 2 * (1 / (x ^ 2 * y)) := by
    have h3 : (9 / 4 / δ * x) ^ 2 ≤ m ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
    calc _ ≤ 31.007 / ((9 / 4 / δ * x) ^ 2 * (6 * (y * (1 / 2)))) := by gcongr
      _ = 31.007 * 16 / 243 * δ ^ 2 * (1 / (x ^ 2 * y)) := by field_simp; norm_num
      _ ≤ _ := by gcongr; norm_num
  have a2 : 5.8 * δ ^ 3 * (m * A) ≤ 5.8 * δ ^ 2 * ((9 / 4 * x + δ) * A) := by
    calc _ ≤ 5.8 * δ ^ 3 * ((9 / 4 / δ * x + 1) * A) := by gcongr
      _ = _ := by field_simp
  have a3 : 2 * π * (4.26 + 3.17 * R) * δ ^ 3 ≤ 6.2832 * (4.26 + 3.17 * R) * δ ^ 3 := by
    gcongr
    linarith
  have e : m * (2 * (π / m) * (y * (1 / 2)) - 2 * (π / m) * (4.26 + 3.17 * R) * δ ^ 3 -
      5.8 * δ ^ 3 * A - (π / m) ^ 3 / (6 * (y * (1 / 2)))) =
      2 * π * (y * (1 / 2)) - 2 * π * (4.26 + 3.17 * R) * δ ^ 3 - 5.8 * δ ^ 3 * (m * A) -
      π ^ 3 / (m ^ 2 * (6 * (y * (1 / 2)))) := by
    field_simp
  rw [e]
  linarith

/-! ### All bands -/

theorem geom_sum_le {q : ℝ} (h0 : 0 ≤ q) (h1 : q < 1) (K : ℕ) :
    ∑ k ∈ Finset.range K, q ^ k ≤ 1 / (1 - q) := by
  rw [le_div_iff₀ (by linarith), geom_sum_mul_neg]
  linarith [pow_nonneg h0 K]

theorem sum_half (K : ℕ) :
    ∑ k ∈ Finset.range K, (1 / 2 : ℝ) ^ (k + 1) = 1 - (1 / 2) ^ K := by
  induction K with
  | zero => simp
  | succ K ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring

/-- A sum `p/δ² + B δ + D δ²` is convex in `δ`, so it is enough to bound it at two endpoints. -/
theorem window {p B D C lo hi δ : ℝ} (hp : 0 ≤ p) (hD : 0 ≤ D) (h0 : 0 < lo)
    (h1 : lo ≤ δ) (h2 : δ ≤ hi) (hlo : p / lo ^ 2 + B * lo + D * lo ^ 2 ≤ C)
    (hhi : p / hi ^ 2 + B * hi + D * hi ^ 2 ≤ C) : p + B * δ ^ 3 + D * δ ^ 4 ≤ C * δ ^ 2 := by
  have hδ : 0 < δ := h0.trans_le h1
  have c1 : ConvexOn ℝ (Ioi 0) fun x : ℝ => p * x ^ (-2 : ℤ) := (convexOn_zpow (-2)).smul hp
  have c2 : ConvexOn ℝ (Ioi 0) fun x : ℝ => B * x :=
    (LinearMap.mulLeft ℝ B).convexOn (convex_Ioi 0)
  have c3 : ConvexOn ℝ (Ioi 0) fun x : ℝ => D * x ^ 2 :=
    ((convexOn_pow 2).subset Ioi_subset_Ici_self (convex_Ioi 0)).smul hD
  have h := ((c1.add c2).add c3).le_max_of_mem_Icc (mem_Ioi.2 h0)
    (mem_Ioi.2 (hδ.trans_le h2)) ⟨h1, h2⟩
  have e : ∀ x : ℝ, x ^ (-2 : ℤ) = 1 / x ^ 2 := fun x => by
    rw [zpow_neg, one_div]; norm_cast
  simp only [Pi.add_apply, e, mul_one_div] at h
  have h3 := h.trans (max_le hlo hhi)
  have h4 := mul_le_mul_of_nonneg_right h3 (sq_nonneg δ)
  calc _ = (p / δ ^ 2 + B * δ + D * δ ^ 2) * δ ^ 2 := by field_simp
    _ ≤ _ := h4

/-- Coefficient of `δ²` in the loss of band `k`. -/
def cA (k : ℕ) : ℝ := 13.05 * ((8 / 5) ^ k * arcPart k) + 2.042 * (25 / 32) ^ k

/-- Coefficient of `δ³` in the loss of band `k`. -/
def cB (k : ℕ) : ℝ := 26.766432 + 5.8 * arcPart k

/-- Coefficient of `δ⁴` in the loss of band `k`. -/
def cD (k : ℕ) : ℝ := 55.63 * (5 / 4) ^ k

theorem bandLoss_le {δ : ℝ} (hδ : 0 < δ) (k : ℕ) :
    bandLoss δ k ≤ cA k * δ ^ 2 + cB k * δ ^ 3 + cD k * δ ^ 4 := by
  unfold bandLoss ratio cA cB cD
  have h : 0 ≤ (5 / 4 : ℝ) ^ k * δ ^ 4 := by positivity
  nlinarith

theorem sum_bandLoss_le {δ : ℝ} (hδ : 0 < δ) (K : ℕ) :
    ∑ k ∈ Finset.range K, bandLoss δ k ≤ (∑ k ∈ Finset.range K, cA k) * δ ^ 2 +
      (∑ k ∈ Finset.range K, cB k) * δ ^ 3 + (∑ k ∈ Finset.range K, cD k) * δ ^ 4 := by
  rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun k _ => bandLoss_le hδ k

/-- The total loss with `L + 1` bands, for `δ` in a short interval. -/
theorem window_case {δ lo hi : ℝ} {L : ℕ} (hδ : 0 < δ)
    (h1 : 2 ^ L * (2.7926 * δ) ^ 3 ≤ 1) (h2 : 1 < 2 ^ (L + 1) * (2.7926 * δ) ^ 3) (h0 : 0 < lo)
    (hlo : 2 ^ (L + 1) * (2.7926 * lo) ^ 3 ≤ 1) (hhi : 1 < 2 ^ L * (2.7926 * hi) ^ 3)
    (clo : 6.2832 * (1 / 2) ^ (L + 1) / lo ^ 2 + (∑ k ∈ Finset.range (L + 1), cB k) * lo +
      (∑ k ∈ Finset.range (L + 1), cD k) * lo ^ 2 ≤ 78 - ∑ k ∈ Finset.range (L + 1), cA k)
    (chi : 6.2832 * (1 / 2) ^ (L + 1) / hi ^ 2 + (∑ k ∈ Finset.range (L + 1), cB k) * hi +
      (∑ k ∈ Finset.range (L + 1), cD k) * hi ^ 2 ≤ 78 - ∑ k ∈ Finset.range (L + 1), cA k) :
    6.2832 * (1 / 2) ^ (L + 1) + ∑ k ∈ Finset.range (L + 1), bandLoss δ k ≤ 78 * δ ^ 2 := by
  have a1 : lo ≤ δ := by
    by_contra h
    push Not at h
    have : 2 ^ (L + 1) * (2.7926 * δ) ^ 3 ≤ 2 ^ (L + 1) * (2.7926 * lo) ^ 3 := by gcongr
    linarith
  have a2 : δ ≤ hi := by
    by_contra h
    push Not at h
    have hhi0 : 0 < 2.7926 * hi := by
      by_contra h'
      push Not at h'
      have : (2.7926 * hi) ^ 3 ≤ 0 := Odd.pow_nonpos (by decide) h'
      have : 2 ^ L * (2.7926 * hi) ^ 3 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) this
      linarith
    have : 2 ^ L * (2.7926 * hi) ^ 3 ≤ 2 ^ L * (2.7926 * δ) ^ 3 := by gcongr
    linarith
  have hD : 0 ≤ ∑ k ∈ Finset.range (L + 1), cD k :=
    Finset.sum_nonneg fun k _ => by unfold cD; positivity
  have h := window (by positivity) hD h0 a1 a2 clo chi
  linarith [sum_bandLoss_le hδ (L + 1)]

theorem sum_arcPart (K : ℕ) :
    ∑ k ∈ Finset.range (K + 1), arcPart k = 1.155 * (1 - (1 / 2) ^ (K + 1)) + 0.47 := by
  induction K with
  | zero => norm_num [arcPart]
  | succ K ih =>
    rw [Finset.sum_range_succ, ih, arcPart, ite_eq_right K.succ_ne_zero, pow_succ _ (K + 1)]
    ring

theorem sum_sectors_arcPart (K : ℕ) : ∑ k ∈ Finset.range (K + 1), (8 / 5) ^ k * arcPart k =
    0.5775 * ∑ k ∈ Finset.range (K + 1), (4 / 5) ^ k + 0.47 := by
  induction K with
  | zero => norm_num [arcPart]
  | succ K ih =>
    have e : (4 / 5 : ℝ) ^ (K + 1) = (8 / 5) ^ (K + 1) * (1 / 2) ^ (K + 1) := by
      rw [← mul_pow]; norm_num
    rw [Finset.sum_range_succ, ih, arcPart, ite_eq_right K.succ_ne_zero,
      Finset.sum_range_succ _ (K + 1), e, pow_succ (1 / 2 : ℝ) (K + 1)]
    ring

theorem cube_le_two_pow {L : ℕ} (hL : 9 ≤ L) : (L + 1) ^ 3 ≤ 2 * 2 ^ L := by
  induction L, hL using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [pow_succ 2 n]
    have h1 : 9 * 9 * n ≤ n * n * n := by gcongr
    nlinarith

theorem ratio_le_one {δ : ℝ} (hδ : 0 < δ) {L k : ℕ} (h1 : 2 ^ L * (2.7926 * δ) ^ 3 ≤ 1)
    (hk : k ≤ L) : ratio δ k ≤ 1 := by
  have h : ratio δ k ^ 3 ≤ 1 := by
    calc ratio δ k ^ 3 = (125 / 64) ^ k * (2.7926 * δ) ^ 3 := by
          rw [ratio, mul_pow, ← pow_mul, mul_comm k 3, pow_mul]; norm_num; ring
      _ ≤ 2 ^ k * (2.7926 * δ) ^ 3 := by gcongr; norm_num
      _ ≤ 2 ^ L * (2.7926 * δ) ^ 3 := by gcongr; norm_num
      _ ≤ 1 := h1
  by_contra hlt
  push Not at hlt
  exact absurd h (not_le.2 (one_lt_pow₀ hlt (by norm_num)))

/-- The total loss with many bands. -/
theorem many_bands {δ : ℝ} (hδ : 0 < δ) {L : ℕ} (hL : 9 ≤ L)
    (h1 : 2 ^ L * (2.7926 * δ) ^ 3 ≤ 1) (h2 : 1 < 2 ^ (L + 1) * (2.7926 * δ) ^ 3) :
    6.2832 * (1 / 2) ^ (L + 1) + ∑ k ∈ Finset.range (L + 1), bandLoss δ k ≤ 78 * δ ^ 2 := by
  have g1 := geom_sum_le (q := 4 / 5) (by norm_num) (by norm_num) (L + 1)
  have g2 := geom_sum_le (q := 25 / 32) (by norm_num) (by norm_num) (L + 1)
  have hA : ∑ k ∈ Finset.range (L + 1), cA k ≤ 53.16 := by
    unfold cA
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sum_sectors_arcPart]
    norm_num at g1 g2 ⊢
    linarith
  have hB : ∑ k ∈ Finset.range (L + 1), cB k ≤ 26.77 * (L + 1) + 9.43 := by
    unfold cB
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_arcPart, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul]
    push_cast
    have : (0 : ℝ) < (1 / 2) ^ (L + 1) := by positivity
    have : (0 : ℝ) ≤ L := by positivity
    linarith
  have hD : (∑ k ∈ Finset.range (L + 1), cD k) * δ ≤ 99.61 := by
    have h3 := ratio_le_one hδ h1 le_rfl
    have e : ∑ k ∈ Finset.range (L + 1), (5 / 4 : ℝ) ^ k = 4 * ((5 / 4) ^ (L + 1) - 1) := by
      rw [geom_sum_eq (by norm_num)]; norm_num; ring
    unfold cD
    rw [← Finset.mul_sum, e, pow_succ]
    unfold ratio at h3
    linarith
  have hKδ : (L + 1) * δ ≤ 0.4513 := by
    by_contra h
    push Not at h
    have h3 : ((L : ℝ) + 1) ^ 3 ≤ 2 * 2 ^ L := by exact_mod_cast cube_le_two_pow hL
    have h4 : (0.4513 * 2.7926 : ℝ) ^ 3 < (((L : ℝ) + 1) * δ * 2.7926) ^ 3 := by gcongr
    have h5 : (((L : ℝ) + 1) * δ * 2.7926) ^ 3 ≤ 2 := by
      calc _ = ((L : ℝ) + 1) ^ 3 * (2.7926 * δ) ^ 3 := by ring
        _ ≤ 2 * 2 ^ L * (2.7926 * δ) ^ 3 := by gcongr
        _ ≤ 2 := by linarith
    norm_num at h4
    linarith
  have hδ' : δ ≤ 0.04513 := by
    have : (9 : ℝ) ≤ L := by exact_mod_cast hL
    nlinarith
  have ht : 6.2832 * (1 / 2) ^ (L + 1) ≤ 136.85 * δ ^ 3 := by
    have e : (1 / 2 : ℝ) ^ (L + 1) * 2 ^ (L + 1) = 1 := by rw [← mul_pow]; norm_num
    have h3 : (1 / 2 : ℝ) ^ (L + 1) * 1 ≤
        (1 / 2) ^ (L + 1) * (2 ^ (L + 1) * (2.7926 * δ) ^ 3) := by gcongr
    rw [← mul_assoc, e] at h3
    have : 0 < δ ^ 3 := by positivity
    nlinarith
  have q2 : 0 ≤ δ ^ 2 := by positivity
  have q3 : 0 ≤ δ ^ 3 := by positivity
  have a1 := mul_le_mul_of_nonneg_right hA q2
  have a2 := mul_le_mul_of_nonneg_right hB q3
  have a3 := mul_le_mul_of_nonneg_right hD q3
  have a4 := mul_le_mul_of_nonneg_right hKδ q2
  have a5 := mul_le_mul_of_nonneg_right hδ' q2
  have h := sum_bandLoss_le hδ (L + 1)
  linarith

/-- A good number of bands exists. -/
theorem exists_bands {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 0.284) :
    ∃ K : ℕ, (∀ k < K, ratio δ k ≤ 1) ∧ δ ^ 3 ≤ 0.092 * (1 / 2) ^ K ∧
      6.2832 * (1 / 2) ^ K + ∑ k ∈ Finset.range K, bandLoss δ k ≤ 78 * δ ^ 2 := by
  have hx : 0 < (2.7926 * δ) ^ 3 := by positivity
  have hx1 : 2 * (2.7926 * δ) ^ 3 ≤ 1 := by
    have : (2.7926 * δ) ^ 3 ≤ (2.7926 * 0.284) ^ 3 := by gcongr
    norm_num at this
    linarith
  obtain ⟨L, h1, h2⟩ := exists_nat_pow_near (x := 1 / (2.7926 * δ) ^ 3) (y := 2)
    (by rw [le_div_iff₀ hx]; linarith) one_lt_two
  rw [le_div_iff₀ hx] at h1
  rw [div_lt_iff₀ hx] at h2
  refine ⟨L + 1, fun k hk => ratio_le_one hδ h1 (Nat.lt_succ_iff.1 hk), ?_, ?_⟩
  · have e : (1 / 2 : ℝ) ^ L * 2 ^ L = 1 := by rw [← mul_pow]; norm_num
    have h3 : (1 / 2 : ℝ) ^ L * (2 ^ L * (2.7926 * δ) ^ 3) ≤ (1 / 2) ^ L * 1 := by gcongr
    rw [← mul_assoc, e] at h3
    rw [pow_succ (1 / 2 : ℝ)]
    have : 0 < δ ^ 3 := by positivity
    have e3 : (2.7926 * δ) ^ 3 = 2.7926 ^ 3 * δ ^ 3 := by ring
    rw [e3] at h3
    norm_num at h3 ⊢
    linarith
  rcases le_or_gt 9 L with h9 | h9
  · exact many_bands hδ h9 h1 h2
  have hL : 1 ≤ L := by
    by_contra h
    have : L = 0 := by omega
    subst this
    norm_num at h2 hx1
    linarith
  interval_cases L
  · exact window_case (lo := 0.22558) (hi := 0.28422) hδ h1 h2 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num [Finset.sum_range_succ, cA, cB, cD, arcPart])
      (by norm_num [Finset.sum_range_succ, cA, cB, cD, arcPart])
  · exact window_case (lo := 0.17904) (hi := 0.22559) hδ h1 h2 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num [Finset.sum_range_succ, cA, cB, cD, arcPart])
      (by norm_num [Finset.sum_range_succ, cA, cB, cD, arcPart])
  · exact window_case (lo := 0.1421) (hi := 0.17905) hδ h1 h2 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num [Finset.sum_range_succ, cA, cB, cD, arcPart])
      (by norm_num [Finset.sum_range_succ, cA, cB, cD, arcPart])
  · exact window_case (lo := 0.11279) (hi := 0.14211) hδ h1 h2 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num [Finset.sum_range_succ, cA, cB, cD, arcPart])
      (by norm_num [Finset.sum_range_succ, cA, cB, cD, arcPart])
  · exact window_case (lo := 0.08952) (hi := 0.1128) hδ h1 h2 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num [Finset.sum_range_succ, cA, cB, cD, arcPart])
      (by norm_num [Finset.sum_range_succ, cA, cB, cD, arcPart])
  · exact window_case (lo := 0.07105) (hi := 0.08953) hδ h1 h2 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num [Finset.sum_range_succ, cA, cB, cD, arcPart])
      (by norm_num [Finset.sum_range_succ, cA, cB, cD, arcPart])
  · exact window_case (lo := 0.05639) (hi := 0.07106) hδ h1 h2 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num [Finset.sum_range_succ, cA, cB, cD, arcPart])
      (by norm_num [Finset.sum_range_succ, cA, cB, cD, arcPart])
  · exact window_case (lo := 0.04476) (hi := 0.0564) hδ h1 h2 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num [Finset.sum_range_succ, cA, cB, cD, arcPart])
      (by norm_num [Finset.sum_range_succ, cA, cB, cD, arcPart])

/-! ### The pieces of the filling -/

variable {M : Type*} [MetricSpace M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]

/-- The midpoint of sector `i` among `m` equal sectors of `(-π, π]`. -/
def mid (m i : ℕ) : ℝ := -π + (2 * i + 1) * (π / m)

/-- The piece of the filling for band `k` and sector `i`. -/
def tilePiece (F : IsometricFilling M) (δ : ℝ) (K : ℕ)
    (q : Σ k : Fin K, Fin (sectors δ k)) : Set M :=
  piece F ((1 / 2) ^ ((q.1 : ℕ) + 1)) ((1 / 2) ^ (q.1 : ℕ))
    (mid (sectors δ q.1) q.2 - π / sectors δ q.1) (mid (sectors δ q.1) q.2 + π / sectors δ q.1)

theorem disjoint_piece_of_lt {m i j : ℕ} (h : i < j) {x : ℝ}
    (hi : x ≤ mid m i + π / m) (hj : mid m j - π / m < x) : False := by
  have hij : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
  have : 0 ≤ π / (m : ℝ) := by positivity
  unfold mid at hi hj
  nlinarith

theorem disjoint_band_of_lt {k l : ℕ} (h : k < l) {x : ℝ}
    (hk : (1 / 2 : ℝ) ^ (k + 1) < x) (hl : x ≤ (1 / 2 : ℝ) ^ l) : False := by
  have : (1 / 2 : ℝ) ^ l ≤ (1 / 2) ^ (k + 1) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) h
  linarith

theorem pairwise_disjoint_tilePiece (F : IsometricFilling M) (δ : ℝ) (K : ℕ) :
    Pairwise (Function.onFun Disjoint (tilePiece F δ K)) := by
  rintro ⟨k, i⟩ ⟨l, j⟩ hne
  refine Set.disjoint_left.2 fun p hp hq => hne ?_
  obtain ⟨⟨a1, a2⟩, a3, a4⟩ := hp
  obtain ⟨⟨b1, b2⟩, b3, b4⟩ := hq
  have hkl : k = l := by
    rcases lt_trichotomy (k : ℕ) l with h | h | h
    · exact (disjoint_band_of_lt h a1 b2).elim
    · exact Fin.ext h
    · exact (disjoint_band_of_lt h b1 a2).elim
  subst hkl
  have hij : i = j := by
    rcases lt_trichotomy (i : ℕ) j with h | h | h
    · exact (disjoint_piece_of_lt h a4 b3).elim
    · exact Fin.ext h
    · exact (disjoint_piece_of_lt h b4 a3).elim
  rw [hij]

/-- One tile of the filling. Here `c` is a constant for which the pairs of distances do not
increase area: `c = 1` for metric spaces, `c = π/4` for Riemannian surfaces. -/
theorem tilePiece_area {F : IsometricFilling M} {δ : ℝ} (hF : ProfileClose F (δ ^ 3))
    (hδ : 0 < δ) (hδ' : δ ≤ 0.284) {K : ℕ} (hr : ∀ k < K, ratio δ k ≤ 1)
    (hK : δ ^ 3 ≤ 0.092 * (1 / 2) ^ K) {c : ℝ≥0∞}
    (hc : ∀ (φ : ℝ) (A : Set M), MeasurableSet A →
      volume ((fun p => (anc F φ p, anc F (φ + π / 2) p)) '' A) ≤ c * μH[2] A)
    (q : Σ k : Fin K, Fin (sectors δ k)) :
    ENNReal.ofReal (2 * (π / sectors δ q.1) * (1 / 2) ^ ((q.1 : ℕ) + 1) -
      2 * (π / sectors δ q.1) * (4.26 + 3.17 * ratio δ q.1) * δ ^ 3 -
      5.8 * δ ^ 3 * arcPart q.1 -
      (π / sectors δ q.1) ^ 3 / (6 * (1 / 2) ^ ((q.1 : ℕ) + 1))) ≤
      c * μH[2] (tilePiece F δ K q) := by
  obtain ⟨⟨k, hk⟩, ⟨i, hi⟩⟩ := q
  have hπ := pi_pos
  have hπ4 := pi_lt_d4
  have hm8 := eight_le_sectors hδ hδ' k
  have hm : (0 : ℝ) < sectors δ k := by linarith
  have hw : (0 : ℝ) < (1 / 2) ^ (k + 1) := by positivity
  have hw2 : (1 / 2 : ℝ) ^ (k + 1) ≤ 1 / 2 := by
    calc (1 / 2 : ℝ) ^ (k + 1) ≤ (1 / 2) ^ 1 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ = _ := pow_one _
  have hw3 : (1 / 2 : ℝ) ^ k = 2 * (1 / 2) ^ (k + 1) := by rw [pow_succ]; ring
  have hr0 : 0 ≤ ratio δ k := by unfold ratio; positivity
  have hϑ : π / (sectors δ k : ℝ) ≤ ratio δ k * (1 / 2) ^ (k + 1) := by
    have h1 := le_sectors δ k
    have e : (5 / 4 : ℝ) ^ k * (1 / 2) ^ k * (8 / 5) ^ k = 1 := by
      rw [← mul_pow, ← mul_pow]; norm_num
    rw [div_le_iff₀ hm]
    calc π ≤ 2.7926 * (9 / 8) := by linarith
      _ = 2.7926 * (9 / 8) * ((5 / 4 : ℝ) ^ k * (1 / 2) ^ k * (8 / 5) ^ k) := by
          rw [e, mul_one]
      _ = ratio δ k * (1 / 2) ^ (k + 1) * (9 / 4 / δ * (8 / 5) ^ k) := by
          rw [ratio, pow_succ]; field_simp; norm_num
      _ ≤ _ := by gcongr
  have hϑ0 : 0 < π / (sectors δ k : ℝ) := div_pos hπ hm
  have hϑ4 : π / (sectors δ k : ℝ) ≤ 0.393 := by
    rw [div_le_iff₀ hm]
    linarith
  have hεw : δ ^ 3 ≤ 0.092 * (1 / 2) ^ (k + 1) := by
    refine hK.trans ?_
    have : (1 / 2 : ℝ) ^ K ≤ (1 / 2) ^ (k + 1) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
    gcongr
  have hi' : (i : ℝ) + 1 ≤ sectors δ k := by exact_mod_cast hi
  have hmϑ : (sectors δ k : ℝ) * (π / sectors δ k) = π := mul_div_cancel₀ _ hm.ne'
  have hsub := image_subset hF (by positivity) (zl := (1 / 2) ^ (k + 1)) (zh := (1 / 2) ^ k)
    (φ := mid (sectors δ k) i) (ϑ := π / sectors δ k)
    (pow_le_one₀ (by norm_num) (by norm_num)) hεw hr0 (hr k hk) hϑ hϑ4
    (by unfold mid; nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) i) hϑ0.le])
    (by unfold mid; nlinarith [mul_le_mul_of_nonneg_right hi' hϑ0.le])
  refine (tile_bound hw hw2 hϑ0.le (by linarith [pi_gt_three]) hr0 (hr k hk) (by positivity) hεw
    (arcsin_band_le k)).trans ?_
  rw [← hw3]
  exact (measure_mono hsub).trans (hc _ _ (measurableSet_piece F _ _ _ _))

/-- **The covering count.** -/
theorem area_ge_of_pair_bound {F : IsometricFilling M} {δ : ℝ} (hF : ProfileClose F (δ ^ 3))
    (hδ : 0 < δ) {c : ℝ≥0∞} (hc : ∀ (φ : ℝ) (A : Set M), MeasurableSet A →
      volume ((fun p => (anc F φ p, anc F (φ + π / 2) p)) '' A) ≤ c * μH[2] A) :
    ENNReal.ofReal (2 * π - 78 * δ ^ 2) ≤ c * μH[2] (univ : Set M) := by
  have hπ4 := pi_lt_d4
  rcases le_or_gt δ 0.284 with hδ' | hbig
  swap
  · rw [ENNReal.ofReal_of_nonpos]
    · exact zero_le
    · have : (0.284 : ℝ) ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ (by norm_num) hbig.le 2
      norm_num at this
      linarith
  obtain ⟨K, hr, hK, hloss⟩ := exists_bands hδ hδ'
  set T : ℕ → ℝ := fun k => 2 * (π / sectors δ k) * (1 / 2) ^ (k + 1) -
    2 * (π / sectors δ k) * (4.26 + 3.17 * ratio δ k) * δ ^ 3 - 5.8 * δ ^ 3 * arcPart k -
    (π / sectors δ k) ^ 3 / (6 * (1 / 2) ^ (k + 1)) with hT
  have htot : 2 * π - 78 * δ ^ 2 ≤ ∑ k ∈ Finset.range K, sectors δ k * T k := by
    refine le_trans ?_ (Finset.sum_le_sum fun k _ => band_bound hδ hδ' k)
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_half]
    have : 2 * π * (1 / 2) ^ K ≤ 6.2832 * (1 / 2) ^ K := by
      gcongr
      linarith
    linarith
  calc ENNReal.ofReal (2 * π - 78 * δ ^ 2)
      ≤ ENNReal.ofReal (∑ k ∈ Finset.range K, sectors δ k * T k) :=
        ENNReal.ofReal_le_ofReal htot
    _ ≤ ∑ k ∈ Finset.range K, ENNReal.ofReal (sectors δ k * T k) :=
        Finset.le_sum_of_subadditive _ ENNReal.ofReal_zero.le
          (fun _ _ => ENNReal.ofReal_add_le) _ _
    _ = ∑ q : Σ k : Fin K, Fin (sectors δ k), ENNReal.ofReal (T q.1) := by
        rw [Fintype.sum_sigma, Finset.sum_range]
        refine Finset.sum_congr rfl fun k _ => ?_
        change _ = ∑ _y : Fin (sectors δ k), ENNReal.ofReal (T k)
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    _ ≤ ∑ q, c * μH[2] (tilePiece F δ K q) :=
        Finset.sum_le_sum fun q _ => tilePiece_area hF hδ hδ' hr hK hc q
    _ = c * μH[2] (⋃ q, tilePiece F δ K q) := by
        rw [← Finset.mul_sum, measure_iUnion (pairwise_disjoint_tilePiece F δ K)
          (fun q => measurableSet_piece F _ _ _ _), tsum_fintype]
    _ ≤ c * μH[2] (univ : Set M) := by gcongr; exact subset_univ _

/-- The count in terms of `ε`. -/
theorem area_ge_rpow {F : IsometricFilling M} {ε : ℝ} (hF : ProfileClose F ε) (hε : 0 ≤ ε)
    {c : ℝ≥0∞} (hc : ∀ (φ : ℝ) (A : Set M), MeasurableSet A →
      volume ((fun p => (anc F φ p, anc F (φ + π / 2) p)) '' A) ≤ c * μH[2] A) :
    ENNReal.ofReal (2 * π - 78 * ε ^ (2 / 3 : ℝ)) ≤ c * μH[2] (univ : Set M) := by
  rcases hε.eq_or_lt with h0 | h0
  · -- exact profiles: let `δ → 0`
    subst h0
    rw [zero_rpow (by norm_num), mul_zero, sub_zero]
    have hlim : Filter.Tendsto
        (fun n : ℕ => ENNReal.ofReal (2 * π - 78 * (1 / ((n : ℝ) + 1)) ^ 2))
        Filter.atTop (nhds (ENNReal.ofReal (2 * π))) := by
      refine ENNReal.tendsto_ofReal ?_
      have h := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 2).const_mul 78
      simpa using h.const_sub (2 * π)
    refine le_of_tendsto' hlim fun n => area_ge_of_pair_bound (fun p => ?_) (by positivity) hc
    obtain ⟨a, ha⟩ := hF p
    exact ⟨a, fun x => (ha x).trans (by positivity)⟩
  have h3 : (ε ^ (1 / 3 : ℝ)) ^ 3 = ε := by
    rw [← rpow_natCast, ← rpow_mul hε]; norm_num
  have h2 : (ε ^ (1 / 3 : ℝ)) ^ 2 = ε ^ (2 / 3 : ℝ) := by
    rw [← rpow_natCast, ← rpow_mul hε]; norm_num
  rw [← h2]
  exact area_ge_of_pair_bound (by rwa [h3]) (by positivity) hc

/-! ### Main theorems -/

omit [CompactSpace M] in
/-- A pair of `1`-Lipschitz functions does not increase `μH[2]`, for the sup norm in the plane. -/
theorem volume_pair_image_le_metric {f g : M → ℝ} (hf : LipschitzWith 1 f)
    (hg : LipschitzWith 1 g) (A : Set M) :
    volume ((fun p => (f p, g p)) '' A) ≤ 1 * μH[2] A := by
  have hL : LipschitzWith 1 fun p => (f p, g p) := by simpa using hf.prodMk hg
  have h := (hL.lipschitzOnWith (s := A)).hausdorffMeasure_image_le (d := 2) (by norm_num)
  rw [hausdorffMeasure_prod_real] at h
  simpa using h

/-- **Stability of the hemisphere, compact metric fillings.** If every point of the filling has a
partner on the hemisphere with the same distances to the rim up to `ε`, then the Hausdorff area
`μH[2]` of the filling is at least `2π - 78 ε^(2/3)`. -/
theorem metric_stability (F : IsometricFilling M) {ε : ℝ} (hε : 0 ≤ ε) (h : ProfileClose F ε) :
    ENNReal.ofReal (2 * π - 78 * ε ^ (2 / 3 : ℝ)) ≤ μH[2] (univ : Set M) := by
  have := area_ge_rpow h hε (c := 1) fun φ A _ =>
    volume_pair_image_le_metric (lipschitz_anc F φ) (lipschitz_anc F _) A
  rwa [one_mul] at this

/-- Metric fillings with exactly the distance profiles of the hemisphere. -/
theorem metric_of_exact_profiles (F : IsometricFilling M) (h : ProfileClose F 0) :
    ENNReal.ofReal (2 * π) ≤ μH[2] (univ : Set M) := by
  have := metric_stability F le_rfl h
  rwa [zero_rpow (by norm_num), mul_zero, sub_zero] at this

/-- The hypothesis is not vacuous: the hemisphere itself satisfies it with `ε = 0`. -/
theorem profileClose_hemisphere : ProfileClose Hemisphere.hemiIsometricFilling 0 := fun p =>
  ⟨p, fun x => by
    change |dist (Hemisphere.ι x) p - dist (Hemisphere.ι x) p| ≤ 0
    simp⟩

open Bundle Manifold in
/-- **Stability of the hemisphere, Riemannian fillings of any genus.** Let `M` be a compact `C¹`
surface with a continuous Riemannian metric whose boundary is the circle of length `2π`, embedded
isometrically. If every point of `M` has a partner on the hemisphere with the same distances to
the rim up to `ε`, then the area of `M` is at least `2π - 78 ε^(2/3)`. In Mathlib's
normalization `μH[2]` is `4/π` times the area. -/
theorem riemannian_stability [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) 1 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ 2) x)]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) (fun x : M ↦ TangentSpace (𝓡∂ 2) x)]
    [IsRiemannianManifold (𝓡∂ 2) M] (F : IsometricFilling M)
    (hbd : (𝓡∂ 2).boundary M = range F.ι) {ε : ℝ} (hε : 0 ≤ ε) (h : ProfileClose F ε) :
    ENNReal.ofReal (4 / π * (2 * π - 78 * ε ^ (2 / 3 : ℝ))) ≤ μH[2] (univ : Set M) := by
  have hπ := pi_pos
  have h1 := area_ge_rpow h hε fun φ A hA =>
    volume_pair_image_le F.isometry_ι hbd (lipschitz_anc F φ) (lipschitz_anc F (φ + π / 2)) hA
  calc _ = ENNReal.ofReal (4 / π) * ENNReal.ofReal (2 * π - 78 * ε ^ (2 / 3 : ℝ)) :=
        ENNReal.ofReal_mul (by positivity)
    _ ≤ ENNReal.ofReal (4 / π) * (ENNReal.ofReal (π / 4) * μH[2] (univ : Set M)) := by gcongr
    _ = _ := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
          show 4 / π * (π / 4) = 1 by field_simp, ENNReal.ofReal_one, one_mul]

open Bundle Manifold in
/-- A Riemannian filling with exactly the distance profiles of the hemisphere has area at least
`2π`, in every genus. -/
theorem riemannian_of_exact_profiles [ChartedSpace (EuclideanHalfSpace 2) M]
    [IsManifold (𝓡∂ 2) 1 M] [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ 2) x)]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) (fun x : M ↦ TangentSpace (𝓡∂ 2) x)]
    [IsRiemannianManifold (𝓡∂ 2) M] (F : IsometricFilling M)
    (hbd : (𝓡∂ 2).boundary M = range F.ι) (h : ProfileClose F 0) :
    (8 : ℝ≥0∞) ≤ μH[2] (univ : Set M) := by
  have h1 := riemannian_stability F hbd le_rfl h
  rwa [zero_rpow (by norm_num), mul_zero, sub_zero,
    show 4 / π * (2 * π) = 8 by field_simp; norm_num, ENNReal.ofReal_ofNat] at h1

end Stability

end

end
