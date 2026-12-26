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
`M` is at least `2π - 45 ε^(2/3)`.

* `metric_stability`: for every compact metric filling `M`, with `μH[2]` as the area.
* `riemannian_stability`: for every compact `C¹` surface `M` with a continuous Riemannian metric,
  of any genus, with the Riemannian area `(π/4) μH[2]`.
* `metric_of_exact_profiles`, `riemannian_of_exact_profiles`: for `ε = 0` the area is at least
  `2π`, the area of the hemisphere.

The proof cuts the hemisphere into dyadic height bands `(2^-(k+1), 2^-k]`, and cuts band `k` into
`⌈27/(10 δ) 2^(2k/3)⌉` equal sectors, where `δ = ε^(1/3)`. In each tile the area is measured with
the distances to two rim points a quarter turn apart, chosen for that tile. Points of `M` are
assigned to tiles greedily: higher bands first, then by the number of the sector. A point is placed
exactly in the chart of its own tile, so only one side of each border between tiles loses area.
The bound is positive for `ε < 0.052`, and it exceeds `5.917` for `ε ≤ 7 · 10⁻⁴`.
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

/-- The cube root of `2`: the ratio between the relative sector widths of consecutive bands. -/
def g : ℝ := 2 ^ (1 / 3 : ℝ)

theorem g_pos : 0 < g := by unfold g; positivity

theorem g_cube : g ^ 3 = 2 := by
  unfold g
  rw [← rpow_natCast, ← rpow_mul (by norm_num)]
  norm_num

theorem g_le : g ≤ 1.25995 := by
  by_contra h
  push Not at h
  have := pow_lt_pow_left₀ h (by norm_num) (three_ne_zero)
  rw [g_cube] at this
  norm_num at this

theorem le_g : 1.2599 ≤ g := by
  by_contra h
  push Not at h
  have := pow_lt_pow_left₀ h g_pos.le (three_ne_zero)
  rw [g_cube] at this
  norm_num at this

theorem g_pow_cube (k : ℕ) : (g ^ k) ^ 3 = 2 ^ k := by
  rw [← pow_mul, mul_comm k 3, pow_mul, g_cube]

theorem half_pow_eq (k : ℕ) : (1 / 2 : ℝ) ^ k = 1 / (g ^ k) ^ 3 := by
  rw [g_pow_cube, one_div_pow]

theorem one_le_g_pow (k : ℕ) : 1 ≤ g ^ k := one_le_pow₀ (by linarith [le_g])

/-- The number of sectors in band `k`. -/
def sectors (δ : ℝ) (k : ℕ) : ℕ := ⌈2.7 / δ * (g ^ k) ^ 2⌉₊

/-- The half-width of the sectors in band `k`. -/
def wid (δ : ℝ) (k : ℕ) : ℝ := π / sectors δ k

/-- The ratio of the sector width to the height in band `k`, slightly rounded up. -/
def ratio (δ : ℝ) (k : ℕ) : ℝ := 2.3272 * δ * g ^ k

theorem le_sectors (δ : ℝ) (k : ℕ) : 2.7 / δ * (g ^ k) ^ 2 ≤ sectors δ k := Nat.le_ceil _

theorem sectors_le {δ : ℝ} (hδ : 0 < δ) (k : ℕ) :
    (sectors δ k : ℝ) ≤ 2.7 / δ * (g ^ k) ^ 2 + 1 :=
  (Nat.ceil_lt_add_one (by positivity)).le

theorem eight_le_sectors {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 0.374) (k : ℕ) : 8 ≤ sectors δ k := by
  have h2 : (1 : ℝ) ≤ (g ^ k) ^ 2 := one_le_pow₀ (one_le_g_pow k)
  have h3 : (7 : ℝ) < 2.7 / δ := by
    rw [lt_div_iff₀ hδ]
    linarith
  have h4 : ((7 : ℕ) : ℝ) < sectors δ k := by
    refine lt_of_lt_of_le ?_ (le_sectors δ k)
    push_cast
    nlinarith
  exact Nat.succ_le_of_lt (by exact_mod_cast h4)

theorem ratio_nonneg {δ : ℝ} (hδ : 0 < δ) (k : ℕ) : 0 ≤ ratio δ k := by
  have := g_pos
  unfold ratio
  positivity

theorem wid_pos {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 0.374) (k : ℕ) : 0 < wid δ k := by
  have h : 0 < sectors δ k := lt_of_lt_of_le (by norm_num) (eight_le_sectors hδ hδ' k)
  unfold wid
  positivity

theorem sectors_mul_wid {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 0.374) (k : ℕ) :
    (sectors δ k : ℝ) * wid δ k = π := by
  have h : 0 < sectors δ k := lt_of_lt_of_le (by norm_num) (eight_le_sectors hδ hδ' k)
  unfold wid
  field_simp

theorem wid_le {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 0.374) (k : ℕ) : wid δ k ≤ 0.393 := by
  have h : (8 : ℝ) ≤ sectors δ k := by exact_mod_cast eight_le_sectors hδ hδ' k
  unfold wid
  rw [div_le_iff₀ (by linarith)]
  linarith [pi_lt_d4]

/-- Sectors are no wider than the band is high. -/
theorem wid_le_ratio {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 0.374) (k : ℕ) :
    wid δ k ≤ ratio δ k * (1 / 2) ^ (k + 1) := by
  have h : (8 : ℝ) ≤ sectors δ k := by exact_mod_cast eight_le_sectors hδ hδ' k
  have h1 := le_sectors δ k
  have hG : 0 < g ^ k := by linarith [one_le_g_pow k]
  unfold wid ratio
  rw [div_le_iff₀ (by linarith), pow_succ (1 / 2 : ℝ), half_pow_eq]
  generalize g ^ k = G at *
  calc π ≤ 2.3272 * 1.35 := by linarith [pi_lt_d4]
    _ = 2.3272 * δ * G * (1 / G ^ 3 * (1 / 2)) * (2.7 / δ * G ^ 2) := by field_simp; norm_num
    _ ≤ _ := by gcongr

/-- A lower bound for the sector width. -/
theorem le_wid {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 0.374) (k : ℕ) :
    1.0219 * δ ≤ wid δ k * (g ^ k) ^ 2 := by
  have h : (8 : ℝ) ≤ sectors δ k := by exact_mod_cast eight_le_sectors hδ hδ' k
  have h1 := sectors_le hδ k
  have hG := one_le_g_pow k
  unfold wid
  rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
  generalize g ^ k = G at *
  have hG2 : 1 ≤ G ^ 2 := one_le_pow₀ hG
  calc 1.0219 * δ * (sectors δ k) ≤ 1.0219 * δ * (2.7 / δ * G ^ 2 + 1) := by gcongr
    _ = 1.0219 * 2.7 * G ^ 2 + 1.0219 * δ := by field_simp
    _ ≤ 1.0219 * 2.7 * G ^ 2 + 1.0219 * 0.374 * G ^ 2 := by nlinarith
    _ = 3.1413206 * G ^ 2 := by ring
    _ ≤ π * G ^ 2 := by gcongr; linarith [pi_gt_d4]

/-- The height that is lost at the top of band `k`. Nothing is lost at the bottom. -/
def cap (δ : ℝ) (k : ℕ) : ℝ :=
  if k = 0 then 2.1 * δ ^ 4 else (2.18 + 2.274 * ratio δ k) * δ ^ 3

/-- The number of lost strips along the two sides of sector `i`: none for the first sector, two for
the last one. -/
def sideL (i : ℕ) : ℝ := if i = 0 then 0 else 1

/-- See `sideL`. -/
def sideR (m i : ℕ) : ℝ := if i + 1 = m then 1 else 0

theorem sum_sides {m : ℕ} (hm : 1 ≤ m) :
    ∑ i ∈ Finset.range m, (sideL i + sideR m i) = m := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have h1 : ∑ i ∈ Finset.range (n + 1), sideL i = n := by
    rw [Finset.sum_range_succ']
    simp [sideL]
  have h2 : ∑ i ∈ Finset.range (n + 1), sideR (n + 1) i = 1 := by
    rw [Finset.sum_range_succ, Finset.sum_eq_zero fun i hi => ?_]
    · simp [sideR]
    · have := Finset.mem_range.1 hi
      exact ite_eq_right (by omega)
  rw [Finset.sum_add_distrib, h1, h2]
  push_cast
  ring

/-- The area seen in sector `i` of band `k`. -/
def tileArea (δ : ℝ) (k i : ℕ) : ℝ :=
  2 * wid δ k * ((1 / 2) ^ (k + 1) - cap δ k) -
    (sideL i + sideR (sectors δ k) i) * (edge (wid δ k) * δ ^ 3) * arcPart k -
    wid δ k ^ 3 / (6 * (1 / 2) ^ (k + 1))

/-- The area seen in one tile. -/
theorem tile_bound {w b ϑ c₁ c₂ A : ℝ} (hw : 0 < w) (hwb : w ≤ b) (hb : b < 1) (hbw : b ≤ 2 * w)
    (hϑ : 0 ≤ ϑ) (hϑ' : ϑ ≤ π / 2) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hA : arcsin (2 * w) - arcsin w ≤ A) :
    ENNReal.ofReal (2 * ϑ * (b - w) - (c₁ + c₂) * A - ϑ ^ 3 / (6 * w)) ≤
      volume (rimChart '' tileSet w b ϑ c₁ c₂) := by
  refine le_trans (ENNReal.ofReal_le_ofReal ?_)
    (volume_rimChart_image_ge hw hwb hb hϑ hϑ' hc₁ hc₂)
  have h3 : (c₁ + c₂) * (arcsin b - arcsin w) ≤ (c₁ + c₂) * A := by
    gcongr
    linarith [monotone_arcsin hbw]
  have h4 : 1 / (2 * w) ≤ 1 / b := one_div_le_one_div_of_le (hw.trans_le hwb) hbw
  have h5 : ϑ ^ 3 / 3 * (1 / w - 1 / b) ≤ ϑ ^ 3 / 3 * (1 / w - 1 / (2 * w)) := by gcongr
  have e : ϑ ^ 3 / 3 * (1 / w - 1 / (2 * w)) = ϑ ^ 3 / (6 * w) := by
    field_simp
    ring
  rw [e] at h5
  linarith

/-- The loss in band `k`: top side, longitudes, Jacobian. -/
def bandLoss (δ : ℝ) (k : ℕ) : ℝ :=
  6.2832 * cap δ k + (5.4 * (g ^ k) ^ 2 * δ ^ 2 + 9.384 * δ ^ 3) * arcPart k +
    1.418 * δ ^ 2 * (1 / g) ^ k

theorem arcPart_nonneg (k : ℕ) : 0 ≤ arcPart k := by
  unfold arcPart
  split_ifs <;> positivity

theorem cap_nonneg {δ : ℝ} (hδ : 0 < δ) (k : ℕ) : 0 ≤ cap δ k := by
  have := ratio_nonneg hδ k
  unfold cap
  split_ifs <;> positivity

/-- The area seen in the whole band `k`. -/
theorem band_bound {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 0.374) (k : ℕ) :
    2 * π * (1 / 2) ^ (k + 1) - bandLoss δ k ≤
      ∑ i ∈ Finset.range (sectors δ k), tileArea δ k i := by
  have hπ := pi_pos
  have hπ4 := pi_lt_d4
  have h8 := eight_le_sectors hδ hδ' k
  have hm : (0 : ℝ) < sectors δ k := by
    have : (8 : ℝ) ≤ sectors δ k := by exact_mod_cast h8
    linarith
  have h1 := le_sectors δ k
  have h2 := sectors_le hδ k
  have hA := arcPart_nonneg k
  have hC := cap_nonneg hδ k
  have e0 : ∑ i ∈ Finset.range (sectors δ k), tileArea δ k i =
      sectors δ k * (2 * wid δ k * ((1 / 2) ^ (k + 1) - cap δ k) -
        wid δ k ^ 3 / (6 * (1 / 2) ^ (k + 1))) -
      sectors δ k * (edge (wid δ k) * δ ^ 3) * arcPart k := by
    unfold tileArea
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_const,
      ← Finset.sum_mul, ← Finset.sum_mul, sum_sides (by omega), Finset.card_range]
    simp only [nsmul_eq_mul]
    ring
  rw [e0]
  unfold bandLoss wid edge
  rw [pow_succ (1 / 2 : ℝ) k, half_pow_eq, one_div_pow]
  have hG : 0 < g ^ k := by linarith [one_le_g_pow k]
  generalize g ^ k = G at *
  generalize (sectors δ k : ℝ) = m at *
  generalize arcPart k = A at *
  generalize cap δ k = C at *
  have hπ3 : π ^ 3 ≤ 31.007 := by
    calc π ^ 3 ≤ 3.1416 ^ 3 := pow_le_pow_left₀ hπ.le hπ4.le 3
      _ ≤ _ := by norm_num
  have a1 : π ^ 3 / (m ^ 2 * (6 * (1 / G ^ 3 * (1 / 2)))) ≤ 1.418 * δ ^ 2 * (1 / G) := by
    have h3 : (2.7 / δ * G ^ 2) ^ 2 ≤ m ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
    calc _ ≤ 31.007 / ((2.7 / δ * G ^ 2) ^ 2 * (6 * (1 / G ^ 3 * (1 / 2)))) := by gcongr
      _ = 31.007 / 21.87 * δ ^ 2 * (1 / G) := by field_simp; norm_num
      _ ≤ _ := by gcongr; norm_num
  have a2 : (2 * m + 2.35 * π) * δ ^ 3 * A ≤ (5.4 * G ^ 2 * δ ^ 2 + 9.384 * δ ^ 3) * A := by
    refine mul_le_mul_of_nonneg_right ?_ hA
    calc _ ≤ (2 * (2.7 / δ * G ^ 2 + 1) + 7.384) * δ ^ 3 := by gcongr; linarith
      _ = _ := by field_simp; ring
  have a3 : 2 * π * C ≤ 6.2832 * C := by
    gcongr
    linarith
  have e : m * (2 * (π / m) * (1 / G ^ 3 * (1 / 2) - C) -
      (π / m) ^ 3 / (6 * (1 / G ^ 3 * (1 / 2)))) - m * ((2 + 2.35 * (π / m)) * δ ^ 3) * A =
      2 * π * (1 / G ^ 3 * (1 / 2)) - 2 * π * C - (2 * m + 2.35 * π) * δ ^ 3 * A -
      π ^ 3 / (m ^ 2 * (6 * (1 / G ^ 3 * (1 / 2)))) := by
    field_simp
    ring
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
def cA (k : ℕ) : ℝ := 1.418 * 0.7938 ^ k + 5.4 * (1.5875 ^ k * arcPart k)

/-- Coefficient of `δ³` in the loss of band `k`. -/
def cB (k : ℕ) : ℝ := 9.384 * arcPart k + if k = 0 then 0 else 13.698

/-- Coefficient of `δ⁴` in the loss of band `k`. -/
def cD (k : ℕ) : ℝ := if k = 0 then 13.195 else 33.252 * 1.26 ^ k

theorem cA_ge {δ : ℝ} (k : ℕ) : 5.4 * (g ^ k) ^ 2 * δ ^ 2 * arcPart k +
    1.418 * δ ^ 2 * (1 / g) ^ k ≤ cA k * δ ^ 2 := by
  have hA := arcPart_nonneg k
  have hg := g_pos
  have h1 : (g ^ k) ^ 2 ≤ 1.5875 ^ k := by
    rw [← pow_mul, mul_comm k 2, pow_mul]
    refine pow_le_pow_left₀ (by positivity) ?_ k
    calc g ^ 2 ≤ 1.25995 ^ 2 := pow_le_pow_left₀ hg.le g_le 2
      _ ≤ _ := by norm_num
  have h2 : (1 / g) ^ k ≤ 0.7938 ^ k := by
    refine pow_le_pow_left₀ (by positivity) ?_ k
    rw [div_le_iff₀ hg]
    linarith [le_g]
  have h3 := mul_le_mul_of_nonneg_right h1 hA
  unfold cA
  nlinarith [mul_le_mul_of_nonneg_right h3 (sq_nonneg δ),
    mul_le_mul_of_nonneg_right h2 (sq_nonneg δ)]

theorem bandLoss_le {δ : ℝ} (hδ : 0 < δ) (k : ℕ) :
    bandLoss δ k ≤ cA k * δ ^ 2 + cB k * δ ^ 3 + cD k * δ ^ 4 := by
  have h1 := cA_ge (δ := δ) k
  have h2 : 6.2832 * cap δ k ≤ (if k = 0 then 0 else 13.698) * δ ^ 3 + cD k * δ ^ 4 := by
    have q3 : 0 ≤ δ ^ 3 := by positivity
    have q4 : 0 ≤ δ ^ 4 := by positivity
    unfold cap cD ratio
    split_ifs with h
    · linarith
    · have h3 : g ^ k ≤ 1.26 ^ k := pow_le_pow_left₀ g_pos.le (by linarith [g_le]) k
      have h4 := mul_le_mul_of_nonneg_right h3 q4
      have h5 : 0 ≤ (1.26 : ℝ) ^ k * δ ^ 4 := by positivity
      linarith
  unfold bandLoss cB
  linarith

theorem sum_bandLoss_le {δ : ℝ} (hδ : 0 < δ) (K : ℕ) :
    ∑ k ∈ Finset.range K, bandLoss δ k ≤ (∑ k ∈ Finset.range K, cA k) * δ ^ 2 +
      (∑ k ∈ Finset.range K, cB k) * δ ^ 3 + (∑ k ∈ Finset.range K, cD k) * δ ^ 4 := by
  rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun k _ => bandLoss_le hδ k

/-- The total loss with `L + 1` bands, for `δ` in a short interval. -/
theorem window_case {δ lo hi : ℝ} {L : ℕ} (hδ : 0 < δ)
    (h1 : 2 ^ L * (2.3272 * δ) ^ 3 ≤ 1) (h2 : 1 < 2 ^ (L + 1) * (2.3272 * δ) ^ 3) (h0 : 0 < lo)
    (hlo : 2 ^ (L + 1) * (2.3272 * lo) ^ 3 ≤ 1) (hhi : 1 < 2 ^ L * (2.3272 * hi) ^ 3)
    (clo : 6.2832 * (1 / 2) ^ (L + 1) / lo ^ 2 + (∑ k ∈ Finset.range (L + 1), cB k) * lo +
      (∑ k ∈ Finset.range (L + 1), cD k) * lo ^ 2 ≤ 45 - ∑ k ∈ Finset.range (L + 1), cA k)
    (chi : 6.2832 * (1 / 2) ^ (L + 1) / hi ^ 2 + (∑ k ∈ Finset.range (L + 1), cB k) * hi +
      (∑ k ∈ Finset.range (L + 1), cD k) * hi ^ 2 ≤ 45 - ∑ k ∈ Finset.range (L + 1), cA k) :
    6.2832 * (1 / 2) ^ (L + 1) + ∑ k ∈ Finset.range (L + 1), bandLoss δ k ≤ 45 * δ ^ 2 := by
  have a1 : lo ≤ δ := by
    by_contra h
    push Not at h
    have : 2 ^ (L + 1) * (2.3272 * δ) ^ 3 ≤ 2 ^ (L + 1) * (2.3272 * lo) ^ 3 := by gcongr
    linarith
  have a2 : δ ≤ hi := by
    by_contra h
    push Not at h
    have hhi0 : 0 < 2.3272 * hi := by
      by_contra h'
      push Not at h'
      have : (2.3272 * hi) ^ 3 ≤ 0 := Odd.pow_nonpos (by decide) h'
      have : 2 ^ L * (2.3272 * hi) ^ 3 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) this
      linarith
    have : 2 ^ L * (2.3272 * hi) ^ 3 ≤ 2 ^ L * (2.3272 * δ) ^ 3 := by gcongr
    linarith
  have hD : 0 ≤ ∑ k ∈ Finset.range (L + 1), cD k :=
    Finset.sum_nonneg fun k _ => by unfold cD; split_ifs <;> positivity
  have h := window (by positivity) hD h0 a1 a2 clo chi
  linarith [sum_bandLoss_le hδ (L + 1)]

theorem sum_arcPart (K : ℕ) :
    ∑ k ∈ Finset.range (K + 1), arcPart k = 1.155 * (1 - (1 / 2) ^ (K + 1)) + 0.47 := by
  induction K with
  | zero => norm_num [arcPart]
  | succ K ih =>
    rw [Finset.sum_range_succ, ih, arcPart, ite_eq_right K.succ_ne_zero, pow_succ _ (K + 1)]
    ring

theorem sum_sectors_arcPart (K : ℕ) : ∑ k ∈ Finset.range (K + 1), 1.5875 ^ k * arcPart k =
    0.5775 * ∑ k ∈ Finset.range (K + 1), 0.79375 ^ k + 0.47 := by
  induction K with
  | zero => norm_num [arcPart]
  | succ K ih =>
    have e : (0.79375 : ℝ) ^ (K + 1) = 1.5875 ^ (K + 1) * (1 / 2) ^ (K + 1) := by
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

theorem ratio_le_one {δ : ℝ} (hδ : 0 < δ) {L k : ℕ} (h1 : 2 ^ L * (2.3272 * δ) ^ 3 ≤ 1)
    (hk : k ≤ L) : ratio δ k ≤ 1 := by
  have h : ratio δ k ^ 3 ≤ 1 := by
    calc ratio δ k ^ 3 = 2 ^ k * (2.3272 * δ) ^ 3 := by
          rw [ratio, mul_pow, g_pow_cube, mul_comm]
      _ ≤ 2 ^ L * (2.3272 * δ) ^ 3 := by gcongr; norm_num
      _ ≤ 1 := h1
  by_contra hlt
  push Not at hlt
  exact absurd h (not_le.2 (one_lt_pow₀ hlt (by norm_num)))

/-- The total loss with many bands. -/
theorem many_bands {δ : ℝ} (hδ : 0 < δ) {L : ℕ} (hL : 9 ≤ L)
    (h1 : 2 ^ L * (2.3272 * δ) ^ 3 ≤ 1) (h2 : 1 < 2 ^ (L + 1) * (2.3272 * δ) ^ 3) :
    6.2832 * (1 / 2) ^ (L + 1) + ∑ k ∈ Finset.range (L + 1), bandLoss δ k ≤ 45 * δ ^ 2 := by
  have g1 := geom_sum_le (q := 0.7938) (by norm_num) (by norm_num) (L + 1)
  have g2 := geom_sum_le (q := 0.79375) (by norm_num) (by norm_num) (L + 1)
  have hA : ∑ k ∈ Finset.range (L + 1), cA k ≤ 24.55 := by
    unfold cA
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sum_sectors_arcPart]
    norm_num at g1 g2 ⊢
    linarith
  have hKδ : (L + 1) * δ ≤ 0.5415 := by
    by_contra h
    push Not at h
    have h3 : ((L : ℝ) + 1) ^ 3 ≤ 2 * 2 ^ L := by exact_mod_cast cube_le_two_pow hL
    have h4 : (0.5415 * 2.3272 : ℝ) ^ 3 < (((L : ℝ) + 1) * δ * 2.3272) ^ 3 := by gcongr
    have h5 : (((L : ℝ) + 1) * δ * 2.3272) ^ 3 ≤ 2 := by
      calc _ = ((L : ℝ) + 1) ^ 3 * (2.3272 * δ) ^ 3 := by ring
        _ ≤ 2 * 2 ^ L * (2.3272 * δ) ^ 3 := by gcongr
        _ ≤ 2 := by linarith
    norm_num at h4
    linarith
  have hδ' : δ ≤ 0.05415 := by
    have : (9 : ℝ) ≤ L := by exact_mod_cast hL
    nlinarith
  have ht : 6.2832 * (1 / 2) ^ (L + 1) ≤ 79.2 * δ ^ 3 := by
    have e : (1 / 2 : ℝ) ^ (L + 1) * 2 ^ (L + 1) = 1 := by rw [← mul_pow]; norm_num
    have h3 : (1 / 2 : ℝ) ^ (L + 1) * 1 ≤
        (1 / 2) ^ (L + 1) * (2 ^ (L + 1) * (2.3272 * δ) ^ 3) := by gcongr
    rw [← mul_assoc, e] at h3
    have : 0 < δ ^ 3 := by positivity
    have e3 : (2.3272 * δ) ^ 3 = 2.3272 ^ 3 * δ ^ 3 := by ring
    rw [e3] at h3
    norm_num at h3 ⊢
    linarith
  have q2 : 0 ≤ δ ^ 2 := by positivity
  have q3 : 0 ≤ δ ^ 3 := by positivity
  have hterm : ∀ k ∈ Finset.range (L + 1),
      bandLoss δ k ≤ cA k * δ ^ 2 + (9.384 * arcPart k + 27.987) * δ ^ 3 := fun k hk => by
    have hk' : k ≤ L := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    have h3 := ratio_le_one hδ h1 hk'
    have h4 := cA_ge (δ := δ) k
    have h5 : cap δ k ≤ 4.454 * δ ^ 3 := by
      unfold cap
      split_ifs
      · have : δ ^ 3 * δ ≤ δ ^ 3 * 0.05415 := by gcongr
        linarith
      · gcongr
        linarith
    unfold bandLoss
    linarith
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum, sum_arcPart, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  push_cast at hsum
  have hp : (0 : ℝ) < (1 / 2) ^ (L + 1) * δ ^ 3 := by positivity
  have a1 := mul_le_mul_of_nonneg_right hA q2
  have a4 := mul_le_mul_of_nonneg_right hKδ q2
  have a5 := mul_le_mul_of_nonneg_right hδ' q2
  linarith

/-- A good number of bands exists. -/
theorem exists_bands {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 0.374) :
    ∃ K : ℕ, (∀ k < K, ratio δ k ≤ 1) ∧ δ ^ 3 ≤ 0.1588 * (1 / 2) ^ K ∧
      6.2832 * (1 / 2) ^ K + ∑ k ∈ Finset.range K, bandLoss δ k ≤ 45 * δ ^ 2 := by
  have hx : 0 < (2.3272 * δ) ^ 3 := by positivity
  have hx1 : (2.3272 * δ) ^ 3 ≤ 1 := pow_le_one₀ (by positivity) (by linarith)
  obtain ⟨L, h1, h2⟩ := exists_nat_pow_near (x := 1 / (2.3272 * δ) ^ 3) (y := 2)
    (by rw [le_div_iff₀ hx]; linarith) one_lt_two
  rw [le_div_iff₀ hx] at h1
  rw [div_lt_iff₀ hx] at h2
  refine ⟨L + 1, fun k hk => ratio_le_one hδ h1 (Nat.lt_succ_iff.1 hk), ?_, ?_⟩
  · have e : (1 / 2 : ℝ) ^ L * 2 ^ L = 1 := by rw [← mul_pow]; norm_num
    have h3 : (1 / 2 : ℝ) ^ L * (2 ^ L * (2.3272 * δ) ^ 3) ≤ (1 / 2) ^ L * 1 := by gcongr
    rw [← mul_assoc, e] at h3
    rw [pow_succ (1 / 2 : ℝ)]
    have : 0 < δ ^ 3 := by positivity
    have e3 : (2.3272 * δ) ^ 3 = 2.3272 ^ 3 * δ ^ 3 := by ring
    rw [e3] at h3
    norm_num at h3 ⊢
    linarith
  rcases le_or_gt 9 L with h9 | h9
  · exact many_bands hδ h9 h1 h2
  interval_cases L
  · exact window_case (lo := 0.34105) (hi := 0.42971) hδ h1 h2 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num [Finset.sum_range_succ, cA, cB, cD, arcPart])
      (by norm_num [Finset.sum_range_succ, cA, cB, cD, arcPart])
  · exact window_case (lo := 0.27069) (hi := 0.34106) hδ h1 h2 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num [Finset.sum_range_succ, cA, cB, cD, arcPart])
      (by norm_num [Finset.sum_range_succ, cA, cB, cD, arcPart])
  · exact window_case (lo := 0.21485) (hi := 0.2707) hδ h1 h2 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num [Finset.sum_range_succ, cA, cB, cD, arcPart])
      (by norm_num [Finset.sum_range_succ, cA, cB, cD, arcPart])
  · exact window_case (lo := 0.17052) (hi := 0.21486) hδ h1 h2 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num [Finset.sum_range_succ, cA, cB, cD, arcPart])
      (by norm_num [Finset.sum_range_succ, cA, cB, cD, arcPart])
  · exact window_case (lo := 0.13534) (hi := 0.17053) hδ h1 h2 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num [Finset.sum_range_succ, cA, cB, cD, arcPart])
      (by norm_num [Finset.sum_range_succ, cA, cB, cD, arcPart])
  · exact window_case (lo := 0.10742) (hi := 0.13535) hδ h1 h2 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num [Finset.sum_range_succ, cA, cB, cD, arcPart])
      (by norm_num [Finset.sum_range_succ, cA, cB, cD, arcPart])
  · exact window_case (lo := 0.08526) (hi := 0.10743) hδ h1 h2 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num [Finset.sum_range_succ, cA, cB, cD, arcPart])
      (by norm_num [Finset.sum_range_succ, cA, cB, cD, arcPart])
  · exact window_case (lo := 0.06767) (hi := 0.08527) hδ h1 h2 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num [Finset.sum_range_succ, cA, cB, cD, arcPart])
      (by norm_num [Finset.sum_range_succ, cA, cB, cD, arcPart])
  · exact window_case (lo := 0.05371) (hi := 0.06768) hδ h1 h2 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num [Finset.sum_range_succ, cA, cB, cD, arcPart])
      (by norm_num [Finset.sum_range_succ, cA, cB, cD, arcPart])

/-! ### The pieces of the filling -/

variable {M : Type*} [MetricSpace M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]

/-- The sector of the filling for band `k` and longitude number `i`. -/
def rawPiece (F : IsometricFilling M) (δ : ℝ) (k i : ℕ) : Set M :=
  sector F (2 * i * wid δ k) (wid δ k) ((1 / 2) ^ (k + 1))

/-- The order of the greedy assignment: higher bands first. -/
def Before (k i l j : ℕ) : Prop := k < l ∨ k = l ∧ i < j

/-- The points of a sector that are in no earlier sector. -/
def tilePiece (F : IsometricFilling M) (δ : ℝ) (K : ℕ)
    (q : Σ k : Fin K, Fin (sectors δ k)) : Set M :=
  rawPiece F δ q.1 q.2 \
    ⋃ q' : {q' : Σ k : Fin K, Fin (sectors δ k) // Before q'.1 q'.2 q.1 q.2},
      rawPiece F δ q'.1.1 q'.1.2

theorem measurableSet_tilePiece (F : IsometricFilling M) (δ : ℝ) (K : ℕ)
    (q : Σ k : Fin K, Fin (sectors δ k)) : MeasurableSet (tilePiece F δ K q) :=
  (measurableSet_sector F _ _ _).diff
    (MeasurableSet.iUnion fun _ => measurableSet_sector F _ _ _)

theorem pairwise_disjoint_tilePiece (F : IsometricFilling M) (δ : ℝ) (K : ℕ) :
    Pairwise (Function.onFun Disjoint (tilePiece F δ K)) := by
  have key : ∀ q q' : Σ k : Fin K, Fin (sectors δ k), Before q.1 q.2 q'.1 q'.2 →
      Disjoint (tilePiece F δ K q) (tilePiece F δ K q') := fun q q' h =>
    Set.disjoint_left.2 fun p hp hp' => hp'.2 (mem_iUnion.2 ⟨⟨q, h⟩, hp.1⟩)
  rintro ⟨k, i⟩ ⟨l, j⟩ hne
  rcases lt_trichotomy (k : ℕ) l with h | h | h
  · exact key _ _ (Or.inl h)
  · obtain rfl : k = l := Fin.ext h
    rcases lt_trichotomy (i : ℕ) j with h' | h' | h'
    · exact key ⟨k, i⟩ ⟨k, j⟩ (Or.inr ⟨rfl, h'⟩)
    · exact absurd (by rw [Fin.ext h']) hne
    · exact (key ⟨k, j⟩ ⟨k, i⟩ (Or.inr ⟨rfl, h'⟩)).symm
  · exact (key _ _ (Or.inl h)).symm

/-- Tiles stay away from the pole and are wide enough, in band `k` below height `2^-k - cap`. -/
theorem tile_wide {δ z : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 0.374) {k : ℕ} (hr : ratio δ k ≤ 1)
    (hz0 : 0 < z) (hz : z ≤ 2 * (1 / 2) ^ (k + 1) - cap δ k) :
    z < 1 ∧ 2.02 * δ ^ 3 ≤ √(1 - z ^ 2) * wid δ k := by
  have hw := le_wid hδ hδ' k
  have hwp := wid_pos hδ hδ' k
  rcases Nat.eq_zero_or_pos k with h | h
  · subst h
    have hδ4 : δ ^ 4 ≤ 0.374 ^ 4 := pow_le_pow_left₀ hδ.le hδ' 4
    have hδ0 : 0 < δ ^ 4 := by positivity
    norm_num [cap] at hz hw hδ4
    have hs : 2 * δ ^ 2 ≤ √(1 - z ^ 2) := by
      refine le_sqrt_of_sq_le ?_
      have h1 : z ^ 2 ≤ (1 - 21 / 10 * δ ^ 4) ^ 2 := pow_le_pow_left₀ hz0.le hz 2
      nlinarith
    refine ⟨by linarith, ?_⟩
    calc 2.02 * δ ^ 3 ≤ 2 * δ ^ 2 * (1.0219 * δ) := by
          have : 0 < δ ^ 3 := by positivity
          linarith
      _ ≤ _ := by gcongr; linarith
  · have hC := cap_nonneg hδ k
    have hk : (1 / 2 : ℝ) ^ (k + 1) ≤ 1 / 4 := by
      calc (1 / 2 : ℝ) ^ (k + 1) ≤ (1 / 2) ^ 2 :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        _ = _ := by norm_num
    have hz2 : z ≤ 1 / 2 := by linarith
    have hs : 0.8 ≤ √(1 - z ^ 2) := le_sqrt_of_sq_le (by nlinarith)
    refine ⟨by linarith, ?_⟩
    have hG := one_le_g_pow k
    unfold ratio at hr
    generalize g ^ k = G at *
    have h1 : 2.02 * δ ^ 3 ≤ 0.8 * wid δ k := by
      have h2 : (2.3272 * δ * G) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) hr
      have h3 : δ ^ 3 * G ^ 2 * 5.4 ≤ δ := by
        have : δ * (2.3272 * δ * G) ^ 2 ≤ δ * 1 := by gcongr
        have : 0 ≤ δ ^ 3 * G ^ 2 := by positivity
        nlinarith
      have hG2 : 0 < G ^ 2 := by positivity
      refine le_of_mul_le_mul_right ?_ hG2
      linarith
    calc _ ≤ 0.8 * wid δ k := h1
      _ ≤ _ := by gcongr

/-- **Every tile is seen**, by points of its own piece. -/
theorem image_subset {F : IsometricFilling M} {δ : ℝ} (hF : ProfileClose F (δ ^ 3))
    (hδ : 0 < δ) (hδ' : δ ≤ 0.374) {K : ℕ} (hr : ∀ k < K, ratio δ k ≤ 1)
    (hK : δ ^ 3 ≤ 0.1588 * (1 / 2) ^ K) (q : Σ k : Fin K, Fin (sectors δ k)) :
    rimChart '' tileSet ((1 / 2) ^ ((q.1 : ℕ) + 1))
        (2 * (1 / 2) ^ ((q.1 : ℕ) + 1) - cap δ q.1) (wid δ q.1)
        (sideL q.2 * (edge (wid δ q.1) * δ ^ 3))
        (sideR (sectors δ q.1) q.2 * (edge (wid δ q.1) * δ ^ 3)) ⊆
      (fun p => (anc F (2 * (q.2 : ℕ) * wid δ q.1) p,
        anc F (2 * (q.2 : ℕ) * wid δ q.1 + π / 2) p)) '' tilePiece F δ K q := by
  obtain ⟨⟨k, hk⟩, ⟨i, hi⟩⟩ := q
  simp only at hi ⊢
  rintro _ ⟨⟨z, t⟩, hq, rfl⟩
  rw [mem_tileSet] at hq
  obtain ⟨⟨hz1, hz2⟩, ht1, ht2⟩ := hq
  simp only at hz1 hz2 ht1 ht2
  have hε : 0 < δ ^ 3 := by positivity
  have hw : (0 : ℝ) < (1 / 2) ^ (k + 1) := by positivity
  have hz : 0 < z := hw.trans_le hz1
  obtain ⟨hz', hsϑ⟩ := tile_wide hδ hδ' (hr k hk) hz hz2
  have hs := sqrt_pos.2 (one_sub_sq_pos hz hz')
  have hϑ0 := wid_pos hδ hδ' k
  have hϑ := wid_le hδ hδ' k
  have hE : 0 < edge (wid δ k) * δ ^ 3 := by unfold edge; positivity
  have hL0 : 0 ≤ sideL i := by unfold sideL; split_ifs <;> norm_num
  have hR0 : 0 ≤ sideR (sectors δ k) i := by unfold sideR; split_ifs <;> norm_num
  have ht : |t| ≤ wid δ k := by
    have h1 : 0 ≤ sideL i * (edge (wid δ k) * δ ^ 3) / √(1 - z ^ 2) := by positivity
    have h2 : 0 ≤ sideR (sectors δ k) i * (edge (wid δ k) * δ ^ 3) / √(1 - z ^ 2) := by
      positivity
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hd := disk_coords hz hz' t
  obtain ⟨p, hp1, hp2⟩ := exists_anc_eq F (2 * i * wid δ k) (X := √(1 - z ^ 2) * cos t)
    (Y := √(1 - z ^ 2) * sin t) (by rw [sq_add_sq hz hz']; nlinarith [sq_nonneg z])
  have hX := cos_anc_of_eq hd.1 hp1
  have hY := cos_anc_of_eq hd.2 hp2
  refine ⟨p, ⟨mem_sector_self hw.le hz1 hz hz' hϑ ht hX hY, ?_⟩, Prod.ext hp1 hp2⟩
  rw [mem_iUnion]
  rintro ⟨⟨⟨⟨l, hl⟩, ⟨j, hj⟩⟩, hbef⟩, hmem⟩
  simp only [rawPiece] at hmem
  rcases hbef with h | ⟨h, hji⟩
  · -- a higher band
    simp only at h
    have hW : (2 : ℝ) * (1 / 2) ^ (k + 1) = (1 / 2) ^ k := by rw [pow_succ]; ring
    have hWl : 2 * (1 / 2 : ℝ) ^ (k + 1) ≤ (1 / 2) ^ (l + 1) := by
      rw [hW]
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) h
    have hKk : (1 / 2 : ℝ) ^ K ≤ (1 / 2) ^ (k + 1) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
    have hk0 : k ≠ 0 := by omega
    have hrr : 1.68 * ratio δ l ≤ 1.344 * ratio δ k := by
      have h1 : g ^ (l + 1) ≤ g ^ k := pow_le_pow_right₀ (by linarith [le_g]) h
      rw [pow_succ] at h1
      have h2 : g ^ l * 1.2599 ≤ g ^ l * g :=
        mul_le_mul_of_nonneg_left le_g (by linarith [one_le_g_pow l])
      have h3 : 0 ≤ g ^ l := by linarith [one_le_g_pow l]
      have h4 : 1.68 * g ^ l ≤ 1.344 * g ^ k := by linarith
      have h5 := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ 2.3272 * δ)
      unfold ratio
      linarith
    have hϑk := wid_le_ratio hδ hδ' k
    have hr1 := hr k hk
    refine not_mem_higher hF hε (W := 2 * (1 / 2) ^ (k + 1)) (r := ratio δ k) (r' := ratio δ l)
      (by linarith) hWl (ratio_nonneg hδ k) hr1 (ratio_nonneg hδ l) (hr l hl) hrr
      (wid_pos hδ hδ' l) (wid_le hδ hδ' l) (wid_le_ratio hδ hδ' l) hz hz' ?_ (by linarith) ?_
      hp1 hY hmem
    · have : ratio δ k * (1 / 2) ^ (k + 1) ≤ 1 * (1 / 2) ^ (k + 1) := by gcongr
      linarith
    · rwa [cap, ite_eq_right hk0] at hz2
  · -- the same band, an earlier sector
    simp only at h hji
    subst h
    obtain ⟨a, b, hab, hclose⟩ := exists_partner hF p
    obtain ⟨-, hu, hv⟩ := partner_frame hab hclose (2 * j * wid δ l)
    obtain ⟨-, hu', hv'⟩ := partner_frame hab hclose (2 * i * wid δ l)
    rw [hX] at hu'
    rw [hY] at hv'
    obtain ⟨n, rfl⟩ : ∃ n, i = j + n := ⟨i - j, by omega⟩
    have e : 2 * ((j + n : ℕ) : ℝ) * wid δ l = 2 * j * wid δ l + 2 * n * wid δ l := by
      push_cast
      ring
    rw [e] at hu' hv'
    refine not_mem_sector hε hs hϑ0 hϑ hsϑ (sectors_mul_wid hδ hδ' l) (by omega) (by omega) ht
      ?_ (fun h => ?_) hu hv hu' hv' hmem.1
    · rw [sideL, ite_eq_right (by omega), one_mul] at ht1
      linarith
    · rw [sideR, ite_eq_left (by omega), one_mul] at ht2
      linarith

/-- One tile of the filling. Here `c` is a constant for which the pairs of distances do not
increase area: `c = 1` for metric spaces, `c = π/4` for Riemannian surfaces. -/
theorem tilePiece_area {F : IsometricFilling M} {δ : ℝ} (hF : ProfileClose F (δ ^ 3))
    (hδ : 0 < δ) (hδ' : δ ≤ 0.374) {K : ℕ} (hr : ∀ k < K, ratio δ k ≤ 1)
    (hK : δ ^ 3 ≤ 0.1588 * (1 / 2) ^ K) {c : ℝ≥0∞}
    (hc : ∀ (φ : ℝ) (A : Set M), MeasurableSet A →
      volume ((fun p => (anc F φ p, anc F (φ + π / 2) p)) '' A) ≤ c * μH[2] A)
    (q : Σ k : Fin K, Fin (sectors δ k)) :
    ENNReal.ofReal (tileArea δ q.1 q.2) ≤ c * μH[2] (tilePiece F δ K q) := by
  refine le_trans ?_ ((measure_mono (image_subset hF hδ hδ' hr hK q)).trans
    (hc _ _ (measurableSet_tilePiece F δ K q)))
  obtain ⟨⟨k, hk⟩, ⟨i, hi⟩⟩ := q
  simp only
  have hϑ0 := wid_pos hδ hδ' k
  have hϑ := wid_le hδ hδ' k
  have hw : (0 : ℝ) < (1 / 2) ^ (k + 1) := by positivity
  have hE : 0 < edge (wid δ k) * δ ^ 3 := by unfold edge; positivity
  have hL0 : 0 ≤ sideL i := by unfold sideL; split_ifs <;> norm_num
  have hR0 : 0 ≤ sideR (sectors δ k) i := by unfold sideR; split_ifs <;> norm_num
  have hC := cap_nonneg hδ k
  have hCw : cap δ k ≤ (1 / 2) ^ (k + 1) := by
    unfold cap
    split_ifs with h
    · subst h
      have : δ ^ 4 ≤ 0.374 ^ 4 := pow_le_pow_left₀ hδ.le hδ' 4
      norm_num at this ⊢
      linarith
    · have hKk : (1 / 2 : ℝ) ^ K ≤ (1 / 2) ^ (k + 1) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
      calc _ ≤ (2.18 + 2.274 * 1) * δ ^ 3 := by gcongr; exact hr k hk
        _ ≤ _ := by linarith
  have hb1 := (tile_wide hδ hδ' (hr k hk) (z := 2 * (1 / 2) ^ (k + 1) - cap δ k) (by linarith)
    le_rfl).1
  refine le_trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_)) (tile_bound hw (by linarith) hb1
    (by linarith) hϑ0.le (by linarith [pi_gt_three]) (mul_nonneg hL0 hE.le)
    (mul_nonneg hR0 hE.le) (arcsin_band_le k))
  unfold tileArea
  ring

/-- **The covering count.** -/
theorem area_ge_of_pair_bound {F : IsometricFilling M} {δ : ℝ} (hF : ProfileClose F (δ ^ 3))
    (hδ : 0 < δ) {c : ℝ≥0∞} (hc : ∀ (φ : ℝ) (A : Set M), MeasurableSet A →
      volume ((fun p => (anc F φ p, anc F (φ + π / 2) p)) '' A) ≤ c * μH[2] A) :
    ENNReal.ofReal (2 * π - 45 * δ ^ 2) ≤ c * μH[2] (univ : Set M) := by
  have hπ4 := pi_lt_d4
  rcases le_or_gt δ 0.374 with hδ' | hbig
  swap
  · rw [ENNReal.ofReal_of_nonpos]
    · exact zero_le
    · have : (0.374 : ℝ) ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ (by norm_num) hbig.le 2
      norm_num at this
      linarith
  obtain ⟨K, hr, hK, hloss⟩ := exists_bands hδ hδ'
  have htot : 2 * π - 45 * δ ^ 2 ≤
      ∑ q : Σ k : Fin K, Fin (sectors δ k), tileArea δ q.1 q.2 := by
    have e : ∑ q : Σ k : Fin K, Fin (sectors δ k), tileArea δ q.1 q.2 =
        ∑ k ∈ Finset.range K, ∑ i ∈ Finset.range (sectors δ k), tileArea δ k i := by
      rw [Fintype.sum_sigma, Finset.sum_range]
      exact Finset.sum_congr rfl fun k _ => (Finset.sum_range fun i => tileArea δ k i).symm
    rw [e]
    refine le_trans ?_ (Finset.sum_le_sum fun k _ => band_bound hδ hδ' k)
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_half]
    have : 2 * π * (1 / 2) ^ K ≤ 6.2832 * (1 / 2) ^ K := by
      gcongr
      linarith
    linarith
  calc ENNReal.ofReal (2 * π - 45 * δ ^ 2)
      ≤ ENNReal.ofReal (∑ q : Σ k : Fin K, Fin (sectors δ k), tileArea δ q.1 q.2) :=
        ENNReal.ofReal_le_ofReal htot
    _ ≤ ∑ q : Σ k : Fin K, Fin (sectors δ k), ENNReal.ofReal (tileArea δ q.1 q.2) :=
        Finset.le_sum_of_subadditive _ ENNReal.ofReal_zero.le
          (fun _ _ => ENNReal.ofReal_add_le) _ _
    _ ≤ ∑ q, c * μH[2] (tilePiece F δ K q) :=
        Finset.sum_le_sum fun q _ => tilePiece_area hF hδ hδ' hr hK hc q
    _ = c * μH[2] (⋃ q, tilePiece F δ K q) := by
        rw [← Finset.mul_sum, measure_iUnion (pairwise_disjoint_tilePiece F δ K)
          (measurableSet_tilePiece F δ K), tsum_fintype]
    _ ≤ c * μH[2] (univ : Set M) := by gcongr; exact subset_univ _

/-- The count in terms of `ε`. -/
theorem area_ge_rpow {F : IsometricFilling M} {ε : ℝ} (hF : ProfileClose F ε) (hε : 0 ≤ ε)
    {c : ℝ≥0∞} (hc : ∀ (φ : ℝ) (A : Set M), MeasurableSet A →
      volume ((fun p => (anc F φ p, anc F (φ + π / 2) p)) '' A) ≤ c * μH[2] A) :
    ENNReal.ofReal (2 * π - 45 * ε ^ (2 / 3 : ℝ)) ≤ c * μH[2] (univ : Set M) := by
  rcases hε.eq_or_lt with h0 | h0
  · -- exact profiles: let `δ → 0`
    subst h0
    rw [zero_rpow (by norm_num), mul_zero, sub_zero]
    have hlim : Filter.Tendsto
        (fun n : ℕ => ENNReal.ofReal (2 * π - 45 * (1 / ((n : ℝ) + 1)) ^ 2))
        Filter.atTop (nhds (ENNReal.ofReal (2 * π))) := by
      refine ENNReal.tendsto_ofReal ?_
      have h := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 2).const_mul 45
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
`μH[2]` of the filling is at least `2π - 45 ε^(2/3)`. -/
theorem metric_stability (F : IsometricFilling M) {ε : ℝ} (hε : 0 ≤ ε) (h : ProfileClose F ε) :
    ENNReal.ofReal (2 * π - 45 * ε ^ (2 / 3 : ℝ)) ≤ μH[2] (univ : Set M) := by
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
the rim up to `ε`, then the area of `M` is at least `2π - 45 ε^(2/3)`. In Mathlib's
normalization `μH[2]` is `4/π` times the area. -/
theorem riemannian_stability [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) 1 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ 2) x)]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) (fun x : M ↦ TangentSpace (𝓡∂ 2) x)]
    [IsRiemannianManifold (𝓡∂ 2) M] (F : IsometricFilling M)
    (hbd : (𝓡∂ 2).boundary M = range F.ι) {ε : ℝ} (hε : 0 ≤ ε) (h : ProfileClose F ε) :
    ENNReal.ofReal (4 / π * (2 * π - 45 * ε ^ (2 / 3 : ℝ))) ≤ μH[2] (univ : Set M) := by
  have hπ := pi_pos
  have h1 := area_ge_rpow h hε fun φ A hA =>
    volume_pair_image_le F.isometry_ι hbd (lipschitz_anc F φ) (lipschitz_anc F (φ + π / 2)) hA
  calc _ = ENNReal.ofReal (4 / π) * ENNReal.ofReal (2 * π - 45 * ε ^ (2 / 3 : ℝ)) :=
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
