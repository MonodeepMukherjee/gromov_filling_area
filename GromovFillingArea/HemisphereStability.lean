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
`M` is at least `2π - 1088 π ε^(2/3)`.

* `metric_stability`: for every compact metric filling `M`, with `μH[2]` as the area.
* `riemannian_stability`: for every compact `C¹` surface `M` with a continuous Riemannian metric,
  of any genus, with the Riemannian area `(π/4) μH[2]`.
* `metric_of_exact_profiles`, `riemannian_of_exact_profiles`: for `ε = 0` the area is at least
  `2π`, the area of the hemisphere.

The proof cuts the hemisphere into dyadic height bands `(2^-(k+1), 2^-k]`, and cuts band `k` into
`⌈8 n (5/3)^k⌉` equal sectors. In each tile the area is measured with the distances to two rim
points a quarter turn apart, chosen for that tile. The constant is not optimized: the bound is
positive only for `ε < 7.8 · 10⁻⁵`, and it exceeds `5.917` only for `ε` below about `10⁻⁶`.
-/

open MeasureTheory Metric Set Real
open scoped ENNReal NNReal

@[expose] public section

noncomputable section

namespace Stability

/-! ### One tile and one band -/

/-- The area seen in one tile of the band `(w, 2w]`. -/
theorem tile_bound {w ε ϑ : ℝ} (hw : 0 < w) (hw' : w ≤ 1 / 2) (hϑ : 0 < ϑ) (hϑw : ϑ ≤ w)
    (hε : 0 < ε) (hεw : 9 * ε ≤ 2 * w) :
    ENNReal.ofReal (2 * ϑ * w - ϑ ^ 3 / w - 38 * ϑ * ε - 14 * π * ε * w) ≤
      volume (rimChart '' tileSet (w + 10 * ε) (2 * w - 9 * ε) ϑ (7 * ε)) := by
  have hπ := pi_gt_three
  have hc : ϑ ^ 2 / (2 * (w + 10 * ε) ^ 2) ≤ ϑ ^ 2 / (2 * w ^ 2) := by
    gcongr
    linarith
  have hc1 : ϑ ^ 2 / (2 * w ^ 2) ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) (volume_rimChart_image_ge (by positivity)
    (by linarith) (by linarith) hϑ.le (by linarith) (by positivity) (by linarith))
  have e : ϑ ^ 3 / w = ϑ ^ 2 / (2 * w ^ 2) * (2 * ϑ * w) := by
    field_simp
  rw [e]
  have h0 : 0 ≤ ϑ ^ 2 / (2 * (w + 10 * ε) ^ 2) := by positivity
  generalize ϑ ^ 2 / (2 * (w + 10 * ε) ^ 2) = c' at *
  generalize ϑ ^ 2 / (2 * w ^ 2) = c at *
  have hN : 0 ≤ 38 * ϑ * ε + π * (7 * ε) * (2 * w - 9 * ε) :=
    add_nonneg (by positivity) (mul_nonneg (by positivity) (by linarith))
  have h1 := mul_nonneg h0 hN
  have h2 : 0 ≤ (c - c') * (2 * ϑ * w) := mul_nonneg (by linarith) (by positivity)
  have h3 : 0 ≤ π * ε * ε := by positivity
  nlinarith

/-- The number of sectors in band `k`. -/
def sectors (n k : ℕ) : ℕ := ⌈8 * (n : ℝ) * (5 / 3) ^ k⌉₊

theorem le_sectors (n k : ℕ) : 8 * (n : ℝ) * (5 / 3) ^ k ≤ sectors n k := Nat.le_ceil _

theorem sectors_le {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    (sectors n k : ℝ) ≤ 2 * (8 * (n : ℝ) * (5 / 3) ^ k) := by
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h2 : (1 : ℝ) ≤ (5 / 3) ^ k := one_le_pow₀ (by norm_num)
  have h3 := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 8 * (n : ℝ) * (5 / 3) ^ k)).le
  have h4 : 1 ≤ 8 * (n : ℝ) * (5 / 3) ^ k := by nlinarith
  exact h3.trans (by linarith)

theorem eight_le_sectors {n : ℕ} (hn : 1 ≤ n) (k : ℕ) : (8 : ℝ) ≤ sectors n k := by
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h2 : (1 : ℝ) ≤ (5 / 3) ^ k := one_le_pow₀ (by norm_num)
  refine le_trans ?_ (le_sectors n k)
  nlinarith

/-- The area seen in the whole band `k`, per band. -/
theorem band_bound {n k : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    2 * π * (1 / 2) ^ (k + 1) - π ^ 3 / (32 * n ^ 2) * (18 / 25) ^ k - 38 * π * ε -
        112 * π * ε * n * (5 / 6) ^ k ≤
      sectors n k * (2 * (π / sectors n k) * (1 / 2) ^ (k + 1) -
        (π / sectors n k) ^ 3 / (1 / 2) ^ (k + 1) - 38 * (π / sectors n k) * ε -
        14 * π * ε * (1 / 2) ^ (k + 1)) := by
  have hπ := pi_pos
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hm : (0 : ℝ) < sectors n k := by linarith [eight_le_sectors hn k]
  have h1 := le_sectors n k
  have h2 := sectors_le hn k
  have e1 : (18 / 25 : ℝ) ^ k * (((5 / 3) ^ k) ^ 2 * (1 / 2) ^ k) = 1 := by
    rw [← pow_mul, mul_comm k 2, pow_mul, ← mul_pow, ← mul_pow]
    norm_num
  have e2 : (5 / 6 : ℝ) ^ k = (5 / 3) ^ k * (1 / 2) ^ k := by
    rw [← mul_pow]
    norm_num
  rw [pow_succ, e2]
  have hx : (0 : ℝ) < (5 / 3) ^ k := by positivity
  have hy : (0 : ℝ) < (1 / 2) ^ k := by positivity
  have hq : (18 / 25 : ℝ) ^ k = 1 / (((5 / 3) ^ k) ^ 2 * (1 / 2) ^ k) := by
    rw [eq_div_iff (by positivity), e1]
  rw [hq]
  generalize (5 / 3 : ℝ) ^ k = x at *
  generalize (1 / 2 : ℝ) ^ k = y at *
  generalize (sectors n k : ℝ) = m at *
  have a1 : π ^ 3 / (m ^ 2 * (y * (1 / 2))) ≤ π ^ 3 / (32 * n ^ 2) * (1 / (x ^ 2 * y)) := by
    rw [div_mul_div_comm, mul_one]
    refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
    have : (8 * n * x) ^ 2 ≤ m ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
    nlinarith
  have a2 : 14 * π * ε * (m * (y * (1 / 2))) ≤ 112 * π * ε * n * (x * y) := by
    have : m * (y * (1 / 2)) ≤ 2 * (8 * n * x) * (y * (1 / 2)) := by gcongr
    calc _ ≤ 14 * π * ε * (2 * (8 * n * x) * (y * (1 / 2))) := by gcongr
      _ = _ := by ring
  have e : m * (2 * (π / m) * (y * (1 / 2)) - (π / m) ^ 3 / (y * (1 / 2)) - 38 * (π / m) * ε -
      14 * π * ε * (y * (1 / 2))) = 2 * π * (y * (1 / 2)) - π ^ 3 / (m ^ 2 * (y * (1 / 2))) -
      38 * π * ε - 14 * π * ε * (m * (y * (1 / 2))) := by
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

/-- The number of bands. -/
def bands (n : ℕ) : ℕ := Nat.log 2 (n ^ 2)

theorem two_pow_bands_le {n : ℕ} (hn : 1 ≤ n) : (2 : ℝ) ^ bands n ≤ (n : ℝ) ^ 2 := by
  exact_mod_cast Nat.pow_log_le_self 2 (by positivity : n ^ 2 ≠ 0)

theorem half_pow_bands_le {n : ℕ} (hn : 1 ≤ n) : (1 / 2 : ℝ) ^ bands n ≤ 2 / (n : ℝ) ^ 2 := by
  have h : (n : ℝ) ^ 2 < 2 ^ (bands n + 1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self one_lt_two (n ^ 2)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [one_div, inv_pow, ← one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  rw [pow_succ (2 : ℝ)] at h
  linarith

theorem bands_le (n : ℕ) : bands n ≤ 2 * n := by
  refine (Nat.log_mono_right (?_ : n ^ 2 ≤ 2 ^ (2 * n))).trans (Nat.log_pow one_lt_two _).le
  rw [mul_comm, pow_mul]
  exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le 2

/-- The half-width of a sector is at most the lower height of its band. -/
theorem halfwidth_le {n k : ℕ} (hn : 1 ≤ n) (hk : k < bands n) :
    π / sectors n k ≤ (1 / 2) ^ (k + 1) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hm : (0 : ℝ) < sectors n k := by linarith [eight_le_sectors hn k]
  have h1 : ((6 / 5 : ℝ) ^ k) ^ 2 ≤ n ^ 2 := by
    calc ((6 / 5 : ℝ) ^ k) ^ 2 = (36 / 25) ^ k := by
          rw [← pow_mul, mul_comm k 2, pow_mul]; norm_num
      _ ≤ 2 ^ k := pow_le_pow_left₀ (by norm_num) (by norm_num) k
      _ ≤ 2 ^ bands n := pow_le_pow_right₀ (by norm_num) hk.le
      _ ≤ _ := two_pow_bands_le hn
  have h2 : (6 / 5 : ℝ) ^ k ≤ n := (abs_le_of_sq_le_sq' h1 (by linarith)).2
  have e : (5 / 3 : ℝ) ^ k * (1 / 2) ^ k * (6 / 5) ^ k = 1 := by
    rw [← mul_pow, ← mul_pow]; norm_num
  have h3 := le_sectors n k
  rw [div_le_iff₀ hm, pow_succ]
  have hx : (0 : ℝ) < (5 / 3) ^ k := by positivity
  have hy : (0 : ℝ) < (1 / 2) ^ k := by positivity
  generalize (5 / 3 : ℝ) ^ k = x at *
  generalize (1 / 2 : ℝ) ^ k = y at *
  generalize (6 / 5 : ℝ) ^ k = v at *
  have h4 : 1 ≤ x * y * n := by
    rw [← e]
    gcongr
  have h5 : y * (1 / 2) * (8 * n * x) ≤ y * (1 / 2) * sectors n k := by gcongr
  nlinarith [pi_le_four]

/-- The total area seen in all bands. -/
theorem total_bound {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) (hεn : ε * (64 * n ^ 3) ≤ 1) :
    2 * π - 17 * π / n ^ 2 ≤ ∑ k ∈ Finset.range (bands n),
      (2 * π * (1 / 2) ^ (k + 1) - π ^ 3 / (32 * n ^ 2) * (18 / 25) ^ k - 38 * π * ε -
        112 * π * ε * n * (5 / 6) ^ k) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hπ := pi_pos
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_half, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul]
  have g1 := geom_sum_le (q := 18 / 25) (by norm_num) (by norm_num) (bands n)
  have g2 := geom_sum_le (q := 5 / 6) (by norm_num) (by norm_num) (bands n)
  have b1 := half_pow_bands_le hn
  have b2 : (bands n : ℝ) ≤ 2 * n := by exact_mod_cast bands_le n
  have hεn' : ε * n ≤ 1 / 64 / n ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have hπ2 : π ^ 2 ≤ 9.93 := by nlinarith [pi_lt_d2, pi_gt_three]
  have t1 : 2 * π * (1 / 2) ^ bands n ≤ 4 * (π / n ^ 2) := by
    calc _ ≤ 2 * π * (2 / n ^ 2) := by gcongr
      _ = _ := by ring
  have t2 : π ^ 3 / (32 * n ^ 2) * ∑ k ∈ Finset.range (bands n), (18 / 25 : ℝ) ^ k ≤
      1.2 * (π / n ^ 2) := by
    calc _ ≤ π ^ 3 / (32 * n ^ 2) * (1 / (1 - 18 / 25)) := by gcongr
      _ = π ^ 2 * (25 / 224) * (π / n ^ 2) := by field_simp; norm_num
      _ ≤ _ := by gcongr; linarith
  have t3 : (bands n : ℝ) * (38 * π * ε) ≤ 1.1875 * (π / n ^ 2) := by
    calc _ ≤ (2 * n) * (38 * π * ε) := by gcongr
      _ = 76 * π * (ε * n) := by ring
      _ ≤ 76 * π * (1 / 64 / n ^ 2) := by gcongr
      _ = _ := by ring
  have t4 : 112 * π * ε * n * ∑ k ∈ Finset.range (bands n), (5 / 6 : ℝ) ^ k ≤
      10.5 * (π / n ^ 2) := by
    calc _ ≤ 112 * π * ε * n * (1 / (1 - 5 / 6)) := by gcongr
      _ = 672 * π * (ε * n) := by ring
      _ ≤ 672 * π * (1 / 64 / n ^ 2) := by gcongr
      _ = _ := by ring
  have t5 : 0 < π / n ^ 2 := by positivity
  have e : 17 * π / n ^ 2 = 17 * (π / n ^ 2) := mul_div_assoc _ _ _
  rw [e]
  linarith

/-! ### The pieces of the filling -/

variable {M : Type*} [MetricSpace M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]

/-- The midpoint of sector `i` among `m` equal sectors of `(-π, π]`. -/
def mid (m i : ℕ) : ℝ := -π + (2 * i + 1) * (π / m)

/-- The piece of the filling for band `k` and sector `i`. -/
def tilePiece (F : IsometricFilling M) (n : ℕ) (q : Σ k : Fin (bands n), Fin (sectors n k)) :
    Set M :=
  piece F ((1 / 2) ^ ((q.1 : ℕ) + 1)) ((1 / 2) ^ (q.1 : ℕ))
    (mid (sectors n q.1) q.2 - π / sectors n q.1) (mid (sectors n q.1) q.2 + π / sectors n q.1)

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

theorem pairwise_disjoint_tilePiece (F : IsometricFilling M) (n : ℕ) :
    Pairwise (Function.onFun Disjoint (tilePiece F n)) := by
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

/-- **The covering count.** Here `c` is a constant for which the pairs of distances do not increase
area: `c = 1` for metric spaces, `c = π/4` for Riemannian surfaces. -/
theorem area_ge_of_pair_bound {F : IsometricFilling M} {ε : ℝ} (hF : ProfileClose F ε)
    (hε : 0 < ε) {n : ℕ} (hn : 1 ≤ n) (hεn : ε * (64 * n ^ 3) ≤ 1) {c : ℝ≥0∞}
    (hc : ∀ (φ : ℝ) (A : Set M), MeasurableSet A →
      volume ((fun p => (anc F φ p, anc F (φ + π / 2) p)) '' A) ≤ c * μH[2] A) :
    ENNReal.ofReal (2 * π - 17 * π / n ^ 2) ≤ c * μH[2] (univ : Set M) := by
  have hπ := pi_pos
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set T : ℕ → ℝ := fun k => 2 * (π / sectors n k) * (1 / 2) ^ (k + 1) -
    (π / sectors n k) ^ 3 / (1 / 2) ^ (k + 1) - 38 * (π / sectors n k) * ε -
    14 * π * ε * (1 / 2) ^ (k + 1) with hT
  have hm : ∀ k, (0 : ℝ) < sectors n k := fun k => by linarith [eight_le_sectors hn k]
  have tile : ∀ q : Σ k : Fin (bands n), Fin (sectors n k),
      ENNReal.ofReal (T q.1) ≤ c * μH[2] (tilePiece F n q) := by
    rintro ⟨⟨k, hk⟩, ⟨i, hi⟩⟩
    have hw : (0 : ℝ) < (1 / 2) ^ (k + 1) := by positivity
    have hw2 : (1 / 2 : ℝ) ^ (k + 1) ≤ 1 / 2 := by
      calc (1 / 2 : ℝ) ^ (k + 1) ≤ (1 / 2) ^ 1 :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        _ = _ := pow_one _
    have hw3 : (1 / 2 : ℝ) ^ k = 2 * (1 / 2) ^ (k + 1) := by rw [pow_succ]; ring
    have hϑ := halfwidth_le hn hk
    have hϑ0 : 0 < π / (sectors n k : ℝ) := div_pos hπ (hm k)
    have hϑ4 : π / (sectors n k : ℝ) ≤ π / 4 :=
      div_le_div_of_nonneg_left hπ.le (by norm_num) (by linarith [eight_le_sectors hn k])
    have hεw : 9 * ε ≤ 2 * (1 / 2) ^ (k + 1) := by
      have h1 : (1 / 2 : ℝ) ^ bands n ≤ (1 / 2) ^ (k + 1) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
      have h2 : 1 / (n : ℝ) ^ 2 ≤ (1 / 2) ^ bands n := by
        rw [one_div_pow]
        exact one_div_le_one_div_of_le (by positivity) (two_pow_bands_le hn)
      have h3 : 9 * ε ≤ 1 / (n : ℝ) ^ 2 := by
        rw [le_div_iff₀ (by positivity)]
        have : ε * n ^ 2 * 1 ≤ ε * n ^ 2 * n := by gcongr
        have : 0 < ε * n ^ 2 := by positivity
        nlinarith
      linarith
    have hi' : (i : ℝ) + 1 ≤ sectors n k := by exact_mod_cast hi
    have hmϑ : (sectors n k : ℝ) * (π / sectors n k) = π := mul_div_cancel₀ _ (hm k).ne'
    have hsub := image_subset hF hε (zl := (1 / 2) ^ (k + 1)) (zh := (1 / 2) ^ k)
      (φ := mid (sectors n k) i) (ϑ := π / sectors n k) hw.le
      (pow_le_one₀ (by norm_num) (by norm_num)) hϑ hϑ4
      (by unfold mid; nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) i) hϑ0.le])
      (by unfold mid; nlinarith [mul_le_mul_of_nonneg_right hi' hϑ0.le])
    refine (tile_bound hw hw2 hϑ0 hϑ hε hεw).trans ?_
    rw [← hw3]
    exact (measure_mono hsub).trans (hc _ _ (measurableSet_piece F _ _ _ _))
  calc ENNReal.ofReal (2 * π - 17 * π / n ^ 2)
      ≤ ENNReal.ofReal (∑ k ∈ Finset.range (bands n), sectors n k * T k) :=
        ENNReal.ofReal_le_ofReal ((total_bound hn hε hεn).trans
          (Finset.sum_le_sum fun k _ => band_bound hn hε))
    _ ≤ ∑ k ∈ Finset.range (bands n), ENNReal.ofReal (sectors n k * T k) :=
        Finset.le_sum_of_subadditive _ ENNReal.ofReal_zero.le
          (fun _ _ => ENNReal.ofReal_add_le) _ _
    _ = ∑ q : Σ k : Fin (bands n), Fin (sectors n k), ENNReal.ofReal (T q.1) := by
        rw [Fintype.sum_sigma, Finset.sum_range]
        refine Finset.sum_congr rfl fun k _ => ?_
        change _ = ∑ _y : Fin (sectors n k), ENNReal.ofReal (T k)
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    _ ≤ ∑ q, c * μH[2] (tilePiece F n q) := Finset.sum_le_sum fun q _ => tile q
    _ = c * μH[2] (⋃ q, tilePiece F n q) := by
        rw [← Finset.mul_sum, measure_iUnion (pairwise_disjoint_tilePiece F n)
          (fun q => measurableSet_piece F _ _ _ _), tsum_fintype]
    _ ≤ c * μH[2] (univ : Set M) := by gcongr; exact subset_univ _

/-- The count in terms of `ε`. -/
theorem area_ge_rpow {F : IsometricFilling M} {ε : ℝ} (hF : ProfileClose F ε) (hε : 0 ≤ ε)
    {c : ℝ≥0∞} (hc : ∀ (φ : ℝ) (A : Set M), MeasurableSet A →
      volume ((fun p => (anc F φ p, anc F (φ + π / 2) p)) '' A) ≤ c * μH[2] A) :
    ENNReal.ofReal (2 * π - 1088 * π * ε ^ (2 / 3 : ℝ)) ≤ c * μH[2] (univ : Set M) := by
  have hπ := pi_pos
  rcases hε.eq_or_lt with h0 | h0
  · -- exact profiles: let `n → ∞`
    subst h0
    rw [zero_rpow (by norm_num), mul_zero, sub_zero]
    have hlim : Filter.Tendsto (fun n : ℕ => ENNReal.ofReal (2 * π - 17 * π / (n : ℝ) ^ 2))
        Filter.atTop (nhds (ENNReal.ofReal (2 * π))) := by
      refine ENNReal.tendsto_ofReal ?_
      have h := (tendsto_const_nhds (x := 17 * π)).div_atTop
        ((Filter.tendsto_pow_atTop two_ne_zero).comp (tendsto_natCast_atTop_atTop (R := ℝ)))
      simpa using h.const_sub (2 * π)
    refine le_of_tendsto hlim (Filter.eventually_atTop.2 ⟨1, fun n hn => ?_⟩)
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    refine area_ge_of_pair_bound (ε := 1 / (64 * n ^ 3)) (fun p => ?_) (by positivity) hn
      (one_div_mul_cancel (by positivity)).le hc
    obtain ⟨a, ha⟩ := hF p
    exact ⟨a, fun x => (ha x).trans (by positivity)⟩
  obtain ⟨δ, hδ, hδ3⟩ : ∃ δ : ℝ, 0 < δ ∧ ε = δ ^ 3 :=
    ⟨ε ^ (1 / 3 : ℝ), by positivity, by
      rw [← rpow_natCast, ← rpow_mul hε]; norm_num⟩
  have hpow : ε ^ (2 / 3 : ℝ) = δ ^ 2 := by
    rw [hδ3, ← rpow_natCast, ← rpow_mul hδ.le, ← rpow_natCast]
    norm_num
  rw [hpow]
  rcases le_or_gt δ (1 / 4) with h4 | h4
  · set n := ⌊1 / (4 * δ)⌋₊ with hn
    have h1 : 1 ≤ 1 / (4 * δ) := by rw [le_div_iff₀ (by positivity)]; linarith
    have hn1 : 1 ≤ n := Nat.one_le_floor_iff _ |>.2 h1
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    have hle : (n : ℝ) ≤ 1 / (4 * δ) := Nat.floor_le (by positivity)
    have hlt : 1 / (4 * δ) < n + 1 := Nat.lt_floor_add_one _
    rw [le_div_iff₀ (by positivity)] at hle
    rw [div_lt_iff₀ (by positivity)] at hlt
    have hεn : ε * (64 * n ^ 3) ≤ 1 := by
      calc ε * (64 * n ^ 3) = (n * (4 * δ)) ^ 3 := by rw [hδ3]; ring
        _ ≤ 1 := pow_le_one₀ (by positivity) hle
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) (area_ge_of_pair_bound hF h0 hn1 hεn hc)
    have h8 : 1 ≤ 8 * δ * n := by nlinarith
    have : 17 * π / n ^ 2 ≤ 1088 * π * δ ^ 2 := by
      rw [div_le_iff₀ (by positivity)]
      have : 1 ≤ (8 * δ * n) ^ 2 := one_le_pow₀ h8
      nlinarith
    linarith
  · rw [ENNReal.ofReal_of_nonpos]
    · exact zero_le
    · have : (1 / 4 : ℝ) ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ (by norm_num) h4.le 2
      nlinarith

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
`μH[2]` of the filling is at least `2π - 1088 π ε^(2/3)`. -/
theorem metric_stability (F : IsometricFilling M) {ε : ℝ} (hε : 0 ≤ ε) (h : ProfileClose F ε) :
    ENNReal.ofReal (2 * π - 1088 * π * ε ^ (2 / 3 : ℝ)) ≤ μH[2] (univ : Set M) := by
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
the rim up to `ε`, then the area of `M` is at least `2π - 1088 π ε^(2/3)`. In Mathlib's
normalization `μH[2]` is `4/π` times the area. -/
theorem riemannian_stability [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) 1 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ 2) x)]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) (fun x : M ↦ TangentSpace (𝓡∂ 2) x)]
    [IsRiemannianManifold (𝓡∂ 2) M] (F : IsometricFilling M)
    (hbd : (𝓡∂ 2).boundary M = range F.ι) {ε : ℝ} (hε : 0 ≤ ε) (h : ProfileClose F ε) :
    ENNReal.ofReal (4 / π * (2 * π - 1088 * π * ε ^ (2 / 3 : ℝ))) ≤ μH[2] (univ : Set M) := by
  have hπ := pi_pos
  have h1 := area_ge_rpow h hε fun φ A hA =>
    volume_pair_image_le F.isometry_ι hbd (lipschitz_anc F φ) (lipschitz_anc F (φ + π / 2)) hA
  calc _ = ENNReal.ofReal (4 / π) * ENNReal.ofReal (2 * π - 1088 * π * ε ^ (2 / 3 : ℝ)) :=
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
