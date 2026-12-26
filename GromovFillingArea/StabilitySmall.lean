/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.StabilityFine

/-!
# Stability of the hemisphere for small `ε`

If a filling is `ε`-close to the hemisphere in the sense of `ProfileClose`, then its area is at
least `2π - 11.2 ε^(4/5) - 24 ε^(9/10)` for `ε ≤ 10⁻⁵`. In particular the constant `31` in
`metric_stability_four_fifths` can be replaced by `19` for `ε ≤ 10⁻⁵`, and by any number above
`11.2` for small enough `ε`.

We use the fine count of `StabilityFine` with `N ≈ 1.4237 ε^(-1/5)` sectors and
`J ≈ 0.5591 ε^(-1/5)` pieces. To leading order the sides of the sectors cost `4.473 ε^(4/5)`, the
cuts cost `4.473 ε^(4/5)`, and the chords cost `2.236 ε^(4/5)`.
-/

open MeasureTheory Metric Set Real
open scoped ENNReal NNReal

@[expose] public section

noncomputable section

namespace Stability

/-! ### Bounds for the cuts -/

theorem Fine.areaCut_le {N J : ℕ} {ε η s σ κ : ℝ} (h : Fine N J ε η s σ)
    (hκ : ε ≤ κ * sin (pieceLen J)) (hσ : σ ≤ 0.01 * ε) {i : ℕ} (hi : 0 < i) (hiJ : i < J) :
    areaCut J ε η σ i ≤
      2 * (ε * (1 + 64.1 * κ)) * (tan η * (cos (i * pieceLen J) + 5.14 * ε)) +
        3.5 * ε * tan η ^ 2 * (cos (i * pieceLen J) ^ 2 / sin (i * pieceLen J) + 10.6 * κ) := by
  have hε := h.eps_pos
  have hσ0 := h.σ_pos
  have ht := h.tan_pos
  have hR0 := h.reach_nonneg hi hiJ
  have hS := h.sin_pos hi hiJ
  have hSl := h.sin_cut hi hiJ
  have hε1 : ε ≤ 0.01 := by linarith [h.eps_cut, sin_le_one (pieceLen J)]
  have hl : 0 < sin (pieceLen J) := by linarith [h.η_cut, h.η_pos]
  have hκ0 : 0 < κ := pos_of_mul_pos_left (hε.trans_le hκ) hl.le
  have hκi : ε / sin (i * pieceLen J) ≤ κ := by
    rw [div_le_iff₀ hS]
    exact hκ.trans (mul_le_mul_of_nonneg_left hSl hκ0.le)
  have hR : reach J ε η σ i ≤ tan η * (cos (i * pieceLen J) + 5.14 * ε) :=
    mul_le_mul_of_nonneg_left (by linarith [h.cutWidth_le hi hiJ]) ht.le
  have hC1 := cos_le_one (i * pieceLen J)
  have hC0 : 0 ≤ cos (i * pieceLen J) + 5.14 * ε :=
    nonneg_of_mul_nonneg_right (hR0.trans hR) ht
  unfold areaCut
  generalize cos (i * pieceLen J) = C at *
  generalize sin (i * pieceLen J) = S at *
  have k1 : (3.5 * σ + 64 * ε) / S ≤ 64.1 * κ := by
    calc _ ≤ 64.1 * ε / S := by gcongr; linarith
      _ = 64.1 * (ε / S) := by ring
      _ ≤ _ := by gcongr
  have k2 : (C + 5.14 * ε) ^ 2 ≤ C ^ 2 + 10.6 * ε := by nlinarith
  have k3 : 3.5 * ε / S * reach J ε η σ i ^ 2 ≤
      3.5 * ε * tan η ^ 2 * (C ^ 2 / S + 10.6 * κ) := by
    calc _ ≤ 3.5 * ε / S * (tan η * (C + 5.14 * ε)) ^ 2 := by gcongr
      _ = 3.5 * ε * tan η ^ 2 * ((C + 5.14 * ε) ^ 2 / S) := by ring
      _ ≤ 3.5 * ε * tan η ^ 2 * ((C ^ 2 + 10.6 * ε) / S) := by gcongr
      _ = 3.5 * ε * tan η ^ 2 * (C ^ 2 / S + 10.6 * (ε / S)) := by ring
      _ ≤ _ := by gcongr
  have k4 : 2 * (ε * (1 + (3.5 * σ + 64 * ε) / S)) * reach J ε η σ i ≤
      2 * (ε * (1 + 64.1 * κ)) * (tan η * (C + 5.14 * ε)) := by gcongr
  linarith

theorem Fine.sum_areaCut_le {N J : ℕ} {ε η s σ κ : ℝ} (h : Fine N J ε η s σ)
    (hκ : ε ≤ κ * sin (pieceLen J)) (hσ : σ ≤ 0.01 * ε) (hJ : 6 ≤ J) :
    ∑ i ∈ Finset.range (J - 1), areaCut J ε η σ (i + 1) ≤
      2 * (ε * (1 + 64.1 * κ)) * (tan η * (1 / pieceLen J - 1 / 2 + 5.14 * J * ε)) +
        3.5 * ε * tan η ^ 2 * (0.77 * √J / pieceLen J + 10.6 * J * κ) := by
  have hε := h.eps_pos
  have ht := h.tan_pos
  have hl := h.len_pos
  have hsl : 0 < sin (pieceLen J) := by linarith [h.η_cut, h.η_pos, h.σ_pos]
  have hκ0 : 0 < κ := pos_of_mul_pos_left (hε.trans_le hκ) hsl.le
  obtain ⟨n, hn⟩ : ∃ n, J = n + 1 := ⟨J - 1, by omega⟩
  have hnJ : (n : ℝ) + 1 = J := by rw [hn]; push_cast; ring
  have hm : ((n : ℝ) + 1) * pieceLen J = π / 2 := by rw [hnJ]; exact h.mul_len
  have e : J - 1 = n := by omega
  rw [e]
  refine (Finset.sum_le_sum fun i hi => h.areaCut_le hκ hσ (i := i + 1) (by omega)
    (by have := Finset.mem_range.1 hi; omega)).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, nsmul_eq_mul]
  have s1 := sum_cos_le hl hm
  have s2 := sum_cos_sq_div_sin_le (by omega : 5 ≤ n) hl hm
  rw [hnJ] at s2
  push_cast
  have n1 : (n : ℝ) * (5.14 * ε) ≤ 5.14 * J * ε := by
    rw [← hnJ]
    linarith
  have n2 : (n : ℝ) * (10.6 * κ) ≤ 10.6 * J * κ := by
    rw [← hnJ]
    linarith
  gcongr

/-! ### The parameters -/

/-- Everything we need to know about the parameters. Here `d = ε^(1/5)`. -/
structure Small (d : ℝ) (N J : ℕ) (η : ℝ) : Prop where
  pos : 0 < d
  le : d ≤ 0.1
  N_ge : 1.4237 ≤ N * d
  N_le : N * d ≤ 1.4237 + d
  J_ge : 0.5591 ≤ J * d
  J_le : J * d ≤ 0.5591 + d
  mul_η : N * η = π

theorem exists_small {d : ℝ} (h0 : 0 < d) (h1 : d ≤ 0.1) : ∃ N J η, Small d N J η := by
  have key : ∀ {a : ℝ}, 0 < a → a ≤ ⌈a / d⌉₊ * d ∧ ⌈a / d⌉₊ * d ≤ a + d := fun {a} ha => by
    have g1 := Nat.le_ceil (a / d)
    have g2 := (Nat.ceil_lt_add_one (by positivity : 0 ≤ a / d)).le
    rw [div_le_iff₀ h0] at g1
    refine ⟨g1, (mul_le_mul_of_nonneg_right g2 h0.le).trans_eq ?_⟩
    field_simp
  obtain ⟨a1, a2⟩ := key (a := 1.4237) (by norm_num)
  obtain ⟨b1, b2⟩ := key (a := 0.5591) (by norm_num)
  refine ⟨⌈1.4237 / d⌉₊, ⌈0.5591 / d⌉₊, π / ⌈1.4237 / d⌉₊, h0, h1, a1, a2, b1, b2, ?_⟩
  have : (0 : ℝ) < ⌈1.4237 / d⌉₊ := pos_of_mul_pos_left (by linarith) h0.le
  field_simp

namespace Small

variable {d : ℝ} {N J : ℕ} {η : ℝ}

theorem N_pos (h : Small d N J η) : (0 : ℝ) < N :=
  pos_of_mul_pos_left (by linarith [h.N_ge]) h.pos.le

theorem J_pos (h : Small d N J η) : (0 : ℝ) < J :=
  pos_of_mul_pos_left (by linarith [h.J_ge]) h.pos.le

theorem six_le (h : Small d N J η) : 6 ≤ J := by
  by_contra h1
  have h2 : (J : ℝ) ≤ 5 := by exact_mod_cast (by omega : J ≤ 5)
  nlinarith [h.J_ge, h.le, h.pos]

theorem η_pos (h : Small d N J η) : 0 < η :=
  pos_of_mul_pos_right (by rw [h.mul_η]; exact pi_pos) h.N_pos.le

theorem η_le (h : Small d N J η) : η ≤ 2.2067 * d := by
  have h1 : η * 1.4237 ≤ η * (N * d) := mul_le_mul_of_nonneg_left h.N_ge h.η_pos.le
  have h2 : η * (N * d) = π * d := by rw [← h.mul_η]; ring
  have h3 : π * d ≤ 3.1416 * d := mul_le_mul_of_nonneg_right pi_lt_d4.le h.pos.le
  linarith [h.pos]

theorem mul_len (h : Small d N J η) : J * pieceLen J = π / 2 := by
  have := h.J_pos
  unfold pieceLen
  field_simp

theorem len_pos (h : Small d N J η) : 0 < pieceLen J := by
  have := h.J_pos
  unfold pieceLen
  positivity

theorem len_ge (h : Small d N J η) : 2.383 * d ≤ pieceLen J := by
  have h1 : pieceLen J * (J * d) ≤ pieceLen J * 0.6591 :=
    mul_le_mul_of_nonneg_left (by linarith [h.J_le, h.le]) h.len_pos.le
  have h2 : pieceLen J * (J * d) = π / 2 * d := by rw [← h.mul_len]; ring
  have h3 : 3.1415 * d ≤ π * d := mul_le_mul_of_nonneg_right pi_gt_d4.le h.pos.le
  linarith [h.pos]

theorem half_len_le (h : Small d N J η) : pieceLen J / 2 ≤ 1.4048 * d := by
  have h1 : pieceLen J * 0.5591 ≤ pieceLen J * (J * d) :=
    mul_le_mul_of_nonneg_left h.J_ge h.len_pos.le
  have h2 : pieceLen J * (J * d) = π / 2 * d := by rw [← h.mul_len]; ring
  have h3 : π * d ≤ 3.1416 * d := mul_le_mul_of_nonneg_right pi_lt_d4.le h.pos.le
  linarith [h.pos]

theorem sin_len_ge (h : Small d N J η) : 2.34 * d ≤ sin (pieceLen J) := by
  have hd := h.pos
  have h1 := h.len_ge
  have h2 := h.half_len_le
  have h3 := h.le
  have h4 : sin (2.383 * d) ≤ sin (pieceLen J) :=
    sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) (by linarith [pi_gt_three]) h1
  have h5 := sin_gt_sub_cube (x := 2.383 * d) (by positivity)
  have h6 : d ^ 2 ≤ 0.1 ^ 2 := by gcongr
  have h7 : d * d ^ 2 ≤ d * 0.1 ^ 2 := by gcongr
  norm_num at h7
  nlinarith

theorem pow_le (h : Small d N J η) (k : ℕ) : d ^ (k + 1) ≤ 0.1 ^ k * d := by
  rw [pow_succ]
  have := h.le
  have := h.pos
  gcongr

theorem tan_le (h : Small d N J η) : tan η ≤ η * (1 + 0.169 * d) := by
  have hη := h.η_pos
  have h1 := h.η_le
  have h2 := h.le
  have hd := h.pos
  have h3 := tan_sub_le_sharp hη.le (by linarith)
  have h4 : η ^ 2 ≤ (2.2067 * d) ^ 2 := by gcongr
  have h5 := h.pow_le 1
  norm_num at h5
  have h6 : η ^ 2 ≤ 0.48696 * d := by nlinarith
  have h7 : η ^ 2 / 3 * (1 + 0.75 * η ^ 2) ≤ 0.48696 * d / 3 * (1 + 0.75 * 0.048696) := by
    gcongr
    linarith
  have h8 : η * (η ^ 2 / 3 * (1 + 0.75 * η ^ 2)) ≤ η * (0.169 * d) :=
    mul_le_mul_of_nonneg_left (by linarith) hη.le
  linarith

theorem fine (h : Small d N J η) : Fine N J (d ^ 5) η (d ^ 5 * (1 + 1.45 * η)) (d ^ 10) := by
  have hη := h.η_pos
  have h1 := h.η_le
  have h2 := h.le
  have hd := h.pos
  have h3 := h.sin_len_ge
  have p5 := h.pow_le 4
  have p10 := h.pow_le 9
  norm_num at p5 p10
  have hN1 : d ≤ η := by
    have g1 : η * (N * d) ≤ η * 1.5237 :=
      mul_le_mul_of_nonneg_left (by linarith [h.N_le]) hη.le
    have g2 : η * (N * d) = π * d := by rw [← h.mul_η]; ring
    nlinarith [pi_gt_three]
  refine ⟨by have := h.six_le; omega, by positivity, by positivity, hη, by positivity, ?_, ?_,
    by linarith, by linarith, by linarith, h.mul_η⟩
  · nlinarith
  · have hs : sin η ≤ η := sin_le hη.le
    have hc : 1 - η ^ 2 / 2 ≤ cos η := one_sub_sq_div_two_le_cos
    have hη2 : η ≤ 0.2207 := by linarith
    have q : η ^ 2 ≤ 0.2207 * η := by nlinarith
    have hc3 : 1 - 1.5 * η ^ 2 ≤ cos η ^ 3 := by
      have g1 : (1 - η ^ 2 / 2) ^ 3 ≤ cos η ^ 3 := pow_le_pow_left₀ (by nlinarith) hc 3
      have g2 : 1 - 1.5 * η ^ 2 ≤ (1 - η ^ 2 / 2) ^ 3 := by
        have : 0 ≤ (η ^ 2) ^ 2 * (0.75 - η ^ 2 / 8) := mul_nonneg (by positivity) (by nlinarith)
        linarith
      linarith
    have hm : 1 + sin η < (1 + 1.45 * η) * cos η ^ 3 := by
      have g1 : (1 + 1.45 * η) * (1 - 1.5 * η ^ 2) ≤ (1 + 1.45 * η) * cos η ^ 3 := by gcongr
      have g2 : η * η ^ 2 ≤ 0.2207 * (0.2207 * η) := by
        calc _ ≤ 0.2207 * η ^ 2 := by gcongr
          _ ≤ _ := by gcongr
      linarith
    calc _ < d ^ 5 * ((1 + 1.45 * η) * cos η ^ 3) := by gcongr
      _ = _ := by ring

/-! ### The four losses -/

theorem side_loss (h : Small d N J η) :
    N * (π * (d ^ 5 * (1 + 1.45 * η))) ≤ d ^ 4 * (4.4728 + 17.46 * d) := by
  have hd := h.pos
  have hπ := pi_lt_d4
  have hπ0 := pi_pos
  have e : N * (π * (d ^ 5 * (1 + 1.45 * η))) = d ^ 4 * (π * (N * d) + 1.45 * (π * π) * d) := by
    linear_combination (1.45 * π * d ^ 5) * h.mul_η
  rw [e]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity : 0 ≤ d ^ 4)
  have h1 : π * (N * d) ≤ 3.1416 * (1.4237 + d) := by gcongr; exact h.N_le
  have h2 : π * π * d ≤ 3.1416 * 3.1416 * d := by gcongr
  linarith

theorem N_tan_le (h : Small d N J η) : N * tan η ≤ π * (1 + 0.169 * d) := by
  have := mul_le_mul_of_nonneg_left h.tan_le h.N_pos.le
  rw [← h.mul_η]
  linarith

theorem tan_le' (h : Small d N J η) : tan η ≤ 2.2067 * d * (1 + 0.169 * d) := by
  have := h.pos
  exact h.tan_le.trans (by gcongr; exact h.η_le)

theorem inv_len (h : Small d N J η) : π * (1 / pieceLen J) = 2 * J := by
  have := h.len_pos
  have := h.mul_len
  field_simp
  linarith

theorem cut_loss (h : Small d N J η) :
    N * (2 * (2 * (d ^ 5 * (1 + 64.1 * (0.43 * d ^ 4))) *
      (tan η * (1 / pieceLen J - 1 / 2 + 5.14 * J * d ^ 5)))) ≤ d ^ 4 * (4.4728 + 2.7 * d) := by
  have hd := h.pos
  have hd1 := h.le
  have hπ := pi_lt_d4
  have hπ1 := pi_gt_d4
  have hJ := h.J_pos
  have p4 := h.pow_le 3
  have p5 := h.pow_le 4
  norm_num at p4 p5
  have hl : 0 ≤ 1 / pieceLen J - 1 / 2 := by
    have := h.inv_len
    have : (6 : ℝ) ≤ J := by exact_mod_cast h.six_le
    nlinarith
  have k1 : N * tan η * (1 / pieceLen J - 1 / 2 + 5.14 * J * d ^ 5) * d ≤
      (1 + 0.169 * d) * (1.1182 + 0.4305 * d) := by
    have g0 : (0 : ℝ) ≤ 5.14 * J * d ^ 5 := by positivity
    have g1 : π * (5.14 * J * d ^ 5) * d ≤ 3.1416 * (5.14 * 0.6591 * (1 / 10000 * d)) := by
      calc _ = π * (5.14 * (J * d) * d ^ 5) := by ring
        _ ≤ _ := by gcongr; linarith [h.J_le]
    have g2 : 3.1415 * d ≤ π * d := by gcongr
    calc _ ≤ π * (1 + 0.169 * d) * (1 / pieceLen J - 1 / 2 + 5.14 * J * d ^ 5) * d :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right h.N_tan_le (by linarith)) hd.le
      _ = (1 + 0.169 * d) * (2 * (J * d) - π * d / 2 + π * (5.14 * J * d ^ 5) * d) := by
          linear_combination ((1 + 0.169 * d) * d) * h.inv_len
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [h.J_le]) (by positivity)
  have ht : 0 ≤ tan η := h.fine.tan_pos.le
  have k0 : 0 ≤ N * tan η * (1 / pieceLen J - 1 / 2 + 5.14 * J * d ^ 5) * d := by positivity
  have k2 : 1 + 64.1 * (0.43 * d ^ 4) ≤ 1 + 0.0277 * d := by linarith
  calc _ = d ^ 4 * (4 * ((1 + 64.1 * (0.43 * d ^ 4)) *
        (N * tan η * (1 / pieceLen J - 1 / 2 + 5.14 * J * d ^ 5) * d))) := by ring
    _ ≤ d ^ 4 * (4 * ((1 + 0.0277 * d) * ((1 + 0.169 * d) * (1.1182 + 0.4305 * d)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (mul_le_mul k2 k1 k0 (by positivity)) (by norm_num)) (by positivity)
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity : 0 ≤ d ^ 4)
        nlinarith [mul_pos hd hd, mul_nonneg hd.le (sub_nonneg.2 hd1),
          mul_nonneg (mul_pos hd hd).le (sub_nonneg.2 hd1)]

theorem width_loss (h : Small d N J η) {r : ℝ} (hr : 0 < r) (hrd : r ^ 2 = d) :
    N * (2 * (3.5 * d ^ 5 * tan η ^ 2 *
      (0.77 * √J / pieceLen J + 10.6 * J * (0.43 * d ^ 4)))) ≤ d ^ 4 * (13.18 * r + 0.02 * d) := by
  have hd := h.pos
  have hd1 := h.le
  have hπ := pi_lt_d4
  have hπ0 := pi_pos
  have hJ := h.J_pos
  have hl := h.len_pos
  have p5 := h.pow_le 4
  norm_num at p5
  have ht : 0 ≤ tan η := h.fine.tan_pos.le
  have h1 : N * tan η ≤ π * 1.0169 := h.N_tan_le.trans (by gcongr; linarith)
  have h2 : tan η ≤ 2.2441 * d := h.tan_le'.trans (by nlinarith)
  have h3 : √J * r ≤ 0.8119 := by
    refine (abs_le_of_sq_le_sq' ?_ (by norm_num)).2
    rw [mul_pow, sq_sqrt hJ.le, hrd]
    norm_num
    linarith [h.J_le]
  have h4 : π * (0.77 * √J / pieceLen J + 10.6 * J * (0.43 * d ^ 4)) * d ^ 2 ≤
      1.54 * 0.6591 * 0.8119 * r + 0.00095 * d := by
    have g1 : (J * d) * (√J * r) ≤ 0.6591 * 0.8119 := by
      gcongr
      linarith [h.J_le]
    have g2 : π * (J * d) * d ^ 5 ≤ 3.1416 * 0.6591 * (1 / 10000 * d) := by
      gcongr
      linarith [h.J_le]
    have e : π * (0.77 * √J / pieceLen J + 10.6 * J * (0.43 * d ^ 4)) * d ^ 2 =
        1.54 * ((J * d) * (√J * r)) * r + 4.558 * (π * (J * d) * d ^ 5) := by
      rw [← hrd]
      linear_combination (0.77 * √J * r ^ 4) * h.inv_len
    rw [e]
    have := mul_le_mul_of_nonneg_right g1 hr.le
    linarith
  calc _ = d ^ 4 * (7 * d * (N * tan η) * tan η *
        (0.77 * √J / pieceLen J + 10.6 * J * (0.43 * d ^ 4))) := by ring
    _ ≤ d ^ 4 * (7 * d * (π * 1.0169) * (2.2441 * d) *
        (0.77 * √J / pieceLen J + 10.6 * J * (0.43 * d ^ 4))) := by gcongr
    _ = d ^ 4 * (7 * 1.0169 * 2.2441 *
        (π * (0.77 * √J / pieceLen J + 10.6 * J * (0.43 * d ^ 4)) * d ^ 2)) := by ring
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity : 0 ≤ d ^ 4)
        linarith

theorem chord_loss (h : Small d N J η) :
    N * (2 / 3 * (tan (pieceLen J / 2) - pieceLen J / 2) * tan η ^ 3 *
      (1 + 2 / 3 / pieceLen J)) ≤ d ^ 4 * (2.2366 + 11.63 * d) := by
  have hd := h.pos
  have hd1 := h.le
  have hπ := pi_lt_d4
  have hπ0 := pi_pos
  have hl := h.len_pos
  have ht : 0 ≤ tan η := h.fine.tan_pos.le
  have hu := h.half_len_le
  have p2 := h.pow_le 1
  norm_num at p2
  obtain ⟨u, hu1⟩ : ∃ u, u = pieceLen J / 2 := ⟨_, rfl⟩
  have hl2 : pieceLen J = 2 * u := by linarith
  have hu0 : 0 < u := by linarith
  rw [← hu1] at hu
  rw [hl2, mul_div_cancel_left₀ _ (two_ne_zero)]
  have k1 : tan u - u ≤ u ^ 3 / 3 * (1 + 0.149 * d) := by
    refine (tan_sub_le_sharp hu0.le (by linarith)).trans ?_
    have g : u ^ 2 ≤ (1.4048 * d) ^ 2 := by gcongr
    have g' : 0.75 * u ^ 2 ≤ 0.149 * d := by nlinarith
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have k2 : (tan u - u) * (1 + 2 / 3 / (2 * u)) ≤
      (1.4048 * d) ^ 2 * (1.4048 * d + 1 / 3) / 3 * (1 + 0.149 * d) := by
    calc _ ≤ u ^ 3 / 3 * (1 + 0.149 * d) * (1 + 2 / 3 / (2 * u)) := by gcongr
      _ = u ^ 2 * (u + 1 / 3) / 3 * (1 + 0.149 * d) := by
          field_simp
      _ ≤ _ := by gcongr
  have k3 : N * tan η * tan η ^ 2 ≤
      3.1416 * (1 + 0.169 * d) * (2.2067 * d * (1 + 0.169 * d)) ^ 2 :=
    mul_le_mul (h.N_tan_le.trans (by gcongr)) (pow_le_pow_left₀ ht h.tan_le' 2) (by positivity)
      (by positivity)
  have k0 : 0 ≤ (tan u - u) * (1 + 2 / 3 / (2 * u)) := by
    have := le_tan hu0.le (by linarith [pi_gt_three])
    exact mul_nonneg (by linarith) (by positivity)
  have k4 : (1 + 0.169 * d) ^ 3 * (1 + 0.149 * d) ≤ 1 + 0.69 * d := by
    have g1 : (1 + 0.169 * d) ^ 2 ≤ 1 + 0.341 * d := by nlinarith
    have g2 : (1 + 0.169 * d) * (1 + 0.149 * d) ≤ 1 + 0.321 * d := by nlinarith
    calc _ = (1 + 0.169 * d) ^ 2 * ((1 + 0.169 * d) * (1 + 0.149 * d)) := by ring
      _ ≤ (1 + 0.341 * d) * (1 + 0.321 * d) := by gcongr
      _ ≤ _ := by nlinarith
  calc _ = 2 / 3 * (N * tan η * tan η ^ 2 * ((tan u - u) * (1 + 2 / 3 / (2 * u)))) := by ring
    _ ≤ 2 / 3 * (3.1416 * (1 + 0.169 * d) * (2.2067 * d * (1 + 0.169 * d)) ^ 2 *
        ((1.4048 * d) ^ 2 * (1.4048 * d + 1 / 3) / 3 * (1 + 0.149 * d))) := by gcongr
    _ = d ^ 4 * (2 / 9 * 3.1416 * 2.2067 ^ 2 * 1.4048 ^ 2 * (1.4048 * d + 1 / 3) *
        ((1 + 0.169 * d) ^ 3 * (1 + 0.149 * d))) := by ring
    _ ≤ d ^ 4 * (2 / 9 * 3.1416 * 2.2067 ^ 2 * 1.4048 ^ 2 * (1.4048 * d + 1 / 3) *
        (1 + 0.69 * d)) := by gcongr
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity : 0 ≤ d ^ 4)
        nlinarith [mul_nonneg hd.le (sub_nonneg.2 hd1)]

theorem slab_loss (h : Small d N J η) : N * (8 * J * d ^ 10 * η) ≤ d ^ 4 * (0.01 * d) := by
  have hd := h.pos
  have p5 := h.pow_le 4
  norm_num at p5
  have hπ := pi_lt_d4
  have hπ0 := pi_pos
  have hJ := h.J_pos
  calc _ = d ^ 4 * (8 * π * (J * d) * d ^ 5) := by rw [← h.mul_η]; ring
    _ ≤ d ^ 4 * (8 * 3.1416 * 0.6591 * (1 / 10000 * d)) := by
        gcongr
        linarith [h.J_le, h.le]
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity : 0 ≤ d ^ 4)
        linarith

end Small

/-! ### The bound -/

variable {M : Type*} [MetricSpace M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]

/-- The bound in terms of `r = ε^(1/10)`. -/
theorem area_ge_tenth {F : IsometricFilling M} {r : ℝ} (hF : ProfileClose F (r ^ 10)) (h0 : 0 < r)
    (h1 : r ^ 2 ≤ 0.1) {c : ℝ≥0∞} (hc : ∀ (t₁ t₂ : ℝ) (A : Set M), MeasurableSet A →
      volume ((fun p => (anc F t₁ p, anc F t₂ p)) '' A) ≤ c * μH[2] A) :
    ENNReal.ofReal (2 * π - 11.2 * r ^ 8 - 24 * r ^ 9) ≤ c * μH[2] (univ : Set M) := by
  obtain ⟨d, hd⟩ : ∃ d, r ^ 2 = d := ⟨_, rfl⟩
  have hd0 : 0 < d := by rw [← hd]; positivity
  obtain ⟨N, J, η, h⟩ := exists_small hd0 (hd ▸ h1)
  have hF' : ProfileClose F (d ^ 5) := by rwa [← hd, ← pow_mul]
  refine (ENNReal.ofReal_le_ofReal ?_).trans (area_ge_of_fine hF' h.fine hc)
  have hf := h.fine
  have hd1 := h.le
  have p5 := h.pow_le 4
  norm_num at p5
  have c1 := hf.sum_areaCut_le (κ := 0.43 * d ^ 4)
    (by
      have := mul_le_mul_of_nonneg_left h.sin_len_ge (by positivity : 0 ≤ 0.43 * d ^ 4)
      have : 0 < d ^ 5 := by positivity
      linarith)
    (by
      have : d ^ 5 * d ^ 5 ≤ 0.01 * d ^ 5 := by gcongr; linarith
      linarith) h.six_le
  obtain ⟨n, hn⟩ : ∃ n, J = n + 1 := ⟨J - 1, by have := h.six_le; omega⟩
  have c2 : ∑ j ∈ Finset.range J, cos (j * pieceLen J) ^ 3 ≤ 1 + 2 / 3 / pieceLen J := by
    have := sum_cos_cube_le (n := n) h.len_pos (by
      rw [← h.mul_len]
      congr 1
      rw [hn]
      push_cast
      ring)
    rwa [← hn] at this
  have c3 : 2 / 3 * (tan (pieceLen J / 2) - pieceLen J / 2) * tan η ^ 3 *
      ∑ j ∈ Finset.range J, cos (j * pieceLen J) ^ 3 ≤
      2 / 3 * (tan (pieceLen J / 2) - pieceLen J / 2) * tan η ^ 3 * (1 + 2 / 3 / pieceLen J) := by
    have g1 := hf.chord_nonneg
    have g2 := hf.tan_pos
    exact mul_le_mul_of_nonneg_left c2 (by positivity)
  have l1 := h.side_loss
  have l2 := h.cut_loss
  have l3 := h.width_loss h0 hd
  have l4 := h.chord_loss
  have l5 := h.slab_loss
  have m1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left c1 zero_le_two) h.N_pos.le
  have m2 := mul_le_mul_of_nonneg_left c3 h.N_pos.le
  have e8 : r ^ 8 = d ^ 4 := by rw [← hd, ← pow_mul]
  have e9 : r ^ 9 = d ^ 4 * r := by rw [← hd]; ring
  have hr : r ≤ 0.31623 := by
    refine (abs_le_of_sq_le_sq' ?_ (by norm_num)).2
    norm_num at h1 ⊢
    linarith
  have hdr : d ≤ 0.31623 * r := by
    rw [← hd, sq]
    gcongr
  have fin : d ^ 4 * (31.82 * d) ≤ d ^ 4 * (10.064 * r) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hp : 0 ≤ d ^ 4 := by positivity
  have hpr : 0 ≤ d ^ 4 * r := by positivity
  rw [e8, e9]
  have e : N * (2 * η) = 2 * π := by rw [← h.mul_η]; ring
  linarith

theorem rpow_tenth {ε : ℝ} (hε : 0 ≤ ε) :
    (ε ^ (1 / 10 : ℝ)) ^ 10 = ε ∧ (ε ^ (1 / 10 : ℝ)) ^ 8 = ε ^ (4 / 5 : ℝ) ∧
      (ε ^ (1 / 10 : ℝ)) ^ 9 = ε ^ (9 / 10 : ℝ) := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [← rpow_natCast, ← rpow_mul hε] <;> norm_num

theorem tenth_le {ε : ℝ} (hε : 0 ≤ ε) (h : ε ≤ 1 / 100000) : (ε ^ (1 / 10 : ℝ)) ^ 2 ≤ 0.1 := by
  refine le_of_pow_le_pow_left₀ (n := 5) (by norm_num) (by norm_num) ?_
  rw [← pow_mul, (rpow_tenth hε).1]
  norm_num
  linarith

/-- The two-term bound for small `ε`. -/
theorem area_ge_small {F : IsometricFilling M} {ε : ℝ} (hF : ProfileClose F ε) (hε : 0 ≤ ε)
    (hε1 : ε ≤ 1 / 100000) {c : ℝ≥0∞} (hc : ∀ (t₁ t₂ : ℝ) (A : Set M), MeasurableSet A →
      volume ((fun p => (anc F t₁ p, anc F t₂ p)) '' A) ≤ c * μH[2] A) :
    ENNReal.ofReal (2 * π - 11.2 * ε ^ (4 / 5 : ℝ) - 24 * ε ^ (9 / 10 : ℝ)) ≤
      c * μH[2] (univ : Set M) := by
  rcases hε.eq_or_lt with h0 | h0
  · subst h0
    have := area_ge_four_fifths hF le_rfl hc
    rw [zero_rpow (by norm_num)] at this ⊢
    rw [zero_rpow (by norm_num)]
    simpa using this
  obtain ⟨e1, e2, e3⟩ := rpow_tenth hε
  rw [← e2, ← e3]
  exact area_ge_tenth (by rwa [e1]) (by positivity) (tenth_le hε hε1) hc

/-- For `ε ≤ 10⁻⁵` the second term is at most `7.6 ε^(4/5)`. -/
theorem second_term_le {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 100000) :
    11.2 * ε ^ (4 / 5 : ℝ) + 24 * ε ^ (9 / 10 : ℝ) ≤ 19 * ε ^ (4 / 5 : ℝ) := by
  obtain ⟨-, e2, e3⟩ := rpow_tenth hε
  have h1 := tenth_le hε hε1
  rw [← e2, ← e3]
  have h0 : 0 ≤ ε ^ (1 / 10 : ℝ) := by positivity
  generalize ε ^ (1 / 10 : ℝ) = r at *
  have hr : r ≤ 0.325 := by
    refine (abs_le_of_sq_le_sq' ?_ (by norm_num)).2
    norm_num at h1 ⊢
    linarith
  have : r ^ 8 * r ≤ r ^ 8 * 0.325 := by gcongr
  calc _ = 11.2 * r ^ 8 + 24 * (r ^ 8 * r) := by ring
    _ ≤ _ := by linarith

/-- For larger `ε` the bound with constant `31` is better than the two-term bound with `63`. -/
theorem two_terms_ge {ε : ℝ} (hε1 : 1 / 100000 ≤ ε) :
    31 * ε ^ (4 / 5 : ℝ) ≤ 11.2 * ε ^ (4 / 5 : ℝ) + 63 * ε ^ (9 / 10 : ℝ) := by
  have hε : 0 ≤ ε := by linarith
  obtain ⟨e1, e2, e3⟩ := rpow_tenth hε
  rw [← e2, ← e3]
  have h0 : 0 ≤ ε ^ (1 / 10 : ℝ) := by positivity
  have hr : 0.3162 ≤ ε ^ (1 / 10 : ℝ) := by
    refine le_of_pow_le_pow_left₀ (n := 10) (by norm_num) h0 ?_
    rw [e1]
    refine le_trans ?_ hε1
    norm_num
  generalize ε ^ (1 / 10 : ℝ) = r at *
  have : r ^ 8 * 0.3162 ≤ r ^ 8 * r := by gcongr
  have : 0 ≤ r ^ 8 := by positivity
  calc _ ≤ 11.2 * r ^ 8 + 63 * (r ^ 8 * r) := by linarith
    _ = _ := by ring

/-! ### Main theorems -/

/-- **Sharper stability for small `ε`, compact metric fillings.** For `ε ≤ 10⁻⁵`, the Hausdorff
area of an `ε`-close filling is at least `2π - 11.2 ε^(4/5) - 24 ε^(9/10)`. -/
theorem metric_stability_small (F : IsometricFilling M) {ε : ℝ} (hε : 0 ≤ ε)
    (hε1 : ε ≤ 1 / 100000) (h : ProfileClose F ε) :
    ENNReal.ofReal (2 * π - 11.2 * ε ^ (4 / 5 : ℝ) - 24 * ε ^ (9 / 10 : ℝ)) ≤
      μH[2] (univ : Set M) := by
  have := area_ge_small h hε hε1 (c := 1) fun t₁ t₂ A _ =>
    volume_pair_image_le_metric (lipschitz_anc F t₁) (lipschitz_anc F t₂) A
  rwa [one_mul] at this

/-- The constant `31` can be replaced by `19` for `ε ≤ 10⁻⁵`. -/
theorem metric_stability_nineteen (F : IsometricFilling M) {ε : ℝ} (hε : 0 ≤ ε)
    (hε1 : ε ≤ 1 / 100000) (h : ProfileClose F ε) :
    ENNReal.ofReal (2 * π - 19 * ε ^ (4 / 5 : ℝ)) ≤ μH[2] (univ : Set M) :=
  (ENNReal.ofReal_le_ofReal (by linarith [second_term_le hε hε1])).trans
    (metric_stability_small F hε hε1 h)

/-- **Two-term stability for every `ε`.** The leading constant is `11.2`. -/
theorem metric_stability_two_terms (F : IsometricFilling M) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ProfileClose F ε) :
    ENNReal.ofReal (2 * π - 11.2 * ε ^ (4 / 5 : ℝ) - 63 * ε ^ (9 / 10 : ℝ)) ≤
      μH[2] (univ : Set M) := by
  rcases le_total ε (1 / 100000) with h1 | h1
  · refine (ENNReal.ofReal_le_ofReal ?_).trans (metric_stability_small F hε h1 h)
    have : 0 ≤ ε ^ (9 / 10 : ℝ) := by positivity
    linarith
  · exact (ENNReal.ofReal_le_ofReal (by linarith [two_terms_ge h1])).trans
      (metric_stability_four_fifths F hε h)

open Bundle Manifold in
/-- **Sharper stability for small `ε`, Riemannian fillings of any genus.** For `ε ≤ 10⁻⁵`, the area
of an `ε`-close filling is at least `2π - 11.2 ε^(4/5) - 24 ε^(9/10)`. In Mathlib's normalization
`μH[2]` is `4/π` times the area. -/
theorem riemannian_stability_small [ChartedSpace (EuclideanHalfSpace 2) M]
    [IsManifold (𝓡∂ 2) 1 M] [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ 2) x)]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) (fun x : M ↦ TangentSpace (𝓡∂ 2) x)]
    [IsRiemannianManifold (𝓡∂ 2) M] (F : IsometricFilling M)
    (hbd : (𝓡∂ 2).boundary M = range F.ι) {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 100000)
    (h : ProfileClose F ε) :
    ENNReal.ofReal (4 / π * (2 * π - 11.2 * ε ^ (4 / 5 : ℝ) - 24 * ε ^ (9 / 10 : ℝ))) ≤
      μH[2] (univ : Set M) := by
  have hπ := pi_pos
  have h1 := area_ge_small h hε hε1 fun t₁ t₂ A hA =>
    volume_pair_image_le F.isometry_ι hbd (lipschitz_anc F t₁) (lipschitz_anc F t₂) hA
  rw [ENNReal.ofReal_mul (by positivity)]
  calc _ ≤ ENNReal.ofReal (4 / π) * (ENNReal.ofReal (π / 4) * μH[2] (univ : Set M)) := by gcongr
    _ = _ := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
          show 4 / π * (π / 4) = 1 by field_simp, ENNReal.ofReal_one, one_mul]

end Stability

end

end
