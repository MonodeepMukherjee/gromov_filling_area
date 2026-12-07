/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.CubeSectionProjection

/-!
# Kernel branch and bound for comass bounds of constant 2-forms on `L^∞_3`

For a constant field `F` (the 2-form `⋆F`) and a plane section of the unit cube that is a graph
`x_k = a x_i + b x_j + c` with `|a|, |b| ≤ 1`, the flux of `F` through the section is
`(F_k - a F_i - b F_j) · λ(cubeStrip a b c)`. This module gives a kernel-checkable certificate
that it is at most `K`:

* `strip_le_mono`: for `a + b > 1` the strip area is at most `1 - (a₀+b₀-1)²/(4a₀b₀)` for any
  `a₀ ≤ a`, `b₀ ≤ b` with `a₀ + b₀ > 1` (corner triangles, as in `CubeSectionProjection`, plus
  monotonicity of `(a+b-1)²/(ab)`);
* `boxOK` / `boxOK_sound`: one natural-number inequality bounds `(R + P a + Q b) · area` on a
  dyadic box `[i₀, i₁] × [j₀, j₁] / G`, `G = 2¹⁶`;
* `bb` / `bb_sound`: quadtree branch and bound (fuel = depth), sound by induction;
* `flux_le`: from `bb K P Q R 16 0 G 0 G = true`, for all signed `F` with `|F| = (R, P, Q)`,
  all `|a|, |b| ≤ 1` and all `c`: `|F_k - a F_i - b F_j| · λ(cubeStrip a b c) ≤ K`.

All checks use raw `Nat` operations so that `decide +kernel` is fast.
-/

open MeasureTheory Set CubeSection

@[expose] public section

namespace Linf3BB

/-- The grid denominator `2¹⁶` of the box coordinates. -/
def gridG : Nat := 65536

/-- `R G + P i₁ + Q j₁`: `G` times the largest value of `R + P a + Q b` on the box. -/
def boxL (P Q R i1 j1 : Nat) : Nat :=
  Nat.add (Nat.mul R gridG) (Nat.add (Nat.mul P i1) (Nat.mul Q j1))

/-- One box test. If `i₀ + j₀ ≤ G` use `area ≤ 1`; otherwise the area is at most
`(4 i₀ j₀ - s²) / (4 i₀ j₀)` with `s = i₀ + j₀ - G`. -/
def boxOK (K P Q R i0 i1 j0 j1 : Nat) : Bool :=
  cond (Nat.ble (Nat.add i0 j0) gridG)
    (Nat.ble (boxL P Q R i1 j1) (Nat.mul K gridG))
    (Nat.ble (Nat.mul (boxL P Q R i1 j1)
        (Nat.sub (Nat.mul 4 (Nat.mul i0 j0))
          (Nat.mul (Nat.sub (Nat.add i0 j0) gridG) (Nat.sub (Nat.add i0 j0) gridG))))
      (Nat.mul (Nat.mul 4 (Nat.mul K gridG)) (Nat.mul i0 j0)))

/-- Quadtree branch and bound with `fuel` levels of subdivision. -/
def bb (K P Q R : Nat) : Nat → Nat → Nat → Nat → Nat → Bool
  | 0, i0, i1, j0, j1 => boxOK K P Q R i0 i1 j0 j1
  | fuel + 1, i0, i1, j0, j1 =>
    boxOK K P Q R i0 i1 j0 j1 ||
      (bb K P Q R fuel i0 (Nat.div (Nat.add i0 i1) 2) j0 (Nat.div (Nat.add j0 j1) 2) &&
      (bb K P Q R fuel (Nat.div (Nat.add i0 i1) 2) i1 j0 (Nat.div (Nat.add j0 j1) 2) &&
      (bb K P Q R fuel i0 (Nat.div (Nat.add i0 i1) 2) (Nat.div (Nat.add j0 j1) 2) j1 &&
        bb K P Q R fuel (Nat.div (Nat.add i0 i1) 2) i1 (Nat.div (Nat.add j0 j1) 2) j1)))

/-- The full check for one role `(R, P, Q)`: depth 16 on `[0, G]²`. -/
def roleOK (K P Q R : Nat) : Bool := bb K P Q R 16 0 gridG 0 gridG

/-! ### Area bounds -/

/-- Corner-triangle bound on the strip area (the inner step of `cubeStrip_bound_pos`). -/
theorem strip_le_pos {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (ha1 : a ≤ 1) (hb1 : b ≤ 1)
    (h1 : 1 < a + b) :
    (volume (cubeStrip a b c)).toReal ≤ 1 - (a + b - 1) ^ 2 / (4 * (a * b)) := by
  set m := min a b
  set τ₁ := min (max (-c) 0) m
  set τ₂ := min (max (c + a + b - 1) 0) m
  have hτ₁ : 0 ≤ τ₁ := le_min (le_max_right _ _) (le_min ha.le hb.le)
  have hτ₂ : 0 ≤ τ₂ := le_min (le_max_right _ _) (le_min ha.le hb.le)
  have key := volume_cubeStrip_add_tri_le (c := c) (τ₁ := τ₁) (τ₂ := τ₂) ha hb
    ((min_le_right _ _).trans (min_le_left _ _))
    ((min_le_right _ _).trans (min_le_right _ _)) (min_le_left _ _)
    ((min_le_right _ _).trans (min_le_left _ _))
    ((min_le_right _ _).trans (min_le_right _ _)) (min_le_left _ _)
  rw [volume_highTri, volume_lowTri a b τ₁ ha hb hτ₁, volume_lowTri a b τ₂ ha hb hτ₂]
    at key
  have hS := volume_cubeStrip_ne_top a b c
  have hreal : (volume (cubeStrip a b c)).toReal + τ₁ ^ 2 / (2 * a * b) +
      τ₂ ^ 2 / (2 * a * b) ≤ 1 := by
    have h := (ENNReal.toReal_le_toReal (by
      exact ne_top_of_le_ne_top ENNReal.one_ne_top key) ENNReal.one_ne_top).2 key
    rwa [ENNReal.toReal_add (by simp [hS]) ENNReal.ofReal_ne_top,
      ENNReal.toReal_add hS ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_one] at h
  have hsum := tri_sizes_sum_ge (c := c) ha1 hb1 h1
  have hsq : (a + b - 1) ^ 2 ≤ 2 * (τ₁ ^ 2 + τ₂ ^ 2) := by
    nlinarith [sq_nonneg (τ₁ - τ₂)]
  have hab : 0 < a * b := mul_pos ha hb
  have e : τ₁ ^ 2 / (2 * a * b) + τ₂ ^ 2 / (2 * a * b) =
      (τ₁ ^ 2 + τ₂ ^ 2) / (2 * (a * b)) := by
    field_simp
  have h4 : (a + b - 1) ^ 2 / (4 * (a * b)) ≤ (τ₁ ^ 2 + τ₂ ^ 2) / (2 * (a * b)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  linarith

/-- `(a+b-1)²/(ab)` is monotone: `(a₀+b₀-1)² · a b ≤ (a+b-1)² · a₀ b₀`. -/
theorem sq_mono {a b a0 b0 : ℝ} (ha0 : 0 ≤ a0) (hb0 : 0 ≤ b0) (haa : a0 ≤ a) (hbb : b0 ≤ b)
    (ha1 : a ≤ 1) (hb1 : b ≤ 1) (h1 : 1 ≤ a0 + b0) :
    (a0 + b0 - 1) ^ 2 * (a * b) ≤ (a + b - 1) ^ 2 * (a0 * b0) := by
  -- step in `b` (with `a₀` fixed), then in `a`
  have s2 : (a0 + b0 - 1) ^ 2 * b ≤ (a0 + b - 1) ^ 2 * b0 := by
    have e : (a0 + b - 1) ^ 2 * b0 - (a0 + b0 - 1) ^ 2 * b =
        (b - b0) * (b * b0 - (1 - a0) ^ 2) := by ring
    have h : (1 - a0) ^ 2 ≤ b * b0 := by nlinarith
    nlinarith [mul_nonneg (sub_nonneg.2 hbb) (sub_nonneg.2 h)]
  have s1 : (a0 + b - 1) ^ 2 * a ≤ (a + b - 1) ^ 2 * a0 := by
    have e : (a + b - 1) ^ 2 * a0 - (a0 + b - 1) ^ 2 * a =
        (a - a0) * (a * a0 - (1 - b) ^ 2) := by ring
    have h : (1 - b) ^ 2 ≤ a * a0 := by nlinarith
    nlinarith [mul_nonneg (sub_nonneg.2 haa) (sub_nonneg.2 h)]
  have ha : 0 ≤ a := ha0.trans haa
  calc (a0 + b0 - 1) ^ 2 * (a * b) = a * ((a0 + b0 - 1) ^ 2 * b) := by ring
    _ ≤ a * ((a0 + b - 1) ^ 2 * b0) := mul_le_mul_of_nonneg_left s2 ha
    _ = b0 * ((a0 + b - 1) ^ 2 * a) := by ring
    _ ≤ b0 * ((a + b - 1) ^ 2 * a0) := mul_le_mul_of_nonneg_left s1 hb0
    _ = (a + b - 1) ^ 2 * (a0 * b0) := by ring

/-- Area bound at the lower-left box corner: `area · 4a₀b₀ ≤ 4a₀b₀ - (a₀+b₀-1)²`. -/
theorem strip_le_mono {a b c a0 b0 : ℝ} (ha0 : 0 < a0) (hb0 : 0 < b0) (haa : a0 ≤ a)
    (hbb : b0 ≤ b) (ha1 : a ≤ 1) (hb1 : b ≤ 1) (h1 : 1 < a0 + b0) :
    (volume (cubeStrip a b c)).toReal * (4 * (a0 * b0)) ≤
      4 * (a0 * b0) - (a0 + b0 - 1) ^ 2 := by
  have ha : 0 < a := ha0.trans_le haa
  have hb : 0 < b := hb0.trans_le hbb
  have hV := strip_le_pos (c := c) ha hb ha1 hb1 (by linarith)
  have hab : 0 < a * b := mul_pos ha hb
  have hm := sq_mono ha0.le hb0.le haa hbb ha1 hb1 h1.le
  set V := (volume (cubeStrip a b c)).toReal
  have hV' : V * (4 * (a * b)) ≤ 4 * (a * b) - (a + b - 1) ^ 2 := by
    have e : (1 - (a + b - 1) ^ 2 / (4 * (a * b))) * (4 * (a * b)) =
        4 * (a * b) - (a + b - 1) ^ 2 := by field_simp
    rw [← e]
    exact mul_le_mul_of_nonneg_right hV (by positivity)
  have ha0b0 : 0 < a0 * b0 := mul_pos ha0 hb0
  -- multiply `hV'` by `a₀ b₀` and use `hm`, then cancel `a b`
  have h2 : (V * (4 * (a0 * b0))) * (a * b) ≤ (4 * (a0 * b0) - (a0 + b0 - 1) ^ 2) * (a * b) := by
    have := mul_le_mul_of_nonneg_right hV' ha0b0.le
    nlinarith
  exact le_of_mul_le_mul_right h2 hab

/-! ### Soundness of the box test and of the branch and bound -/

theorem gridG_pos : (0 : ℝ) < gridG := by norm_num [gridG]

/-- Real form of the box test, case `I₀ + J₀ ≤ g` (area `≤ 1`). -/
theorem box_real_le {g K P Q R I1 J1 a b c : ℝ} (hg : 0 < g) (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hR : 0 ≤ R) (ha : 0 ≤ a) (hb : 0 ≤ b) (ha1 : a ≤ I1 / g) (hb1 : b ≤ J1 / g)
    (hN : R * g + P * I1 + Q * J1 ≤ K * g) :
    (R + P * a + Q * b) * (volume (cubeStrip a b c)).toReal ≤ K := by
  have e1 : g * a ≤ I1 := by rwa [le_div_iff₀ hg, mul_comm] at ha1
  have e2 : g * b ≤ J1 := by rwa [le_div_iff₀ hg, mul_comm] at hb1
  have hL : g * (R + P * a + Q * b) ≤ R * g + P * I1 + Q * J1 := by
    nlinarith [mul_le_mul_of_nonneg_left e1 hP, mul_le_mul_of_nonneg_left e2 hQ]
  have hV : (volume (cubeStrip a b c)).toReal ≤ 1 := by
    have := (ENNReal.toReal_le_toReal (volume_cubeStrip_ne_top a b c)
      ENNReal.one_ne_top).2 (volume_cubeStrip_le_one a b c)
    simpa using this
  have hL0 : 0 ≤ R + P * a + Q * b := by positivity
  have k1 : g * (R + P * a + Q * b) ≤ g * K := by linarith
  have k2 := le_of_mul_le_mul_left k1 hg
  calc (R + P * a + Q * b) * (volume (cubeStrip a b c)).toReal
      ≤ (R + P * a + Q * b) * 1 := mul_le_mul_of_nonneg_left hV hL0
    _ ≤ K := by linarith

/-- Real form of the box test, case `I₀ + J₀ > g`. -/
theorem box_real_gt {g K P Q R I0 I1 J0 J1 a b c : ℝ} (hg : 0 < g) (hP : 0 ≤ P)
    (hQ : 0 ≤ Q) (hR : 0 ≤ R) (hI1 : I1 ≤ g) (hJ1 : J1 ≤ g)
    (ha0 : I0 / g ≤ a) (ha1 : a ≤ I1 / g) (hb0 : J0 / g ≤ b) (hb1 : b ≤ J1 / g)
    (hlt : g < I0 + J0)
    (hN : (R * g + P * I1 + Q * J1) * (4 * (I0 * J0) - (I0 + J0 - g) ^ 2) ≤
      4 * (K * g) * (I0 * J0)) :
    (R + P * a + Q * b) * (volume (cubeStrip a b c)).toReal ≤ K := by
  have hI01 : I0 ≤ I1 := by
    have := le_trans ha0 ha1
    rwa [div_le_div_iff_of_pos_right hg] at this
  have hJ01 : J0 ≤ J1 := by
    have := le_trans hb0 hb1
    rwa [div_le_div_iff_of_pos_right hg] at this
  have hI0p : 0 < I0 := by linarith
  have hJ0p : 0 < J0 := by linarith
  have ha : 0 ≤ a := le_trans (by positivity) ha0
  have hb : 0 ≤ b := le_trans (by positivity) hb0
  have ha1' : a ≤ 1 := ha1.trans ((div_le_one hg).2 hI1)
  have hb1' : b ≤ 1 := hb1.trans ((div_le_one hg).2 hJ1)
  have e1 : g * a ≤ I1 := by rwa [le_div_iff₀ hg, mul_comm] at ha1
  have e2 : g * b ≤ J1 := by rwa [le_div_iff₀ hg, mul_comm] at hb1
  have hL : g * (R + P * a + Q * b) ≤ R * g + P * I1 + Q * J1 := by
    nlinarith [mul_le_mul_of_nonneg_left e1 hP, mul_le_mul_of_nonneg_left e2 hQ]
  have hm := strip_le_mono (c := c) (div_pos hI0p hg) (div_pos hJ0p hg) ha0 hb0 ha1' hb1'
    (by rw [← add_div, lt_div_iff₀ hg]; linarith)
  set V := (volume (cubeStrip a b c)).toReal
  have hV0 : 0 ≤ V := ENNReal.toReal_nonneg
  have hm' : V * (4 * (I0 * J0)) ≤ 4 * (I0 * J0) - (I0 + J0 - g) ^ 2 := by
    have e3 : 4 * (I0 / g * (J0 / g)) - (I0 / g + J0 / g - 1) ^ 2 =
        (4 * (I0 * J0) - (I0 + J0 - g) ^ 2) / g ^ 2 := by
      field_simp
    have e4 : 4 * (I0 / g * (J0 / g)) = 4 * (I0 * J0) / g ^ 2 := by
      field_simp
    rw [e3, e4, mul_div_assoc', div_le_div_iff_of_pos_right (by positivity)] at hm
    exact hm
  have hpos : 0 < 4 * (I0 * J0) := by positivity
  have hL0 : 0 ≤ R + P * a + Q * b := by positivity
  have key : (g * (R + P * a + Q * b) * V) * (4 * (I0 * J0)) ≤
      (K * g) * (4 * (I0 * J0)) := by
    calc (g * (R + P * a + Q * b) * V) * (4 * (I0 * J0))
        = g * (R + P * a + Q * b) * (V * (4 * (I0 * J0))) := by ring
      _ ≤ g * (R + P * a + Q * b) * (4 * (I0 * J0) - (I0 + J0 - g) ^ 2) :=
        mul_le_mul_of_nonneg_left hm' (by positivity)
      _ ≤ (R * g + P * I1 + Q * J1) * (4 * (I0 * J0) - (I0 + J0 - g) ^ 2) :=
        mul_le_mul_of_nonneg_right hL (le_trans (mul_nonneg hV0 hpos.le) hm')
      _ ≤ (K * g) * (4 * (I0 * J0)) := by linarith
  have k2 := le_of_mul_le_mul_right key hpos
  have k3 : g * ((R + P * a + Q * b) * V) ≤ g * K := by linarith
  exact le_of_mul_le_mul_left k3 hg

/-- Soundness of one box test. -/
theorem boxOK_sound {K P Q R i0 i1 j0 j1 : Nat} (h : boxOK K P Q R i0 i1 j0 j1 = true)
    (hi : i1 ≤ gridG) (hj : j1 ≤ gridG) {a b c : ℝ} (ha0 : (i0 : ℝ) / gridG ≤ a)
    (ha1 : a ≤ (i1 : ℝ) / gridG) (hb0 : (j0 : ℝ) / gridG ≤ b) (hb1 : b ≤ (j1 : ℝ) / gridG) :
    ((R : ℝ) + P * a + Q * b) * (volume (cubeStrip a b c)).toReal ≤ K := by
  have hg := gridG_pos
  have hP : (0 : ℝ) ≤ P := Nat.cast_nonneg _
  have hQ : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
  have hR : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  have ha : 0 ≤ a := le_trans (by positivity) ha0
  have hb : 0 ≤ b := le_trans (by positivity) hb0
  have hL : ((boxL P Q R i1 j1 : Nat) : ℝ) = (R : ℝ) * gridG + P * i1 + Q * j1 := by
    simp only [boxL, Nat.add_eq, Nat.mul_eq]
    push_cast
    ring
  rw [boxOK] at h
  cases hc : Nat.ble (Nat.add i0 j0) gridG
  · rw [hc, Bool.cond_false] at h
    have h2 : boxL P Q R i1 j1 * (4 * (i0 * j0) - (i0 + j0 - gridG) * (i0 + j0 - gridG)) ≤
        4 * (K * gridG) * (i0 * j0) := Nat.le_of_ble_eq_true h
    have hlt : gridG < i0 + j0 := by
      rcases Nat.lt_or_ge gridG (i0 + j0) with h' | h'
      · exact h'
      · have h'' : Nat.ble (Nat.add i0 j0) gridG = true := Nat.ble_eq_true_of_le h'
        rw [h''] at hc
        exact absurd hc (by decide)
    have hi01 : i0 ≤ i1 := by
      have := le_trans ha0 ha1
      rw [div_le_div_iff_of_pos_right hg] at this
      exact_mod_cast this
    have hj01 : j0 ≤ j1 := by
      have := le_trans hb0 hb1
      rw [div_le_div_iff_of_pos_right hg] at this
      exact_mod_cast this
    have hsq : (i0 + j0 - gridG) * (i0 + j0 - gridG) ≤ 4 * (i0 * j0) := by
      have := Nat.mul_le_mul (show i0 + j0 - gridG ≤ i0 by omega)
        (show i0 + j0 - gridG ≤ j0 by omega)
      omega
    have h3 : ((boxL P Q R i1 j1 : Nat) : ℝ) *
        (4 * ((i0 : ℝ) * j0) - ((i0 : ℝ) + j0 - gridG) ^ 2) ≤
        4 * ((K : ℝ) * gridG) * ((i0 : ℝ) * j0) := by
      have h4 := (Nat.cast_le (α := ℝ)).2 h2
      push_cast [Nat.cast_sub hsq, Nat.cast_sub hlt.le] at h4
      linarith
    rw [hL] at h3
    exact box_real_gt hg hP hQ hR (by exact_mod_cast hi) (by exact_mod_cast hj)
      ha0 ha1 hb0 hb1 (by exact_mod_cast hlt) h3
  · rw [hc, Bool.cond_true] at h
    have h2 : boxL P Q R i1 j1 ≤ K * gridG := Nat.le_of_ble_eq_true h
    have h3 := (Nat.cast_le (α := ℝ)).2 h2
    rw [hL, Nat.cast_mul] at h3
    exact box_real_le hg hP hQ hR ha hb ha1 hb1 h3

/-- Soundness of the branch and bound. -/
theorem bb_sound {K P Q R : Nat} : ∀ (fuel i0 i1 j0 j1 : Nat),
    bb K P Q R fuel i0 i1 j0 j1 = true → i1 ≤ gridG → j1 ≤ gridG →
    ∀ {a b : ℝ} (c : ℝ), (i0 : ℝ) / gridG ≤ a → a ≤ (i1 : ℝ) / gridG →
      (j0 : ℝ) / gridG ≤ b → b ≤ (j1 : ℝ) / gridG →
      ((R : ℝ) + P * a + Q * b) * (volume (cubeStrip a b c)).toReal ≤ K := by
  intro fuel
  induction fuel with
  | zero =>
    intro i0 i1 j0 j1 h hi hj a b c ha0 ha1 hb0 hb1
    exact boxOK_sound h hi hj ha0 ha1 hb0 hb1
  | succ n ih =>
    intro i0 i1 j0 j1 h hi hj a b c ha0 ha1 hb0 hb1
    simp only [bb, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨h1, h2, h3, h4⟩
    · exact boxOK_sound h hi hj ha0 ha1 hb0 hb1
    · simp only [Nat.add_eq] at h1 h2 h3 h4
      set im := (i0 + i1) / 2
      set jm := (j0 + j1) / 2
      have hg := gridG_pos
      have hi0 : i0 ≤ i1 := by
        have := le_trans ha0 ha1
        rw [div_le_div_iff_of_pos_right hg] at this
        exact_mod_cast this
      have hj0 : j0 ≤ j1 := by
        have := le_trans hb0 hb1
        rw [div_le_div_iff_of_pos_right hg] at this
        exact_mod_cast this
      have him : im ≤ gridG := by omega
      have hjm : jm ≤ gridG := by omega
      rcases le_total a ((im : ℝ) / gridG) with ha | ha <;>
      rcases le_total b ((jm : ℝ) / gridG) with hb | hb
      · exact ih _ _ _ _ h1 him hjm c ha0 ha hb0 hb
      · exact ih _ _ _ _ h3 him hj c ha0 ha hb hb1
      · exact ih _ _ _ _ h2 hi hjm c ha ha1 hb0 hb
      · exact ih _ _ _ _ h4 hi hj c ha ha1 hb hb1

/-- The comass bound for nonnegative slopes from `roleOK`. -/
theorem flux_le_nonneg {K P Q R : Nat} (h : roleOK K P Q R = true) {a b c : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (ha1 : a ≤ 1) (hb1 : b ≤ 1) :
    ((R : ℝ) + P * a + Q * b) * (volume (cubeStrip a b c)).toReal ≤ K := by
  have hg := gridG_pos
  refine bb_sound 16 0 gridG 0 gridG h le_rfl le_rfl c ?_ ?_ ?_ ?_
  · simpa using ha
  · rwa [div_self hg.ne']
  · simpa using hb
  · rwa [div_self hg.ne']

/-- **Flux bound for one axis role.** Signed slopes, signed field components, any offset. -/
theorem flux_le {K P Q R : Nat} (h : roleOK K P Q R = true) {Fk Fi Fj a b : ℝ}
    (c : ℝ) (hR : |Fk| = R) (hP : |Fi| = P) (hQ : |Fj| = Q) (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
    |Fk - a * Fi - b * Fj| * (volume (cubeStrip a b c)).toReal ≤ K := by
  obtain ⟨c', hc'⟩ := exists_volume_cubeStrip_abs a b c
  rw [hc']
  have hmain := flux_le_nonneg (c := c') h (abs_nonneg a) (abs_nonneg b) ha hb
  have hle : |Fk - a * Fi - b * Fj| ≤ (R : ℝ) + P * |a| + Q * |b| := by
    rw [← hR, ← hP, ← hQ]
    calc |Fk - a * Fi - b * Fj| ≤ |Fk| + |a * Fi| + |b * Fj| := by
          have h1 := abs_sub (Fk - a * Fi) (b * Fj)
          have h2 := abs_sub Fk (a * Fi)
          linarith
      _ = |Fk| + |Fi| * |a| + |Fj| * |b| := by rw [abs_mul, abs_mul]; ring
  have hV0 : 0 ≤ (volume (cubeStrip |a| |b| c')).toReal := ENNReal.toReal_nonneg
  exact (mul_le_mul_of_nonneg_right hle hV0).trans hmain

end Linf3BB
