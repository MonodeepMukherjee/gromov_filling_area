/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.WindNumberHomotopy
public import GromovFillingArea.WindNumberCircle
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Dominated trigonometric curves wind at most once (M4, item 1)

Let `z(s) = a₀ e^{is} + R(s)` with `R(s) = ∑_{k ≥ 1} aₖ e^{i mₖ s}` and `gap > 0`, i.e.
`Q := ∑_{k≥1} mₖ ‖aₖ‖ < ‖a₀‖`. Then `|windNumber z z' y| ≤ 1` for every `y` off the curve.

Proof (no Jordan curve theorem):
* `R = P ∘ e^{i·}` for the polynomial `P(w) = ∑ aₖ w^{mₖ}`, which is `Q`-Lipschitz on the closed
  unit disk; `R̃ := P ∘ diskProj` (radial retraction, `1`-Lipschitz) is `Q`-Lipschitz on `ℂ`.
* `Φ_u(w) = a₀ w + u R̃(w)` is injective for `u ∈ [0, 1]`, and `Φ₁` is onto (Banach).
* With `x = Φ₁⁻¹(y)`, the curves `Z_u = Φ_u ∘ e^{i·}` avoid `c_u = Φ_u(x)`, so the winding
  number of `z = Z₁` about `y = c₁` equals that of the circle `a₀ e^{is}` about `a₀ x`,
  which is `0` or `1`.
-/

@[expose] public section

open MeasureTheory Set

noncomputable section

namespace FourierJordan

/-! ### The radial retraction onto the closed unit disk -/

/-- Radial retraction of `ℂ` onto the closed unit disk. -/
def diskProj (w : ℂ) : ℂ := if ‖w‖ ≤ 1 then w else (‖w‖ : ℂ)⁻¹ * w

theorem norm_diskProj_le (w : ℂ) : ‖diskProj w‖ ≤ 1 := by
  unfold diskProj
  split_ifs with h
  · exact h
  · push Not at h
    rw [norm_mul, norm_inv, Complex.norm_real, norm_norm, inv_mul_cancel₀ (by linarith)]

theorem diskProj_of_norm_le {w : ℂ} (h : ‖w‖ ≤ 1) : diskProj w = w := ite_eq_left h

theorem re_conj_mul_le (a b : ℂ) : (starRingEnd ℂ a * b).re ≤ ‖a‖ * ‖b‖ :=
  (Complex.re_le_norm _).trans (by rw [norm_mul, Complex.norm_conj])

theorem re_conj_mul_self (d : ℂ) : (starRingEnd ℂ d * d).re = ‖d‖ ^ 2 := by
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]

/-- The variational inequality of the projection onto the disk. -/
theorem diskProj_var (w v : ℂ) (hv : ‖v‖ ≤ 1) :
    (starRingEnd ℂ (w - diskProj w) * (v - diskProj w)).re ≤ 0 := by
  by_cases h : ‖w‖ ≤ 1
  · simp [diskProj_of_norm_le h]
  · push Not at h
    set r := ‖w‖ with hr
    set p := diskProj w with hp
    have hp' : p = (r : ℂ)⁻¹ * w := ite_eq_right (not_le.2 h)
    have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast (show r ≠ 0 by linarith)
    have hwp : w - p = ((r - 1 : ℝ) : ℂ) * p := by
      rw [hp']; push_cast; field_simp
    have hpn : ‖p‖ = 1 := by
      rw [hp', norm_mul, norm_inv, Complex.norm_real, norm_norm, ← hr,
        inv_mul_cancel₀ (by linarith)]
    rw [hwp, map_mul, Complex.conj_ofReal, mul_assoc, Complex.re_ofReal_mul, mul_sub,
      Complex.sub_re, re_conj_mul_self, hpn]
    have h1 := re_conj_mul_le p v
    rw [hpn] at h1
    have : (starRingEnd ℂ p * v).re ≤ 1 := by linarith
    exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)

/-- The radial retraction is `1`-Lipschitz. -/
theorem norm_diskProj_sub_le (w w' : ℂ) : ‖diskProj w - diskProj w'‖ ≤ ‖w - w'‖ := by
  set p := diskProj w
  set p' := diskProj w'
  have h1 := diskProj_var w p' (norm_diskProj_le _)
  have h2 := diskProj_var w' p (norm_diskProj_le _)
  have e : starRingEnd ℂ (w - w') * (p - p') = starRingEnd ℂ (p - p') * (p - p') -
      starRingEnd ℂ (w - p) * (p' - p) - starRingEnd ℂ (w' - p') * (p - p') := by
    simp only [map_sub]; ring
  have key : ‖p - p'‖ ^ 2 ≤ ‖w - w'‖ * ‖p - p'‖ := by
    have h3 := re_conj_mul_le (w - w') (p - p')
    rw [e, Complex.sub_re, Complex.sub_re, re_conj_mul_self] at h3
    linarith
  rcases (norm_nonneg (p - p')).eq_or_lt with h0 | h0
  · rw [← h0]; exact norm_nonneg _
  · nlinarith

/-! ### The polynomial extension -/

theorem norm_pow_sub_pow_le_of_le {w w' : ℂ} (hw : ‖w‖ ≤ 1) (hw' : ‖w'‖ ≤ 1) (n : ℕ) :
    ‖w ^ n - w' ^ n‖ ≤ n * ‖w - w'‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show w ^ (n + 1) - w' ^ (n + 1) = w * (w ^ n - w' ^ n) + w' ^ n * (w - w') by ring]
    calc _ ≤ ‖w‖ * ‖w ^ n - w' ^ n‖ + ‖w'‖ ^ n * ‖w - w'‖ :=
          (norm_add_le _ _).trans_eq (by rw [norm_mul, norm_mul, norm_pow])
      _ ≤ 1 * (n * ‖w - w'‖) + 1 * ‖w - w'‖ :=
          add_le_add (mul_le_mul hw ih (norm_nonneg _) zero_le_one)
            (mul_le_mul_of_nonneg_right (pow_le_one₀ (norm_nonneg _) hw') (norm_nonneg _))
      _ = ((n + 1 : ℕ) : ℝ) * ‖w - w'‖ := by push_cast; ring

/-- The polynomial `∑ₖ bₖ w^{mₖ}`. -/
def polyExt (b : ℕ → ℂ) (m : ℕ → ℕ) (N : ℕ) (w : ℂ) : ℂ :=
  ∑ k ∈ Finset.range N, b k * w ^ m k

/-- Its Lipschitz constant on the disk. -/
def lipConst (b : ℕ → ℂ) (m : ℕ → ℕ) (N : ℕ) : ℝ :=
  ∑ k ∈ Finset.range N, (m k : ℝ) * ‖b k‖

theorem lipConst_nonneg (b : ℕ → ℂ) (m : ℕ → ℕ) (N : ℕ) : 0 ≤ lipConst b m N :=
  Finset.sum_nonneg fun _ _ => by positivity

theorem polyExt_lip (b : ℕ → ℂ) (m : ℕ → ℕ) (N : ℕ) {w w' : ℂ} (hw : ‖w‖ ≤ 1)
    (hw' : ‖w'‖ ≤ 1) :
    ‖polyExt b m N w - polyExt b m N w'‖ ≤ lipConst b m N * ‖w - w'‖ := by
  unfold polyExt lipConst
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [← mul_sub, norm_mul]
  calc ‖b k‖ * ‖w ^ m k - w' ^ m k‖ ≤ ‖b k‖ * (m k * ‖w - w'‖) :=
        mul_le_mul_of_nonneg_left (norm_pow_sub_pow_le_of_le hw hw' _) (norm_nonneg _)
    _ = _ := by ring

/-- The global extension `R̃ = P ∘ diskProj`. -/
def fext (b : ℕ → ℂ) (m : ℕ → ℕ) (N : ℕ) (w : ℂ) : ℂ := polyExt b m N (diskProj w)

theorem fext_lip (b : ℕ → ℂ) (m : ℕ → ℕ) (N : ℕ) (w w' : ℂ) :
    ‖fext b m N w - fext b m N w'‖ ≤ lipConst b m N * ‖w - w'‖ :=
  (polyExt_lip b m N (norm_diskProj_le w) (norm_diskProj_le w')).trans
    (mul_le_mul_of_nonneg_left (norm_diskProj_sub_le w w') (lipConst_nonneg b m N))

theorem fext_ex (b : ℕ → ℂ) (m : ℕ → ℕ) (N : ℕ) (s : ℝ) :
    fext b m N (ex 1 s) = curve b m N s := by
  unfold fext
  rw [diskProj_of_norm_le (norm_ex 1 s).le]
  unfold polyExt curve
  exact Finset.sum_congr rfl fun k _ => by rw [← ex_eq_pow]

/-! ### Splitting off the leading term -/

theorem sum_update_split (a : ℕ → ℂ) {N : ℕ} (hN : 1 ≤ N) (F : ℕ → ℂ) :
    ∑ k ∈ Finset.range N, a k * F k =
      a 0 * F 0 + ∑ k ∈ Finset.range N, Function.update a 0 0 k * F k := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  rw [Finset.sum_range_succ', Finset.sum_range_succ']
  have : ∀ i : ℕ, Function.update a 0 0 (i + 1) = a (i + 1) := fun i =>
    Function.update_of_ne (Nat.succ_ne_zero i) _ _
  simp only [this, Function.update_self, zero_mul, add_zero]
  ring

theorem curve_eq_lead_add {a : ℕ → ℂ} {m : ℕ → ℕ} {N : ℕ} (hN : 1 ≤ N) (hm0 : m 0 = 1)
    (s : ℝ) : curve a m N s = a 0 * ex 1 s + curve (Function.update a 0 0) m N s := by
  unfold curve
  have := sum_update_split a hN (fun k => ex (m k) s)
  rw [this, hm0]

theorem dcurve_eq_lead_add {a : ℕ → ℂ} {m : ℕ → ℕ} {N : ℕ} (hN : 1 ≤ N) (hm0 : m 0 = 1)
    (s : ℝ) :
    dcurve a m N s = a 0 * (Complex.I * ex 1 s) + dcurve (Function.update a 0 0) m N s := by
  unfold dcurve
  simp only [mul_assoc]
  have := sum_update_split a hN (fun k => (m k : ℂ) * (Complex.I * ex (m k) s))
  rw [this, hm0]
  simp

theorem lipConst_update {a : ℕ → ℂ} {m : ℕ → ℕ} {N : ℕ} (hN : 1 ≤ N) :
    lipConst (Function.update a 0 0) m N = ‖a 0‖ - gap a m N := by
  have hc : ∑ k ∈ Finset.Ico 1 N, (m k : ℝ) * ‖Function.update a 0 0 k‖ =
      ∑ k ∈ Finset.Ico 1 N, (m k : ℝ) * ‖a k‖ :=
    Finset.sum_congr rfl fun k hk => by
      rw [Function.update_of_ne (by have := (Finset.mem_Ico.1 hk).1; omega)]
  unfold lipConst gap
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega)]
  simp only [zero_add, Function.update_self, norm_zero, mul_zero]
  rw [hc]
  ring

/-! ### The main bound -/

/-- **A dominated trigonometric curve winds at most once around every point off it.** -/
theorem abs_windNumber_curve_le {a : ℕ → ℂ} {m : ℕ → ℕ} {N : ℕ} (hN : 1 ≤ N)
    (hm0 : m 0 = 1) (hgap : 0 < gap a m N) {y : ℂ} (hy : ∀ s, curve a m N s ≠ y) :
    |windNumber (curve a m N) (dcurve a m N) y| ≤ 1 := by
  set b := Function.update a 0 0 with hb
  set Q := lipConst b m N with hQdef
  have hQ : Q = ‖a 0‖ - gap a m N := lipConst_update hN
  have hQ0 : 0 ≤ Q := lipConst_nonneg b m N
  have hQlt : Q < ‖a 0‖ := by linarith
  have hpos : 0 < ‖a 0‖ := by linarith
  have ha : a 0 ≠ 0 := norm_pos_iff.1 hpos
  -- the fixed point `x = Φ₁⁻¹ y`
  set T : ℂ → ℂ := fun w => (y - fext b m N w) / a 0 with hT
  set K : NNReal := ⟨Q / ‖a 0‖, div_nonneg hQ0 hpos.le⟩ with hK
  have hTc : ContractingWith K T := by
    refine ⟨?_, LipschitzWith.of_dist_le_mul fun w w' => ?_⟩
    · rw [← NNReal.coe_lt_coe, NNReal.coe_one]
      exact (div_lt_one hpos).2 hQlt
    · have e : T w - T w' = (fext b m N w' - fext b m N w) / a 0 := by
        simp only [hT]; field_simp; ring
      rw [dist_eq_norm, dist_eq_norm, e, norm_div, show ((K : ℝ)) = Q / ‖a 0‖ from rfl,
        div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (by simpa [norm_sub_rev] using fext_lip b m N w' w)
        hpos.le
  set x := ContractingWith.fixedPoint T hTc
  have hx : a 0 * x + fext b m N x = y := by
    have h := ContractingWith.fixedPoint_isFixedPt (f := T) hTc
    change (y - fext b m N x) / a 0 = x at h
    field_simp at h
    linear_combination -h
  -- `x` is off the unit circle
  have hx1 : ‖x‖ ≠ 1 := by
    intro h1
    have hex : ex 1 (Complex.arg x) = x := by
      have := Complex.norm_mul_exp_arg_mul_I x
      rw [h1, Complex.ofReal_one, one_mul] at this
      unfold ex; simpa using this
    apply hy (Complex.arg x)
    rw [curve_eq_lead_add hN hm0, ← fext_ex, hex, hx]
  -- the homotopy
  have hcb : Continuous (curve b m N) :=
    continuous_iff_continuousAt.2 fun s => (hasDerivAt_curve b m N s).continuousAt
  have hw := windNumber_homotopy
    (Z := fun (u : ℝ) s => a 0 * ex 1 s + (u : ℂ) * curve b m N s)
    (Z' := fun (u : ℝ) s => a 0 * (Complex.I * ex 1 s) + (u : ℂ) * dcurve b m N s)
    (c := fun u => a 0 * x + (u : ℂ) * fext b m N x)
    (fun u s => (hasDerivAt_circle (a 0) s).add ((hasDerivAt_curve b m N s).const_mul _))
    ((continuous_const.mul ((continuous_ex 1).comp continuous_snd)).add
      ((Complex.continuous_ofReal.comp continuous_fst).mul (hcb.comp continuous_snd)))
    ((continuous_const.mul (continuous_const.mul ((continuous_ex 1).comp continuous_snd))).add
      ((Complex.continuous_ofReal.comp continuous_fst).mul
        ((continuous_dcurve b m N).comp continuous_snd)))
    (fun u => by simp only [ex_two_pi, curve_two_pi])
    (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
    (by
      intro u hu s heq
      rw [← fext_ex] at heq
      have e1 : a 0 * (ex 1 s - x) = (u : ℂ) * (fext b m N x - fext b m N (ex 1 s)) := by
        linear_combination heq
      have hle : ‖a 0‖ * ‖ex 1 s - x‖ ≤ Q * ‖ex 1 s - x‖ := by
        have h := congrArg norm e1
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hu.1] at h
        rw [h]
        calc u * ‖fext b m N x - fext b m N (ex 1 s)‖ ≤ 1 * (Q * ‖x - ex 1 s‖) :=
              mul_le_mul hu.2 (fext_lip b m N _ _) (norm_nonneg _) zero_le_one
          _ = Q * ‖ex 1 s - x‖ := by rw [one_mul, norm_sub_rev]
      have h0 : ‖ex 1 s - x‖ = 0 := by
        by_contra hne
        have hp : 0 < ‖ex 1 s - x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
        nlinarith
      have hex : ex 1 s = x := sub_eq_zero.1 (norm_eq_zero.1 h0)
      apply hy s
      rw [curve_eq_lead_add hN hm0, ← fext_ex, hex, hx])
  simp only [Complex.ofReal_zero, zero_mul, add_zero, Complex.ofReal_one, one_mul] at hw
  have hz : (fun s => a 0 * ex 1 s + curve b m N s) = curve a m N :=
    funext fun s => (curve_eq_lead_add hN hm0 s).symm
  have hz' : (fun s => a 0 * (Complex.I * ex 1 s) + dcurve b m N s) = dcurve a m N :=
    funext fun s => (dcurve_eq_lead_add hN hm0 s).symm
  rw [hz, hz', hx] at hw
  rw [← hw]
  exact abs_windNumber_circle_le ha hx1

end FourierJordan
