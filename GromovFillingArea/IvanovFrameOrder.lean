/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.PlanarMobius

/-!
# A positive frame keeps the cyclic order of directions

The metric `g_z(u, u) = ‖A u‖²` at a point may be written with a *positive* frame `A`
(`⟪A u, u⟫ > 0` for `u ≠ 0`, e.g. the symmetric square root of the Gram matrix). For such
`A : ℂ →L[ℝ] ℂ`:

* `frame_exp`: `A e^{iψ} = ‖A e^{iψ}‖ e^{iΦ(ψ)}` with `Φ ψ = ψ + arg (A e^{iψ} · e^{-iψ})`;
  the argument is taken in the right half-plane, by positivity.
* `frameAngle_strictMono`, `frameAngle_add_int`: `Φ` is continuous, strictly increasing, and
  `Φ (ψ + 2πk) = Φ ψ + 2πk`.
* `frame_order`: directions `ψ₀ ≤ ⋯ ≤ ψₙ₋₁ ≤ ψ₀ + 2π` go to `Φ ψ₀ ≤ ⋯ ≤ Φ ψₙ₋₁ ≤ Φ ψ₀ + 2π`.

Combined with `PlanarMobius.dir_order_at` (order of the arcs' directions) and
`IvanovFrameGradient.fderiv_eq_frame` (`d fᵢ = ⟪-A vᵢ, A ·⟫`), this orders the covector
directions `wᵢ = -A vᵢ = e^{i(Φ ψᵢ + π)}` as `CyclicFamily.cyclic` requires.
-/

open Set Filter Topology Complex Real

@[expose] public section

noncomputable section

namespace IvanovFrameOrder

variable (A : ℂ →L[ℝ] ℂ)

/-- Positivity of a frame. -/
def IsPositive : Prop := ∀ u : ℂ, u ≠ 0 → 0 < (A u * (starRingEnd ℂ) u).re

/-- The factor `A e^{iψ} · e^{-iψ}`. -/
def frameFac (ψ : ℝ) : ℂ := A (exp (ψ * I)) * exp (-(ψ * I))

/-- The angle map of the frame. -/
def frameAngle (ψ : ℝ) : ℝ := ψ + arg (frameFac A ψ)

variable {A}

theorem conj_exp (ψ : ℝ) : (starRingEnd ℂ) (exp (ψ * I)) = exp (-(ψ * I)) := by
  rw [← Complex.exp_conj]; simp

theorem exp_ne (ψ : ℝ) : exp (ψ * I) ≠ 0 := Complex.exp_ne_zero _

theorem frameFac_re_pos (hA : IsPositive A) (ψ : ℝ) : 0 < (frameFac A ψ).re := by
  have := hA _ (exp_ne ψ)
  rwa [conj_exp] at this

theorem frameFac_mem (hA : IsPositive A) (ψ : ℝ) : frameFac A ψ ∈ slitPlane :=
  mem_slitPlane_iff.2 (Or.inl (frameFac_re_pos hA ψ))

theorem continuous_frameAngle (hA : IsPositive A) : Continuous (frameAngle A) := by
  have hw : Continuous (frameFac A) := by
    unfold frameFac
    exact (A.continuous.comp (by fun_prop)).mul (by fun_prop)
  refine continuous_id.add ?_
  exact continuous_iff_continuousAt.2 fun ψ =>
    (continuousAt_arg (frameFac_mem hA ψ)).comp hw.continuousAt

theorem exp_int_shift (ψ : ℝ) (k : ℤ) : exp (((ψ + 2 * π * k : ℝ) : ℂ) * I) = exp (ψ * I) := by
  push_cast
  rw [show ((ψ : ℂ) + 2 * π * k) * I = ψ * I + k * (2 * π * I) by ring, Complex.exp_add,
    exp_int_mul_two_pi_mul_I, mul_one]

theorem frameFac_add_int (ψ : ℝ) (k : ℤ) : frameFac A (ψ + 2 * π * k) = frameFac A ψ := by
  unfold frameFac
  rw [exp_int_shift]
  congr 1
  rw [← conj_exp, ← conj_exp, exp_int_shift]

theorem frameAngle_add_int (ψ : ℝ) (k : ℤ) :
    frameAngle A (ψ + 2 * π * k) = frameAngle A ψ + 2 * π * k := by
  unfold frameAngle; rw [frameFac_add_int]; ring

theorem frame_exp (ψ : ℝ) :
    A (exp (ψ * I)) = (‖A (exp (ψ * I))‖ : ℂ) * exp (frameAngle A ψ * I) := by
  set w := frameFac A ψ
  have hE : exp (-(ψ * I)) * exp (ψ * I) = 1 := by rw [← Complex.exp_add]; simp
  have hAw : A (exp (ψ * I)) = w * exp (ψ * I) := by
    simp only [w, frameFac, mul_assoc, hE, mul_one]
  have hn : ‖A (exp (ψ * I))‖ = ‖w‖ := by
    rw [hAw, norm_mul, norm_exp_ofReal_mul_I, mul_one]
  have hpol : (‖w‖ : ℂ) * exp (arg w * I) = w := norm_mul_exp_arg_mul_I w
  rw [hn, frameAngle]
  push_cast
  rw [show ((ψ : ℂ) + (arg w : ℂ)) * I = arg w * I + ψ * I by ring, Complex.exp_add,
    ← mul_assoc, hpol, hAw]

theorem frame_injective_dir (hA : IsPositive A) {u v : ℂ} {r s : ℝ}
    (h : (r : ℂ) * A u = (s : ℂ) * A v) : (r : ℂ) * u = (s : ℂ) * v := by
  by_contra hne
  have hz : (r : ℂ) * u - (s : ℂ) * v ≠ 0 := sub_ne_zero.2 hne
  have := hA _ hz
  have h0 : A ((r : ℂ) * u - (s : ℂ) * v) = 0 := by
    rw [map_sub, ← real_smul, ← real_smul, A.map_smul, A.map_smul, real_smul, real_smul, h,
      sub_self]
  rw [h0, zero_mul, zero_re] at this
  exact lt_irrefl _ this

theorem frameAngle_injective (hA : IsPositive A) : Function.Injective (frameAngle A) := by
  intro a b h
  have ha := frame_exp (A := A) a
  have hb := frame_exp (A := A) b
  set ra := ‖A (exp (a * I))‖
  set rb := ‖A (exp (b * I))‖
  have hra : 0 < ra := norm_pos_iff.2 fun h0 => by
    have := hA _ (exp_ne a); rw [h0, zero_mul, zero_re] at this; exact lt_irrefl _ this
  have hrb : 0 < rb := norm_pos_iff.2 fun h0 => by
    have := hA _ (exp_ne b); rw [h0, zero_mul, zero_re] at this; exact lt_irrefl _ this
  have heq : (rb : ℂ) * A (exp (a * I)) = (ra : ℂ) * A (exp (b * I)) := by
    rw [ha, hb, h]; ring
  have h2 := frame_injective_dir hA heq
  have hnorm := congrArg norm h2
  simp only [norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos hra, abs_of_pos hrb,
    norm_exp_ofReal_mul_I, mul_one] at hnorm
  rw [hnorm] at h2
  have he : exp (a * I) = exp (b * I) :=
    mul_left_cancel₀ (by exact_mod_cast hra.ne') h2
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 he
  have hab : a = b + 2 * π * k := by
    have := congrArg Complex.im hk; simp at this; linarith
  rw [hab, frameAngle_add_int] at h
  have hk0 : (k : ℝ) = 0 := by
    have : 2 * π * (k : ℝ) = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left (by positivity)
  rw [hab, hk0]; ring

theorem frameAngle_strictMono (hA : IsPositive A) : StrictMono (frameAngle A) := by
  refine ((continuous_frameAngle hA).strictMono_of_inj
    (frameAngle_injective hA)).resolve_right fun hanti => ?_
  have h1 := hanti (show (0 : ℝ) < 0 + 2 * π * (1 : ℤ) by push_cast; positivity)
  rw [frameAngle_add_int] at h1
  push_cast at h1
  linarith [Real.pi_pos]

/-- **Order of directions under a positive frame.** -/
theorem frame_order (hA : IsPositive A) {n : ℕ} (ψ : ℕ → ℝ)
    (hψ : ∀ i j, i < j → j < n → ψ i ≤ ψ j) (hw : ∀ i < n, ψ i ≤ ψ 0 + 2 * π) :
    (∀ i j, i < j → j < n → frameAngle A (ψ i) ≤ frameAngle A (ψ j)) ∧
      ∀ i < n, frameAngle A (ψ i) ≤ frameAngle A (ψ 0) + 2 * π := by
  have hm := (frameAngle_strictMono hA).monotone
  refine ⟨fun i j hij hj => hm (hψ i j hij hj), fun i hi => ?_⟩
  have := hm (hw i hi)
  have h2 := frameAngle_add_int (A := A) (ψ 0) 1
  push_cast at h2
  rw [mul_one] at h2
  linarith

end IvanovFrameOrder
