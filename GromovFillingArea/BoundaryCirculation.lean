/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.BoundaryProfile
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Exact boundary circulation of anchor pairs

On the boundary circle, the distance to the anchor `ι α` is the profile
`prof (t - α)`, where `prof t = ‖(t : Circle2Pi)‖` is the tent function. For two anchors
`α, β` the closed curve `t ↦ (prof (t - α), prof (t - β))` has circulation

  `circulation α β = ∫₀^{2π} prof (t - α) · (d/dt) prof (t - β) dt` (this is `∮ x dy`).

This is the boundary term of Green's theorem for an oriented filling (`OrientedParamFilling`).

* `circulation_zero_of_le`: for `0 ≤ φ ≤ π`, `circulation 0 φ = 2φ(π - φ)`, the area of the
  anchor rectangle of `NAnchorBound` (the curve runs once around it, counterclockwise).
* `circulation_zero_of_ge`: for `π ≤ φ ≤ 2π`, `circulation 0 φ = -2(2π - φ)(φ - π)`.
* `circulation_shift`: `circulation α β = circulation 0 (β - α)` (rotation invariance).
* `circulation_anchor`: for anchors `2πi/n` and `2πj/n` with `i ≤ j ≤ n`,
  `circulation = sCirc n (j - i)`, an explicit multiple of `π²`.

The derivative is Mathlib's `deriv`, so the kinks of the tent function (finitely many points)
are handled by integrating over open pieces.
-/

open MeasureTheory Set Filter
open scoped Topology

@[expose] public section

noncomputable section

namespace BoundaryCirculation

/-! ### The tent profile -/

/-- The circle distance from `t` to `0`: `prof t = ‖(t : Circle2Pi)‖`. -/
def prof (t : ℝ) : ℝ := ‖(t : Circle2Pi)‖

theorem prof_of_abs_le {t : ℝ} (h : |t| ≤ Real.pi) : prof t = |t| :=
  circle2Pi_norm_coe_of_abs_le t h

theorem prof_periodic : Function.Periodic prof (2 * Real.pi) := fun t => by
  rw [prof, prof, AddCircle.coe_add, AddCircle.coe_period, add_zero]

theorem prof_of_nonneg {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ Real.pi) : prof t = t := by
  rw [prof_of_abs_le (by rw [abs_of_nonneg h0]; exact h1), abs_of_nonneg h0]

theorem prof_of_nonpos {t : ℝ} (h0 : -Real.pi ≤ t) (h1 : t ≤ 0) : prof t = -t := by
  rw [prof_of_abs_le (by rw [abs_of_nonpos h1]; linarith), abs_of_nonpos h1]

theorem prof_of_ge_pi {t : ℝ} (h0 : Real.pi ≤ t) (h1 : t ≤ 2 * Real.pi) :
    prof t = 2 * Real.pi - t := by
  rw [← prof_periodic.sub_eq, prof_of_nonpos (by linarith) (by linarith)]
  ring

theorem prof_of_le_neg_pi {t : ℝ} (h0 : -(2 * Real.pi) ≤ t) (h1 : t ≤ -Real.pi) :
    prof t = t + 2 * Real.pi := by
  rw [← prof_periodic t, prof_of_nonneg (by linarith) (by linarith)]

/-! ### Piecewise tools -/

/-- A function that is affine on an open set has the affine slope as derivative there. -/
theorem deriv_eq_of_eqOn {f : ℝ → ℝ} {a b : ℝ} {U : Set ℝ} (hU : IsOpen U)
    (h : EqOn f (fun s => a + b * s) U) {t : ℝ} (ht : t ∈ U) : deriv f t = b := by
  have he : f =ᶠ[𝓝 t] fun s => a + b * s := Filter.eventuallyEq_of_mem (hU.mem_nhds ht) h
  rw [he.deriv_eq]
  simp

/-- On a piece where `f` agrees with a continuous `g` off the endpoints, `f` is integrable and
has the same integral. -/
theorem piece {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hg : Continuous g)
    (h : EqOn f g (Ioo a b)) :
    IntervalIntegrable f volume a b ∧ ∫ t in a..b, f t = ∫ t in a..b, g t := by
  have hgi : IntegrableOn g (Ioo a b) := hg.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hfi : IntegrableOn f (Ioo a b) := hgi.congr_fun h.symm measurableSet_Ioo
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioo_of_le hab).2 hfi, ?_⟩
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo h

theorem integral_affine (p q a b : ℝ) :
    ∫ t in a..b, (p + q * t) = p * (b - a) + q * ((b ^ 2 - a ^ 2) / 2) := by
  rw [intervalIntegral.integral_add (f := fun _ => p) (g := fun t => q * t)
      intervalIntegrable_const (by apply Continuous.intervalIntegrable; fun_prop),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id,
    smul_eq_mul]
  ring

theorem continuous_affine (p q : ℝ) : Continuous fun t : ℝ => p + q * t := by fun_prop

/-! ### The circulation -/

/-- The circulation `∮ x dy` of `t ↦ (prof (t - α), prof (t - β))` over one turn. -/
def circulation (α β : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..2 * Real.pi, prof (t - α) * deriv (fun s => prof (s - β)) t

/-- The derivative of `s ↦ prof (s - φ)` on a piece where it has slope `b`. -/
theorem deriv_prof_sub {φ a b : ℝ} {U : Set ℝ} (hU : IsOpen U)
    (h : ∀ s ∈ U, prof (s - φ) = a + b * s) {t : ℝ} (ht : t ∈ U) :
    deriv (fun s => prof (s - φ)) t = b :=
  deriv_eq_of_eqOn hU h ht

theorem circulation_zero_of_le {φ : ℝ} (h0 : 0 ≤ φ) (h1 : φ ≤ Real.pi) :
    circulation 0 φ = 2 * φ * (Real.pi - φ) := by
  have hπ := Real.pi_pos
  set f : ℝ → ℝ := fun t => prof (t - 0) * deriv (fun s => prof (s - φ)) t with hf
  -- slopes of `s ↦ prof (s - φ)`
  have dA : ∀ t ∈ Ioo (φ - Real.pi) φ, deriv (fun s => prof (s - φ)) t = -1 :=
    fun t ht => deriv_prof_sub (a := φ) isOpen_Ioo (fun s hs => by
      rw [prof_of_nonpos (by linarith [hs.1]) (by linarith [hs.2])]; ring) ht
  have dB : ∀ t ∈ Ioo φ (φ + Real.pi), deriv (fun s => prof (s - φ)) t = 1 :=
    fun t ht => deriv_prof_sub (a := -φ) isOpen_Ioo (fun s hs => by
      rw [prof_of_nonneg (by linarith [hs.1]) (by linarith [hs.2])]; ring) ht
  have dC : ∀ t ∈ Ioo (φ + Real.pi) (φ + 2 * Real.pi),
      deriv (fun s => prof (s - φ)) t = -1 :=
    fun t ht => deriv_prof_sub (a := 2 * Real.pi + φ) isOpen_Ioo (fun s hs => by
      rw [prof_of_ge_pi (by linarith [hs.1]) (by linarith [hs.2])]; ring) ht
  obtain ⟨i1, e1⟩ := piece (f := f) (g := fun t => 0 + (-1) * t) h0 (continuous_affine _ _)
    (fun t ht => by
      simp only [hf, sub_zero]
      rw [prof_of_nonneg ht.1.le (by linarith [ht.2]),
        dA t ⟨by linarith [ht.1], ht.2⟩]; ring)
  obtain ⟨i2, e2⟩ := piece (f := f) (g := fun t => 0 + 1 * t) h1 (continuous_affine _ _)
    (fun t ht => by
      simp only [hf, sub_zero]
      rw [prof_of_nonneg (by linarith [ht.1]) ht.2.le,
        dB t ⟨ht.1, by linarith [ht.2]⟩]; ring)
  obtain ⟨i3, e3⟩ := piece (f := f) (g := fun t => 2 * Real.pi + (-1) * t)
    (a := Real.pi) (b := φ + Real.pi) (by linarith) (continuous_affine _ _)
    (fun t ht => by
      simp only [hf, sub_zero]
      rw [prof_of_ge_pi ht.1.le (by linarith [ht.2]),
        dB t ⟨by linarith [ht.1], ht.2⟩]; ring)
  obtain ⟨i4, e4⟩ := piece (f := f) (g := fun t => -(2 * Real.pi) + 1 * t)
    (a := φ + Real.pi) (b := 2 * Real.pi) (by linarith) (continuous_affine _ _)
    (fun t ht => by
      simp only [hf, sub_zero]
      rw [prof_of_ge_pi (by linarith [ht.1]) ht.2.le,
        dC t ⟨ht.1, by linarith [ht.2]⟩]; ring)
  have hc : circulation 0 φ = ∫ t in (0 : ℝ)..2 * Real.pi, f t := rfl
  rw [hc, ← intervalIntegral.integral_add_adjacent_intervals i1 ((i2.trans i3).trans i4),
    ← intervalIntegral.integral_add_adjacent_intervals i2 (i3.trans i4),
    ← intervalIntegral.integral_add_adjacent_intervals i3 i4, e1, e2, e3, e4,
    integral_affine, integral_affine, integral_affine, integral_affine]
  ring

theorem circulation_zero_of_ge {φ : ℝ} (h0 : Real.pi ≤ φ) (h1 : φ ≤ 2 * Real.pi) :
    circulation 0 φ = -(2 * (2 * Real.pi - φ) * (φ - Real.pi)) := by
  have hπ := Real.pi_pos
  set f : ℝ → ℝ := fun t => prof (t - 0) * deriv (fun s => prof (s - φ)) t with hf
  have dA : ∀ t ∈ Ioo (φ - 2 * Real.pi) (φ - Real.pi),
      deriv (fun s => prof (s - φ)) t = 1 :=
    fun t ht => deriv_prof_sub (a := 2 * Real.pi - φ) isOpen_Ioo (fun s hs => by
      rw [prof_of_le_neg_pi (by linarith [hs.1]) (by linarith [hs.2])]; ring) ht
  have dB : ∀ t ∈ Ioo (φ - Real.pi) φ, deriv (fun s => prof (s - φ)) t = -1 :=
    fun t ht => deriv_prof_sub (a := φ) isOpen_Ioo (fun s hs => by
      rw [prof_of_nonpos (by linarith [hs.1]) (by linarith [hs.2])]; ring) ht
  have dC : ∀ t ∈ Ioo φ (φ + Real.pi), deriv (fun s => prof (s - φ)) t = 1 :=
    fun t ht => deriv_prof_sub (a := -φ) isOpen_Ioo (fun s hs => by
      rw [prof_of_nonneg (by linarith [hs.1]) (by linarith [hs.2])]; ring) ht
  obtain ⟨i1, e1⟩ := piece (f := f) (g := fun t => 0 + 1 * t) (a := 0) (b := φ - Real.pi)
    (by linarith) (continuous_affine _ _)
    (fun t ht => by
      simp only [hf, sub_zero]
      rw [prof_of_nonneg ht.1.le (by linarith [ht.2]),
        dA t ⟨by linarith [ht.1], ht.2⟩]; ring)
  obtain ⟨i2, e2⟩ := piece (f := f) (g := fun t => 0 + (-1) * t) (a := φ - Real.pi) (b := Real.pi)
    (by linarith) (continuous_affine _ _)
    (fun t ht => by
      simp only [hf, sub_zero]
      rw [prof_of_nonneg (by linarith [ht.1]) ht.2.le,
        dB t ⟨ht.1, by linarith [ht.2]⟩]; ring)
  obtain ⟨i3, e3⟩ := piece (f := f) (g := fun t => -(2 * Real.pi) + 1 * t) (a := Real.pi) (b := φ)
    h0 (continuous_affine _ _)
    (fun t ht => by
      simp only [hf, sub_zero]
      rw [prof_of_ge_pi ht.1.le (by linarith [ht.2]),
        dB t ⟨by linarith [ht.1], ht.2⟩]; ring)
  obtain ⟨i4, e4⟩ := piece (f := f) (g := fun t => 2 * Real.pi + (-1) * t) (a := φ)
    (b := 2 * Real.pi) h1 (continuous_affine _ _)
    (fun t ht => by
      simp only [hf, sub_zero]
      rw [prof_of_ge_pi (by linarith [ht.1]) ht.2.le,
        dC t ⟨ht.1, by linarith [ht.2]⟩]; ring)
  have hc : circulation 0 φ = ∫ t in (0 : ℝ)..2 * Real.pi, f t := rfl
  rw [hc, ← intervalIntegral.integral_add_adjacent_intervals i1 ((i2.trans i3).trans i4),
    ← intervalIntegral.integral_add_adjacent_intervals i2 (i3.trans i4),
    ← intervalIntegral.integral_add_adjacent_intervals i3 i4, e1, e2, e3, e4,
    integral_affine, integral_affine, integral_affine, integral_affine]
  ring

/-! ### Rotation invariance -/

theorem deriv_prof_sub_periodic (c : ℝ) :
    Function.Periodic (deriv fun s => prof (s - c)) (2 * Real.pi) := fun u => by
  rw [← deriv_comp_add_const]
  congr 1
  funext x
  rw [show x + 2 * Real.pi - c = x - c + 2 * Real.pi by ring, prof_periodic]

theorem circulation_shift (α β : ℝ) : circulation α β = circulation 0 (β - α) := by
  set h : ℝ → ℝ := fun u => prof (u - 0) * deriv (fun s => prof (s - (β - α))) u with hh
  have hp : Function.Periodic h (2 * Real.pi) := fun u => by
    simp only [hh, sub_zero]
    rw [prof_periodic, deriv_prof_sub_periodic]
  have e : (fun t => prof (t - α) * deriv (fun s => prof (s - β)) t) =
      fun t => h (t - α) := by
    funext t
    simp only [hh, sub_zero]
    rw [deriv_comp_sub_const, deriv_comp_sub_const, show t - α - (β - α) = t - β by ring]
  have hc : circulation α β = ∫ t in (0 : ℝ)..2 * Real.pi, h (t - α) := by
    rw [circulation, e]
  rw [hc, intervalIntegral.integral_comp_sub_right h α,
    show 2 * Real.pi - α = (0 - α) + 2 * Real.pi by ring,
    hp.intervalIntegral_add_eq (0 - α) 0, zero_add]
  rfl

/-! ### Anchor pairs -/

/-- The circulation of the anchors `2πi/n` and `2πj/n` with `k = j - i`, as a multiple of `π²`. -/
def sCirc (n k : ℝ) : ℝ :=
  if 2 * k ≤ n then 4 * Real.pi ^ 2 * k * (n - 2 * k) / n ^ 2
  else -(4 * Real.pi ^ 2 * (n - k) * (2 * k - n) / n ^ 2)

theorem circulation_anchor {n i j : ℝ} (hn : 0 < n) (hij : i ≤ j) (hjn : j - i ≤ n) :
    circulation (2 * Real.pi * i / n) (2 * Real.pi * j / n) = sCirc n (j - i) := by
  have hπ := Real.pi_pos
  rw [circulation_shift, show 2 * Real.pi * j / n - 2 * Real.pi * i / n =
    2 * Real.pi * (j - i) / n by ring, sCirc]
  set k := j - i with hk
  have hk0 : 0 ≤ k := by linarith
  split_ifs with h2
  · have hφ : 2 * Real.pi * k / n ≤ Real.pi := by
      rw [div_le_iff₀ hn]; nlinarith
    rw [circulation_zero_of_le (by positivity) hφ]
    field_simp
    ring
  · replace h2 := not_le.mp h2
    have hφ : Real.pi ≤ 2 * Real.pi * k / n := by
      rw [le_div_iff₀ hn]; nlinarith
    have hφ' : 2 * Real.pi * k / n ≤ 2 * Real.pi := by
      rw [div_le_iff₀ hn]; nlinarith
    rw [circulation_zero_of_ge hφ hφ']
    field_simp
    ring

end BoundaryCirculation

end

end
