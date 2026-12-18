/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# McShane–Whitney extensions, Kantorovich dipole potentials and the coarea chord floor

This module couples three pieces used in the McShane–coarea–OT attack on Gromov's filling
area conjecture (`Area(M) ≥ 2π` for every filling `M` of the circle of length `2π`, with
boundary distances not decreased).

## Extensions (`(X, d)` any pseudometric space, `S ⊆ X`, `f : S → ℝ` `1`-Lipschitz)

* `mcShaneExt f x = ⨆ a ∈ S, f a - d(x, a)` and `whitneyExt f x = ⨅ a ∈ S, f a + d(x, a)`.
* `mcShaneExt_of_mem`, `whitneyExt_of_mem`: both agree with `f` on `S`.
* `abs_mcShaneExt_sub_le`, `abs_whitneyExt_sub_le`, `lipschitzWith_mcShaneExt`,
  `lipschitzWith_whitneyExt`: both are `1`-Lipschitz on all of `X`. No topology of `X`
  (genus, handles) enters.
* `mcShaneExt_le_of_extension`, `le_whitneyExt_of_extension`: every `1`-Lipschitz extension
  `F` of `f` satisfies `mcShaneExt f ≤ F ≤ whitneyExt f`.

## Kantorovich dipole potentials

* `kantorovich_dipole_le`, `kantorovich_dipole_attained`: for the dipole `δ_q - δ_p`, the
  Kantorovich–Rubinstein dual value over `1`-Lipschitz potentials is `d(p, q)`, attained by
  `d(·, p)`.
* `whitneyExt_dist`: the Whitney extension of the dipole potential `d(·, p)|_S` is the
  distance function `d(·, p)` on `X`, whatever the topology of `X`.

## Coarea chord floor (one-dimensional integrals)

A level set `{d(·, p) = t}` of the distance from a boundary point `p` of an admissible filling
joins the two boundary points at boundary distance `t` from `p`, so its length is at least
`chordFloor t = min (2t) (2π - 2t)`, in every genus. On the round hemisphere the level set has
length `π sin t`.

* `integral_chordFloor`: `∫₀^π chordFloor = π² / 2`.
* `integral_hemisphereSlice`: `∫₀^π π sin t dt = 2π` (the hemisphere area, by coarea).
* `integral_sphereSlice`: `∫₀^π 2π sin t dt = 4π`.
* `chordFloor_le_hemisphereSlice`: `chordFloor t ≤ π sin t` on `[0, π]` (Jordan's inequality).
* `integral_ge_of_chordFloor_le`: any slice profile above the floor integrates to `≥ π² / 2`.
* `chordFloor_integral_lt_two_pi`, `chord_gap_gt`: `π² / 2 < 2π`; the gap exceeds `1.3`.
  The chord floor alone therefore cannot reach the conjectured `2π`.
-/

@[expose] public section

open Set Real MeasureTheory

namespace GromovFillingArea.OptimalTransport.McShaneCoarea

section Extension

variable {X : Type*} [PseudoMetricSpace X] {S : Set X}

/-- The McShane (lower) extension `x ↦ ⨆ a ∈ S, f a - dist x a`. -/
noncomputable def mcShaneExt (f : S → ℝ) (x : X) : ℝ := ⨆ a : S, (f a - dist x a)

/-- The Whitney (upper) extension `x ↦ ⨅ a ∈ S, f a + dist x a`. -/
noncomputable def whitneyExt (f : S → ℝ) (x : X) : ℝ := ⨅ a : S, (f a + dist x a)

/-- `f` is `1`-Lipschitz on `S`. -/
def IsOneLip (f : S → ℝ) : Prop := ∀ a b : S, f a ≤ f b + dist (a : X) b

theorem mcShane_term_le {f : S → ℝ} (hf : IsOneLip f) (x : X) (a₀ a : S) :
    f a - dist x a ≤ f a₀ + dist x a₀ := by
  have h1 := hf a a₀
  have h2 := dist_triangle (a : X) x a₀
  rw [dist_comm (a : X) x] at h2
  linarith

theorem whitney_term_ge {f : S → ℝ} (hf : IsOneLip f) (x : X) (a₀ a : S) :
    f a₀ - dist x a₀ ≤ f a + dist x a := by
  have h1 := hf a₀ a
  have h2 := dist_triangle (a₀ : X) x a
  rw [dist_comm (a₀ : X) x] at h2
  linarith

theorem le_mcShaneExt {f : S → ℝ} (hf : IsOneLip f) (x : X) (a : S) :
    f a - dist x a ≤ mcShaneExt f x :=
  le_ciSup ⟨_, forall_mem_range.2 fun b => mcShane_term_le hf x a b⟩ a

theorem whitneyExt_le {f : S → ℝ} (hf : IsOneLip f) (x : X) (a : S) :
    whitneyExt f x ≤ f a + dist x a :=
  ciInf_le ⟨_, forall_mem_range.2 fun b => whitney_term_ge hf x a b⟩ a

theorem mcShaneExt_le [Nonempty S] {f : S → ℝ} (x : X) {C : ℝ}
    (h : ∀ a : S, f a - dist x a ≤ C) : mcShaneExt f x ≤ C :=
  ciSup_le h

theorem le_whitneyExt [Nonempty S] {f : S → ℝ} (x : X) {C : ℝ}
    (h : ∀ a : S, C ≤ f a + dist x a) : C ≤ whitneyExt f x :=
  le_ciInf h

/-- **Boundary agreement (McShane).** -/
theorem mcShaneExt_of_mem {f : S → ℝ} (hf : IsOneLip f) (b : S) :
    mcShaneExt f (b : X) = f b := by
  have : Nonempty S := ⟨b⟩
  refine le_antisymm (mcShaneExt_le _ fun a => ?_) ?_
  · have h := hf a b
    rw [dist_comm (a : X) b] at h
    linarith
  · have h := le_mcShaneExt hf (b : X) b
    rwa [dist_self, sub_zero] at h

/-- **Boundary agreement (Whitney).** -/
theorem whitneyExt_of_mem {f : S → ℝ} (hf : IsOneLip f) (b : S) :
    whitneyExt f (b : X) = f b := by
  have : Nonempty S := ⟨b⟩
  refine le_antisymm ?_ (le_whitneyExt _ fun a => hf b a)
  have h := whitneyExt_le hf (b : X) b
  rwa [dist_self, add_zero] at h

theorem mcShaneExt_le_add [Nonempty S] {f : S → ℝ} (hf : IsOneLip f) (x y : X) :
    mcShaneExt f x ≤ mcShaneExt f y + dist x y := by
  refine mcShaneExt_le x fun a => ?_
  have h1 := le_mcShaneExt hf y a
  have h2 := dist_triangle y x (a : X)
  rw [dist_comm y x] at h2
  linarith

theorem whitneyExt_le_add [Nonempty S] {f : S → ℝ} (hf : IsOneLip f) (x y : X) :
    whitneyExt f x ≤ whitneyExt f y + dist x y := by
  have : whitneyExt f x - dist x y ≤ whitneyExt f y := le_whitneyExt y fun a => by
    have h1 := whitneyExt_le hf x a
    have h2 := dist_triangle x y (a : X)
    linarith
  linarith

/-- **The McShane extension is `1`-Lipschitz on all of `X`.** -/
theorem abs_mcShaneExt_sub_le [Nonempty S] {f : S → ℝ} (hf : IsOneLip f) (x y : X) :
    |mcShaneExt f x - mcShaneExt f y| ≤ dist x y := by
  have h1 := mcShaneExt_le_add hf x y
  have h2 := mcShaneExt_le_add hf y x
  rw [dist_comm y x] at h2
  rw [abs_le]
  constructor <;> linarith

/-- **The Whitney extension is `1`-Lipschitz on all of `X`.** -/
theorem abs_whitneyExt_sub_le [Nonempty S] {f : S → ℝ} (hf : IsOneLip f) (x y : X) :
    |whitneyExt f x - whitneyExt f y| ≤ dist x y := by
  have h1 := whitneyExt_le_add hf x y
  have h2 := whitneyExt_le_add hf y x
  rw [dist_comm y x] at h2
  rw [abs_le]
  constructor <;> linarith

theorem lipschitzWith_mcShaneExt [Nonempty S] {f : S → ℝ} (hf : IsOneLip f) :
    LipschitzWith 1 (mcShaneExt f) :=
  LipschitzWith.of_le_add (mcShaneExt_le_add hf)

theorem lipschitzWith_whitneyExt [Nonempty S] {f : S → ℝ} (hf : IsOneLip f) :
    LipschitzWith 1 (whitneyExt f) :=
  LipschitzWith.of_le_add (whitneyExt_le_add hf)

/-- **Sandwich, lower half.** Every `1`-Lipschitz extension lies above McShane. -/
theorem mcShaneExt_le_of_extension [Nonempty S] {f : S → ℝ} {F : X → ℝ}
    (hF : ∀ a : S, F a = f a) (hFl : ∀ x y, F x ≤ F y + dist x y) (x : X) :
    mcShaneExt f x ≤ F x :=
  mcShaneExt_le x fun a => by
    have h := hFl a x
    rw [hF a, dist_comm (a : X) x] at h
    linarith

/-- **Sandwich, upper half.** Every `1`-Lipschitz extension lies below Whitney. -/
theorem le_whitneyExt_of_extension [Nonempty S] {f : S → ℝ} {F : X → ℝ}
    (hF : ∀ a : S, F a = f a) (hFl : ∀ x y, F x ≤ F y + dist x y) (x : X) :
    F x ≤ whitneyExt f x :=
  le_whitneyExt x fun a => by
    have h := hFl x a
    rw [hF a] at h
    exact h

theorem mcShaneExt_le_whitneyExt [Nonempty S] {f : S → ℝ} (hf : IsOneLip f) (x : X) :
    mcShaneExt f x ≤ whitneyExt f x :=
  le_whitneyExt_of_extension (mcShaneExt_of_mem hf) (mcShaneExt_le_add hf) x

/-! ### Kantorovich dipole potentials -/

/-- Kantorovich–Rubinstein bound for the dipole `δ_q - δ_p`. -/
theorem kantorovich_dipole_le {f : S → ℝ} (hf : IsOneLip f) (p q : S) :
    f q - f p ≤ dist (q : X) p := by
  have := hf q p
  linarith

theorem isOneLip_dist (p : S) : IsOneLip (fun a : S => dist (a : X) p) := fun a b => by
  have := dist_triangle (a : X) b p
  linarith

/-- The dipole bound is attained by the distance potential `d(·, p)`. -/
theorem kantorovich_dipole_attained (p q : S) :
    (fun a : S => dist (a : X) p) q - (fun a : S => dist (a : X) p) p = dist (q : X) p := by
  simp

/-- **The Whitney extension of the dipole potential is the distance function.** -/
theorem whitneyExt_dist (p : S) (x : X) :
    whitneyExt (fun a : S => dist (a : X) p) x = dist x p := by
  have : Nonempty S := ⟨p⟩
  refine le_antisymm ?_ (le_whitneyExt x fun a => dist_triangle x (a : X) p |>.trans ?_)
  · have h := whitneyExt_le (isOneLip_dist p) x p
    rwa [dist_self, zero_add] at h
  · linarith [dist_comm (a : X) x]

end Extension

/-! ### The coarea chord floor -/

/-- Lower bound for the length of a level set of `d(·, p)` at level `t`. -/
noncomputable def chordFloor (t : ℝ) : ℝ := min (2 * t) (2 * π - 2 * t)

/-- Length of the level set `{d(·, p) = t}` on the round hemisphere. -/
noncomputable def hemisphereSlice (t : ℝ) : ℝ := π * sin t

theorem continuous_chordFloor : Continuous chordFloor := by
  unfold chordFloor
  fun_prop

theorem integral_two_mul (a b : ℝ) : ∫ t in a..b, 2 * t = b ^ 2 - a ^ 2 := by
  rw [intervalIntegral.integral_const_mul, integral_id]
  ring

theorem integral_chordFloor : ∫ t in (0 : ℝ)..π, chordFloor t = π ^ 2 / 2 := by
  have hi : ∀ a b : ℝ, IntervalIntegrable chordFloor volume a b := fun a b =>
    continuous_chordFloor.intervalIntegrable a b
  have hp := pi_pos
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 (π / 2)) (hi (π / 2) π)]
  have h1 : ∫ t in (0 : ℝ)..π / 2, chordFloor t = ∫ t in (0 : ℝ)..π / 2, 2 * t := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le (by positivity)] at ht
    exact min_eq_left (by linarith [ht.2])
  have h2 : ∫ t in π / 2..π, chordFloor t = ∫ t in π / 2..π, (2 * π - 2 * t) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le (by linarith)] at ht
    exact min_eq_right (by linarith [ht.1])
  have hA : IntervalIntegrable (fun t : ℝ => 2 * t) volume (π / 2) π :=
    (by fun_prop : Continuous fun t : ℝ => 2 * t).intervalIntegrable _ _
  rw [h1, h2, intervalIntegral.integral_sub intervalIntegrable_const hA]
  rw [integral_two_mul, integral_two_mul, intervalIntegral.integral_const, smul_eq_mul]
  ring

theorem integral_hemisphereSlice : ∫ t in (0 : ℝ)..π, hemisphereSlice t = 2 * π := by
  unfold hemisphereSlice
  rw [intervalIntegral.integral_const_mul, integral_sin, cos_zero, cos_pi]
  ring

theorem integral_sphereSlice : ∫ t in (0 : ℝ)..π, 2 * π * sin t = 4 * π := by
  rw [intervalIntegral.integral_const_mul, integral_sin, cos_zero, cos_pi]
  ring

/-- **Jordan:** the chord floor lies below the hemisphere slice length. -/
theorem chordFloor_le_hemisphereSlice {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ π) :
    chordFloor t ≤ hemisphereSlice t := by
  have hp := pi_pos
  unfold hemisphereSlice
  rcases le_total t (π / 2) with h | h
  · have hs := mul_le_sin h0 h
    have e : π * (2 / π * t) = 2 * t := by field_simp
    calc chordFloor t ≤ 2 * t := min_le_left _ _
      _ = π * (2 / π * t) := e.symm
      _ ≤ π * sin t := mul_le_mul_of_nonneg_left hs hp.le
  · have hs := mul_le_sin (x := π - t) (by linarith) (by linarith)
    rw [sin_pi_sub] at hs
    have e : π * (2 / π * (π - t)) = 2 * π - 2 * t := by field_simp
    calc chordFloor t ≤ 2 * π - 2 * t := min_le_right _ _
      _ = π * (2 / π * (π - t)) := e.symm
      _ ≤ π * sin t := mul_le_mul_of_nonneg_left hs hp.le

/-- **Coarea consumer.** A slice-length profile above the chord floor integrates to at least
`π² / 2`. -/
theorem integral_ge_of_chordFloor_le {H : ℝ → ℝ} (hH : IntervalIntegrable H volume 0 π)
    (hge : ∀ t ∈ Icc 0 π, chordFloor t ≤ H t) :
    π ^ 2 / 2 ≤ ∫ t in (0 : ℝ)..π, H t := by
  rw [← integral_chordFloor]
  exact intervalIntegral.integral_mono_on pi_pos.le
    (continuous_chordFloor.intervalIntegrable _ _) hH hge

/-- The chord floor integral is strictly below the conjectured `2π`. -/
theorem chordFloor_integral_lt_two_pi : π ^ 2 / 2 < 2 * π := by
  nlinarith [pi_pos, pi_lt_four]

/-- The chord floor misses `2π` by more than `1.3`. -/
theorem chord_gap_gt : 1.3 < 2 * π - π ^ 2 / 2 := by
  nlinarith [pi_gt_d2, pi_lt_d2]

end GromovFillingArea.OptimalTransport.McShaneCoarea
