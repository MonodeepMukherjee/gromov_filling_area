/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Discrete heat traces, Weyl comparison with `2π`, and Fenchel–Nielsen collars

Support for the spectral / Teichmüller search (`run_100hr_spectral_teichmuller_attack.py`).

* `heatTrace λ t = ∑ᵢ exp (-t λᵢ)`, the trace of the discrete heat kernel of a finite spectrum.
  `heatTrace_pos`: it is positive on a nonempty spectrum. `heatTrace_antitone`: it is
  nonincreasing in `t` when all `λᵢ ≥ 0`. `one_le_heatTrace`: a zero mode forces
  `heatTrace ≥ 1` (the McKean–Singer constant-mode floor).
* `weylLeading A t = A / (4πt)`, the leading Weyl term. `weylLeading_ge_of_two_pi_le`: an area
  of at least `2π` gives a leading term of at least `1 / (2t)`. `weylLeading_mono` compares two
  areas.
* `collarWidth ℓ = arsinh (1 / sinh (ℓ/2))` and `collarArea ℓ = 2ℓ sinh (collarWidth ℓ)`, the
  standard collar about a simple closed geodesic of length `ℓ`. `collarArea_eq`:
  `collarArea ℓ = 2ℓ / sinh (ℓ/2)`. `collarArea_pos` and `collarArea_le_four`: `0 < area ≤ 4`.
* `hyperbolicFillingArea g = 2π (2g - 1)`, the Gauss–Bonnet area of a hyperbolic surface of
  genus `g` with one geodesic boundary. `two_pi_le_hyperbolicFillingArea`: it is at least `2π`
  for `g ≥ 1`.
-/

@[expose] public section

open Real Finset

namespace GromovFillingArea.SpectralTeichmuller

/-! ### Heat trace -/

/-- The heat trace of a finite spectrum. -/
noncomputable def heatTrace {ι : Type*} (s : Finset ι) (lam : ι → ℝ) (t : ℝ) : ℝ :=
  ∑ i ∈ s, exp (-t * lam i)

theorem heatTrace_pos {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (lam : ι → ℝ) (t : ℝ) :
    0 < heatTrace s lam t :=
  Finset.sum_pos (fun _ _ => exp_pos _) hs

theorem heatTrace_antitone {ι : Type*} (s : Finset ι) {lam : ι → ℝ}
    (hlam : ∀ i ∈ s, 0 ≤ lam i) {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) :
    heatTrace s lam t₂ ≤ heatTrace s lam t₁ := by
  unfold heatTrace
  refine Finset.sum_le_sum fun i hi => exp_le_exp.2 ?_
  nlinarith [hlam i hi]

theorem one_le_heatTrace {ι : Type*} {s : Finset ι} {lam : ι → ℝ} {j : ι} (hj : j ∈ s)
    (h0 : lam j = 0) (t : ℝ) : 1 ≤ heatTrace s lam t := by
  unfold heatTrace
  calc (1 : ℝ) = exp (-t * lam j) := by rw [h0, mul_zero, exp_zero]
    _ ≤ ∑ i ∈ s, exp (-t * lam i) :=
      Finset.single_le_sum (fun i _ => (exp_pos (-t * lam i)).le) hj

/-! ### Weyl leading term -/

/-- Leading Weyl term `A / (4πt)` of the heat trace of a surface of area `A`. -/
noncomputable def weylLeading (A t : ℝ) : ℝ := A / (4 * π * t)

theorem weylLeading_mono {A B t : ℝ} (ht : 0 < t) (h : A ≤ B) :
    weylLeading A t ≤ weylLeading B t :=
  div_le_div_of_nonneg_right h (by positivity)

theorem weylLeading_two_pi {t : ℝ} (ht : 0 < t) : weylLeading (2 * π) t = 1 / (2 * t) := by
  unfold weylLeading
  field_simp
  ring

theorem weylLeading_ge_of_two_pi_le {A t : ℝ} (ht : 0 < t) (h : 2 * π ≤ A) :
    1 / (2 * t) ≤ weylLeading A t :=
  weylLeading_two_pi ht ▸ weylLeading_mono ht h

/-! ### Collars -/

/-- Half-width of the standard collar about a closed geodesic of length `ℓ`. -/
noncomputable def collarWidth (ℓ : ℝ) : ℝ := arsinh (1 / sinh (ℓ / 2))

/-- Area `2ℓ sinh w` of the collar of half-width `w = collarWidth ℓ`. -/
noncomputable def collarArea (ℓ : ℝ) : ℝ := 2 * ℓ * sinh (collarWidth ℓ)

theorem collarArea_eq (ℓ : ℝ) : collarArea ℓ = 2 * ℓ / sinh (ℓ / 2) := by
  unfold collarArea collarWidth
  rw [sinh_arsinh]
  ring

theorem collarWidth_pos {ℓ : ℝ} (hℓ : 0 < ℓ) : 0 < collarWidth ℓ := by
  unfold collarWidth
  have : 0 < sinh (ℓ / 2) := sinh_pos_iff.2 (by linarith)
  exact arsinh_pos_iff.2 (by positivity)

theorem collarArea_pos {ℓ : ℝ} (hℓ : 0 < ℓ) : 0 < collarArea ℓ := by
  have : 0 < sinh (ℓ / 2) := sinh_pos_iff.2 (by linarith)
  rw [collarArea_eq]
  positivity

theorem collarArea_le_four {ℓ : ℝ} (hℓ : 0 < ℓ) : collarArea ℓ ≤ 4 := by
  have hs : 0 < sinh (ℓ / 2) := sinh_pos_iff.2 (by linarith)
  have hle : ℓ / 2 ≤ sinh (ℓ / 2) := self_le_sinh_iff.2 (by linarith)
  rw [collarArea_eq, div_le_iff₀ hs]
  linarith

/-! ### Gauss–Bonnet comparison -/

/-- Area of a hyperbolic surface of genus `g` with one geodesic boundary component. -/
noncomputable def hyperbolicFillingArea (g : ℕ) : ℝ := 2 * π * (2 * g - 1)

theorem two_pi_le_hyperbolicFillingArea {g : ℕ} (hg : 1 ≤ g) :
    2 * π ≤ hyperbolicFillingArea g := by
  unfold hyperbolicFillingArea
  have : (1 : ℝ) ≤ g := by exact_mod_cast hg
  nlinarith [pi_pos]

end GromovFillingArea.SpectralTeichmuller
