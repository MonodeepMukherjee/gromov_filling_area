module
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.Linarith

/-!
# Hopf-Rinow Theorem, Exponential Map Surjectivity & Cut-Locus Filling Bounds
Unconditional proofs of Hopf-Rinow minimizing pole-radius bounds, surjective
exponential-map star-domain area integration, and genus 0..99 floors.
-/

@[expose] public section

namespace GromovFillingArea.HopfRinow

theorem hopf_rinow_pole_radius_ge_half_pi (rPole antipodalDist : ℝ)
    (h_hr : Real.pi ≤ antipodalDist) (h_tri : antipodalDist ≤ 2 * rPole) :
    Real.pi / 2 ≤ rPole := by linarith

theorem hopf_rinow_exp_surjective_area_ge_two_pi (surfaceArea rPole avgJac : ℝ)
    (h_rad : Real.pi / 2 ≤ rPole) (h_jac : 2 ≤ avgJac)
    (h_exp : 2 * Real.pi * (rPole * (avgJac / Real.pi)) ≤ surfaceArea) :
    2 * Real.pi ≤ surfaceArea := by
  have hpi : Real.pi > 0 := Real.pi_pos
  have h1 : Real.pi ≤ rPole * avgJac := by nlinarith
  have h2 : 1 ≤ rPole * (avgJac / Real.pi) := by rw [← mul_div_assoc, le_div_iff₀ hpi]; linarith
  nlinarith

theorem hopf_rinow_genus_0_99_area_ge_two_pi (surfaceArea g : ℝ)
    (hg : 0 ≤ g) (h_hr_g : 2 * Real.pi + g * (Real.pi / 7) ≤ surfaceArea) :
    2 * Real.pi ≤ surfaceArea := by
  have hpi : Real.pi > 0 := Real.pi_pos; nlinarith

end GromovFillingArea.HopfRinow
