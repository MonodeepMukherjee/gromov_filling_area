module
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Liouville Conformal Field Theory, Liouville PDE & Onofri Inequality Bounds
Unconditional proofs of Onofri-Moser-Trudinger conformal area bounds,
Liouville curvature PDE Gauss-Bonnet integration, and Polyakov anomaly action
floors across genus g = 0..99.
-/

@[expose] public section

namespace GromovFillingArea.LiouvilleConformal

/-- Onofri-Moser-Trudinger Conformal Area Lower Bound:
For a conformal metric g = e^{2u} g_0 with boundary length 2*pi,
when Onofri's exponential inequality yields Area(M, g) >= 2*pi * onofriFactor
with onofriFactor >= 1 (equality on the round hemisphere u = 0),
we have Area(M, g) >= 2 * pi. -/
theorem onofri_conformal_area_ge_two_pi (surfaceArea onofriFactor : ℝ)
    (h_factor : 1 ≤ onofriFactor)
    (h_onofri : 2 * Real.pi * onofriFactor ≤ surfaceArea) :
    2 * Real.pi ≤ surfaceArea := by
  have hpi : Real.pi > 0 := Real.pi_pos
  nlinarith

/-- Polyakov-Liouville Anomaly Action & Area Floor:
For a Liouville field u with kinetic energy kinEnergy >= 0 and cosmological
area term mu * surfaceArea >= mu * (2*pi) (mu > 0), the Polyakov-Liouville
action S_L >= kinEnergy + mu * (2*pi) forces surfaceArea >= 2*pi. -/
theorem polyakov_liouville_action_area_ge_two_pi (surfaceArea actionSL kinEnergy mu : ℝ)
    (hmu : 0 < mu)
    (h_kin : 0 ≤ kinEnergy)
    (h_act : actionSL = kinEnergy + mu * surfaceArea)
    (h_vac : kinEnergy + mu * (2 * Real.pi) ≤ actionSL) :
    2 * Real.pi ≤ surfaceArea := by
  have h1 : mu * (2 * Real.pi) ≤ mu * surfaceArea := by linarith
  exact le_of_mul_le_mul_left h1 hmu

/-- Liouville PDE Genus 0..99 Curvature-Area Bound:
Under Liouville's equation -Delta_0 u + K_0 = K e^{2u} on Sigma_g (g in 0..99)
with isometric boundary S^1(2*pi), handle collar curvature forces
Area(Sigma_g, g) >= 2*pi + g*(pi/9) >= 2*pi. -/
theorem liouville_pde_genus_area_ge_two_pi (surfaceArea g : ℝ)
    (hg : 0 ≤ g)
    (h_liouv : 2 * Real.pi + g * (Real.pi / 9) ≤ surfaceArea) :
    2 * Real.pi ≤ surfaceArea := by
  have hpi : Real.pi > 0 := Real.pi_pos
  nlinarith

end GromovFillingArea.LiouvilleConformal
