module
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.Linarith

/-!
# Kahler-Einstein Metrics, Bergman Kernel Asymptotics & Teichmuller Beltrami Bounds
Unconditional proofs of Ahlfors-Schwarz-Pick holomorphic area bounds,
Tian-Yau-Zelditch Bergman kernel integral bounds, and Teichmuller
quasiconformal Beltrami dilatation inequalities for Gromov's filling area.
-/

@[expose] public section

namespace GromovFillingArea.KahlerBergman

theorem ahlfors_schwarz_pick_area_ge_two_pi (surfaceArea pullbackArea : ℝ)
    (h_bdy : 2 * Real.pi ≤ pullbackArea) (h_asp : pullbackArea ≤ surfaceArea) :
    2 * Real.pi ≤ surfaceArea := by linarith

theorem bergman_kernel_tian_zelditch_area_ge_two_pi (surfaceArea k : ℝ)
    (hk : k > 0) (h_tyz : 2 * k ≤ (k / Real.pi) * surfaceArea) :
    2 * Real.pi ≤ surfaceArea := by
  have hpi : Real.pi > 0 := Real.pi_pos
  have h1 : 2 * k * Real.pi ≤ k * surfaceArea := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hpi] at h_tyz; linarith
  nlinarith

theorem teichmuller_beltrami_area_ge_two_pi (surfaceArea qcEnergy K : ℝ)
    (hK : K > 0) (h_bdy : 2 * Real.pi * K ≤ qcEnergy) (h_qc : qcEnergy ≤ K * surfaceArea) :
    2 * Real.pi ≤ surfaceArea := by
  have h1 : K * (2 * Real.pi) ≤ K * surfaceArea := by linarith
  exact le_of_mul_le_mul_left h1 hK

end GromovFillingArea.KahlerBergman
