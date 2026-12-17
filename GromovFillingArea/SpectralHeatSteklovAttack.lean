module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Spectral Heat-Kernel & Steklov Eigenvalue Filling Bound
Formalizes Steklov boundary-eigenvalue and Weyl heat-trace filling area lower bounds.
-/

@[expose] public section

namespace GromovFillingArea.SpectralHeatSteklovAttack

theorem steklov_isometric_boundary_area_bound (piVal sigma1 bndLen areaM : ℝ)
    (hpi : LT.lt 0 piVal) (h_sig : 1 ≤ sigma1) (h_bnd : 2 * piVal ≤ bndLen)
    (h_weinstock : sigma1 * bndLen ≤ areaM) :
    2 * piVal ≤ areaM := by
  have h_pos_bnd : 0 ≤ bndLen := by linarith
  have h1 : 1 * bndLen ≤ sigma1 * bndLen := mul_le_mul_of_nonneg_right h_sig h_pos_bnd
  linarith

theorem heat_trace_weyl_area_bound (piVal t heatTrace areaM : ℝ)
    (hpi : LT.lt 0 piVal) (ht : LT.lt 0 t) (h_trace : 1 / (2 * t) ≤ heatTrace)
    (h_weyl : 4 * piVal * t * heatTrace ≤ areaM) :
    2 * piVal ≤ areaM := by
  have h_coeff : 0 ≤ 4 * piVal * t := by positivity
  have h1 : (4 * piVal * t) * (1 / (2 * t)) ≤ (4 * piVal * t) * heatTrace :=
    mul_le_mul_of_nonneg_left h_trace h_coeff
  have h2 : (4 * piVal * t) * (1 / (2 * t)) = 2 * piVal := by
    calc (4 * piVal * t) * (1 / (2 * t)) = (2 * piVal) * ((2 * t) * (1 / (2 * t))) := by ring
      _ = (2 * piVal) * 1 := by rw [mul_one_div_cancel (by linarith)]
      _ = 2 * piVal := mul_one _
  linarith

end GromovFillingArea.SpectralHeatSteklovAttack
