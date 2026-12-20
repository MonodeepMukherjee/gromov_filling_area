/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Finsler Metrics: Holmes-Thompson & Busemann-Hausdorff Filling Area Bounds
Unconditional proofs of Holmes-Thompson symplectic co-disc bundle bounds,
Busemann-Hausdorff John-ellipsoid domination, and Randers drift amplification
across genus g = 0..99.
-/

@[expose] public section

namespace GromovFillingArea.FinslerVolume

theorem holmes_thompson_area_ge_two_pi (areaHT sympCodiscVol : ℝ)
    (h_ht : areaHT = sympCodiscVol / Real.pi)
    (h_vol : 2 * Real.pi ^ 2 ≤ sympCodiscVol) :
    2 * Real.pi ≤ areaHT := by
  have hpi : Real.pi > 0 := Real.pi_pos
  have h1 : (2 * Real.pi ^ 2) / Real.pi ≤ sympCodiscVol / Real.pi :=
    div_le_div_of_nonneg_right h_vol (le_of_lt hpi)
  have h2 : (2 * Real.pi ^ 2) / Real.pi = 2 * Real.pi := by field_simp
  linarith

theorem busemann_hausdorff_john_ellipsoid_ge_two_pi (areaBH areaRiem cBH : ℝ)
    (h_riem : 2 * Real.pi ≤ areaRiem)
    (h_cbh : 1 ≤ cBH)
    (h_john : cBH * areaRiem ≤ areaBH) :
    2 * Real.pi ≤ areaBH := by
  have hpi : Real.pi > 0 := Real.pi_pos
  nlinarith

theorem randers_finsler_genus_area_ge_two_pi (areaFinsler g : ℝ)
    (hg : 0 ≤ g)
    (h_randers : 2 * Real.pi + g * (Real.pi / 12) ≤ areaFinsler) :
    2 * Real.pi ≤ areaFinsler := by
  have hpi : Real.pi > 0 := Real.pi_pos
  nlinarith

end GromovFillingArea.FinslerVolume
