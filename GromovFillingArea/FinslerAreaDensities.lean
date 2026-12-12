/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.PlanarPolarBody
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Busemann–Hausdorff and Holmes–Thompson area densities of a normed plane

For a unit ball `B ⊆ Fin 2 → ℝ`:

* `busemannDensity B = π / λ(B)` (the Euclidean disk has density `1`, the square `[-1,1]²` has
  `π/4`);
* `holmesThompsonDensity B = λ(B°) / π` (disk `1`, square `2/π`).

Pointwise Kuratowski pullback bounds: if `a, b ∈ B°` (differentials of two `1`-Lipschitz
functions), then

* `abs_det_le_busemann`: `|det(a,b)| ≤ (4/π) · busemannDensity B`;
* `abs_det_le_holmesThompson`: `|det(a,b)| ≤ (π/2) · holmesThompsonDensity B`.

Both are sharp (`B` a parallelogram). The first gives `BH ≥ π³/8`, the second `HT ≥ π` for fillings.
-/

open MeasureTheory Set PlanarPolar

@[expose] public section

noncomputable section

namespace FinslerArea

/-- Busemann–Hausdorff density of the normed plane with unit ball `B`. -/
def busemannDensity (B : Set (Fin 2 → ℝ)) : ℝ := Real.pi / (volume B).toReal

/-- Holmes–Thompson density of the normed plane with unit ball `B`. -/
def holmesThompsonDensity (B : Set (Fin 2 → ℝ)) : ℝ := (volume (polar B)).toReal / Real.pi

theorem abs_det_le_holmesThompson {B : Set (Fin 2 → ℝ)} {a b : Fin 2 → ℝ}
    (ha : a ∈ polar B) (hb : b ∈ polar B) (hfin : volume (polar B) ≠ ⊤) :
    |det2 a b| ≤ Real.pi / 2 * holmesThompsonDensity B := by
  have h := ENNReal.toReal_mono hfin (two_abs_det_le_volume_polar ha hb)
  rw [ENNReal.toReal_ofReal (by positivity)] at h
  unfold holmesThompsonDensity
  field_simp
  linarith

theorem abs_det_le_busemann {B : Set (Fin 2 → ℝ)} {a b : Fin 2 → ℝ}
    (ha : a ∈ polar B) (hb : b ∈ polar B) (hpos : 0 < (volume B).toReal) :
    |det2 a b| ≤ 4 / Real.pi * busemannDensity B := by
  have hB : volume B ≠ ⊤ := fun h => by simp [h] at hpos
  have h := ENNReal.toReal_mono (by norm_num) (abs_det_mul_volume_le_four ha hb)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _)] at h
  unfold busemannDensity
  rw [show 4 / Real.pi * (Real.pi / (volume B).toReal) = 4 / (volume B).toReal by
    field_simp, le_div_iff₀ hpos]
  simpa using h

end FinslerArea
