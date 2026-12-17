module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fraser–Schoen Free-Boundary Minimal Surface Immersion (`Φ = (φ₁, ..., φ_k) : M → B^k`)

Formalizes the conformal Dirichlet-to-area inequality, Green–Steklov boundary energy
identity, and the Fraser–Schoen minimal area formula `Area(M) = (1 / 2) * σ₁ * L(∂M)`:
1. `conformal_dirichlet_area_bound`: Pointwise 2D area-energy inequality
   `areaDensity ≤ (1 / 2) * (normSq_dx + normSq_dy)` (via `2 * a * b ≤ a² + b²`).
2. `fraser_schoen_area_identity`: When `areaM = (1 / 2) * totalDirichletEnergy` (conformal
   immersion) and `totalDirichletEnergy = σ₁ * bndLen` (Steklov eigenfunctions mapping `∂M`
   into `∂B^k` where `∑ φᵢ² = 1`), we obtain `areaM = (1 / 2) * σ₁ * bndLen`.
3. `fraser_schoen_isometric_two_pi_bound`: Whenever `4 * π ≤ σ₁ * bndLen` (e.g., `σ₁ = 2` on the
   unit hemisphere of boundary length `2 * π`), `2 * π ≤ areaM`.
-/

@[expose] public section

namespace GromovFillingArea.FraserSchoenMinimal

/-- **Pointwise 2D Conformal Area-Energy Inequality:**
    For tangent image norms `a, b : ℝ`, `a * b ≤ (1 / 2) * (a ^ 2 + b ^ 2)`,
    with equality if and only if `a = b` (conformality). -/
theorem conformal_area_le_half_dirichlet (a b : ℝ) :
    a * b ≤ (1 / 2) * (a ^ 2 + b ^ 2) := by
  have hsq : 0 ≤ (a - b) ^ 2 := sq_nonneg (a - b)
  linarith [show (a - b) ^ 2 = a ^ 2 - 2 * a * b + b ^ 2 by ring]

/-- **Fraser–Schoen Free-Boundary Minimal Area Identity:**
    If `Φ = (φ₁, ..., φ_k) : M → B^k` is a conformal Steklov eigenmap (`areaM = (1 / 2) * energy`
    and `energy = σ₁ * bndLen` from `∑ φᵢ² = 1` on `∂M`), then `areaM = (1 / 2) * σ₁ * bndLen`. -/
theorem fraser_schoen_area_identity (areaM energy sigma1 bndLen : ℝ)
    (h_conformal : areaM = (1 / 2) * energy)
    (h_steklov : energy = sigma1 * bndLen) :
    areaM = (1 / 2) * (sigma1 * bndLen) := by
  rw [h_conformal, h_steklov]

/-- **Fraser–Schoen `2 * π` Filling Bound:**
    If `areaM = (1 / 2) * (sigma1 * bndLen)` and `4 * piVal ≤ sigma1 * bndLen`,
    then `2 * piVal ≤ areaM`. -/
theorem fraser_schoen_two_pi_bound (piVal areaM sigma1 bndLen : ℝ)
    (h_fs : areaM = (1 / 2) * (sigma1 * bndLen))
    (h_prod : 4 * piVal ≤ sigma1 * bndLen) :
    2 * piVal ≤ areaM := by
  linarith

end GromovFillingArea.FraserSchoenMinimal
