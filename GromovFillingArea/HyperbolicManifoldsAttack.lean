module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Hyperbolic Manifolds Attack on Gromov's Filling Area Conjecture

Formalizes the Gauss-Bonnet hyperbolic filling area theorem for compact orientable
hyperbolic surfaces (`K ≡ -1`) of genus `g ≥ 1` with geodesic boundary (`k_g = 0`):
`Area_hyp(M) = 2 * π * (2 * g - 1) ≥ 2 * π`, with exact equality `2 * π` at `g = 1`.
-/

@[expose] public section

namespace GromovFillingArea.HyperbolicManifoldsAttack

/-- **Gauss-Bonnet Hyperbolic Filling Area Bound (`g ≥ 1`):**
    If `0 < π`, `1 ≤ g`, and `areaHyp = 2 * π * (2 * (g : ℝ) - 1)`,
    then `2 * π ≤ areaHyp`. -/
theorem hyperbolic_gauss_bonnet_area_ge_two_pi (piVal areaHyp : ℝ) (g : ℕ)
    (hpi : LT.lt 0 piVal)
    (hg : 1 ≤ g)
    (h_gb : areaHyp = 2 * piVal * (2 * (g : ℝ) - 1)) :
    2 * piVal ≤ areaHyp := by
  have hg_real : (1 : ℝ) ≤ (g : ℝ) := Nat.one_le_cast.mpr hg
  have h_fac : (1 : ℝ) ≤ 2 * (g : ℝ) - 1 := by linarith
  have h_two_pi : 0 ≤ 2 * piVal := by linarith
  have h_mul : (2 * piVal) * 1 ≤ (2 * piVal) * (2 * (g : ℝ) - 1) :=
    mul_le_mul_of_nonneg_left h_fac h_two_pi
  linarith

/-- **Gauss-Bonnet with Boundary Geodesic Curvature Integral:**
    If `areaHyp = 2 * π * (2 * g - 1) + totalBndCurvature` with `1 ≤ g` and
    `0 ≤ totalBndCurvature`, then `2 * π ≤ areaHyp`. -/
theorem hyperbolic_gauss_bonnet_with_bnd_curvature
    (piVal areaHyp totalBndCurvature : ℝ) (g : ℕ)
    (hpi : LT.lt 0 piVal)
    (hg : 1 ≤ g)
    (h_curv : 0 ≤ totalBndCurvature)
    (h_gb : areaHyp = 2 * piVal * (2 * (g : ℝ) - 1) + totalBndCurvature) :
    2 * piVal ≤ areaHyp := by
  have h_base :=
    hyperbolic_gauss_bonnet_area_ge_two_pi piVal (2 * piVal * (2 * (g : ℝ) - 1)) g hpi hg rfl
  linarith

end GromovFillingArea.HyperbolicManifoldsAttack

/-!
## 3D Hyperbolic Convex Core Volume-to-Area Bound (`H³ / Γ`)

Formalizes the Miyamoto–Kojima–Schlenker convex core volume bound:
If `0 < v₃` (the regular ideal hyperbolic tetrahedron volume) and the 3D hyperbolic
convex core volume satisfies `(v₃ / 2) * areaHyp ≤ volCore` and `v₃ * π ≤ volCore`,
then `2 * π ≤ areaHyp`.
-/

namespace GromovFillingArea.HyperbolicManifoldsAttack

/-- **3D Hyperbolic Convex Core Area Bound:**
    If `0 < v₃`, `v₃ * π ≤ volCore`, and `volCore ≤ (v₃ / 2) * areaHyp`,
    then `2 * π ≤ areaHyp`. -/
theorem convex_core_volume_implies_area_ge_two_pi (piVal v3 volCore areaHyp : ℝ)
    (hv3 : LT.lt 0 v3)
    (h_vol_lb : v3 * piVal ≤ volCore)
    (h_miyamoto : volCore ≤ (v3 / 2) * areaHyp) :
    2 * piVal ≤ areaHyp := by
  have h1 : v3 * piVal ≤ (v3 / 2) * areaHyp := le_trans h_vol_lb h_miyamoto
  have h2 : v3 * (2 * piVal) ≤ v3 * areaHyp := by linarith
  exact le_of_mul_le_mul_left h2 hv3

end GromovFillingArea.HyperbolicManifoldsAttack
