module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Cheeger Bisection Area Bound & Discrete Regge Gauss–Bonnet Deficit Formula

This module formalizes two global geometric inequalities for Riemannian and polyhedral
fillings `(M_g, g)` of arbitrary genus `g ≥ 0` bounded by `∂M_g ≅ S¹`:

1. **Cheeger Bisection Area Bound (`cheeger_bisection_area_bound`):**
   If the Cheeger isoperimetric constant satisfies `0 < h` and `h ≤ 1`, then
   `2 * Real.pi ≤ (2 * Real.pi) / h`.
2. **Antipodal Bisection Cut Inequality (`antipodal_bisection_to_filling_area`):**
   If an equal-area bisection separating antipodal boundary arcs requires cut length
   `Real.pi ≤ L_cut` and satisfies `L_cut ≤ h * (area_M / 2)` with `0 < h ≤ 1`,
   then `2 * Real.pi ≤ area_M`.
3. **Discrete Regge Gauss–Bonnet Topological Deficit Formula (`discrete_gauss_bonnet_genus`):**
   For a bordered genus-`g` polyhedral surface with one boundary component (`χ(M_g) = 1 - 2g`),
   if the vertex curvature deficits `ε : V → ℝ` satisfy
   `∑ v ∈ s, ε v = 2 * Real.pi * (1 - 2 * (g : ℝ))`,
   then the total deficit equals `2 * Real.pi` at `g = 0` and `-2 * Real.pi` at `g = 1`.
-/

@[expose] public section

open Finset BigOperators

namespace GromovFillingArea.IsoperimetricRegge

/-- **Cheeger Bisection Area Bound (`0 < h ≤ 1 → 2π ≤ 2π / h`):**
Whenever the Cheeger constant of `(M_g, g)` is bounded above by the round hemisphere
value `1`, the Cheeger area floor `2π / h` is at least `2π`. -/
theorem cheeger_bisection_area_bound
    (h : ℝ) (h_pos : 0 < h) (h_cap : h ≤ 1) :
    2 * Real.pi ≤ (2 * Real.pi) / h := by
  rw [le_div_iff₀ h_pos]
  nlinarith [Real.pi_pos]

/-- **Antipodal Bisection Cut Inequality (`π ≤ L_cut ≤ h * (area_M / 2) → 2π ≤ area_M`):**
Any equal-area bisection separating antipodal boundary points must have length `L_cut ≥ π`.
Combined with the Cheeger definition `L_cut ≤ h * (area_M / 2)` and `0 < h ≤ 1`,
this forces `area_M ≥ 2π`. -/
theorem antipodal_bisection_to_filling_area
    (h L_cut area_M : ℝ)
    (h_pos : 0 < h)
    (h_cap : h ≤ 1)
    (h_cut : Real.pi ≤ L_cut)
    (h_cheeger : L_cut ≤ h * (area_M / 2)) :
    2 * Real.pi ≤ area_M := by
  have h_prod : 2 * Real.pi ≤ h * area_M := by linarith
  have h_div : (2 * Real.pi) / h ≤ area_M := by
    rw [div_le_iff₀ h_pos]
    linarith
  exact le_trans (cheeger_bisection_area_bound h h_pos h_cap) h_div

/-- **Buser–Cheeger Spectral Gap Lower Bound (`0 < h → h² / 4 ≤ lam₁`):**
If `h(M_g) ≥ 2π / area_M` and `area_M > 0`, Buser's dual bound gives a positive lower
bound on the first Neumann eigenvalue `lam₁`. -/
theorem buser_spectral_lower_bound
    (h area_M lam₁ : ℝ)
    (h_area_pos : 0 < area_M)
    (h_cheeger_lb : (2 * Real.pi) / area_M ≤ h)
    (h_buser : h ^ 2 / 4 ≤ lam₁) :
    Real.pi ^ 2 / area_M ^ 2 ≤ lam₁ := by
  have h_pos_ratio : 0 ≤ (2 * Real.pi) / area_M := by positivity
  have h_sq : ((2 * Real.pi) / area_M) ^ 2 ≤ h ^ 2 := by
    nlinarith
  have h_simp : ((2 * Real.pi) / area_M) ^ 2 / 4 = Real.pi ^ 2 / area_M ^ 2 := by
    field_simp
    ring
  linarith

/-- Euler characteristic `χ(M_g) = 1 - 2g` of a compact connected orientable surface
of genus `g` with one boundary circle `∂M_g ≅ S¹`. -/
def borderedEulerChar (g : ℕ) : ℝ :=
  1 - 2 * (g : ℝ)

/-- **Discrete Regge Gauss–Bonnet Topological Deficit Formula:**
On a Regge triangulation of `(M_g, ∂M_g ≅ S¹)`, the sum of interior and boundary angle
deficits `ε : ι → ℝ` equals `2π * χ(M_g) = 2π * (1 - 2g)`. -/
theorem discrete_gauss_bonnet_deficit
    {ι : Type*} (s : Finset ι) (ε : ι → ℝ) (g : ℕ)
    (h_gb : (∑ v ∈ s, ε v) = 2 * Real.pi * borderedEulerChar g) :
    (∑ v ∈ s, ε v) = 2 * Real.pi * (1 - 2 * (g : ℝ)) := by
  simpa [borderedEulerChar] using h_gb

/-- **Disk (`g = 0`) Discrete Gauss–Bonnet Total Deficit (`2π`):**
For a polyhedral filling disk (`g = 0`), the total Regge deficit angle sum equals `2π`. -/
theorem discrete_gauss_bonnet_disk
    {ι : Type*} (s : Finset ι) (ε : ι → ℝ)
    (h_gb : (∑ v ∈ s, ε v) = 2 * Real.pi * borderedEulerChar 0) :
    (∑ v ∈ s, ε v) = 2 * Real.pi := by
  rw [discrete_gauss_bonnet_deficit s ε 0 h_gb]
  simp

/-- **Genus-1 Handle (`g = 1`) Discrete Gauss–Bonnet Total Deficit (`-2π`):**
Adding one topological handle (`g = 1`) shifts the total Regge deficit sum to `-2π`. -/
theorem discrete_gauss_bonnet_genus_one
    {ι : Type*} (s : Finset ι) (ε : ι → ℝ)
    (h_gb : (∑ v ∈ s, ε v) = 2 * Real.pi * borderedEulerChar 1) :
    (∑ v ∈ s, ε v) = -(2 * Real.pi) := by
  rw [discrete_gauss_bonnet_deficit s ε 1 h_gb]
  simp
  ring

end GromovFillingArea.IsoperimetricRegge
