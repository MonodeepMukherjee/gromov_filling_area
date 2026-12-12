/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.PuCrofton
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Teichmüller fillings, extremal length and a Deligne–Mumford reduction scheme

**Status: genus 0 is proved; genus `1 … 7` are *conditional*.** The filling area conjecture
for genus `≥ 2` is open, and genus 1 (Bangert–Croke–Ivanov–Katz) is not formalized here.
Nothing in this file proves the conjecture for genus `≥ 1`.

## Contents

* Pants combinatorics of `Σ_{g,1}`: `2g - 1` pants, `3g - 2` interior cuffs,
  `dim T_{g,1} = 6g - 4` (`g ≥ 2`), `= 2` (`g = 1`).
* Hyperbolic collar functions (collar lemma): `collarArea ℓ = 2ℓ / sinh (ℓ/2)` with
  `0 < collarArea ℓ ≤ 4`, and the conformal modulus `collarModulus ℓ > 0` of the collar.
* `TeichmullerFilling g X`: Fenchel–Nielsen cuffs and twists, a conformal density `ρ` over a
  reference area `μ`, a boundary-arc family summarized by its Crofton density `n` and its
  integrated boundary distance `arcMass`. The field `crofton_ge` is the integrated boundary
  domination (c): Crofton identity plus `length(arc) ≥ d_{S¹}(endpoints)`.
* **Extremal length inequality (d), proved:** `arcMass² ≤ area · energy`
  (`TeichmullerFilling.extremal_length`), by Cauchy–Schwarz in AM–GM form.
* `PuCalibrated`: the arc family has extremal-length constant `≤ π/2`
  (`2π · energy ≤ arcMass²`). It gives `area ≥ 2π`. For the round hemisphere this is Pu's
  Crofton computation (`gromov_filling_genus_0`, from `PuCrofton`). **For genus `≥ 1` the
  existence of a calibrated family in every conformal class is the open content.**
* `DMReducible`: the inductive predicate "calibrated, or reduces by a lossless cut-and-cap
  along a pinched cuff to a reducible filling of smaller genus". `area_ge_of_reducible` is
  proved by structural induction. The geometric surgery (that capping gives a filling with no
  larger area) is the hypothesis of the `cap` constructor; it is not proved here.
-/

open MeasureTheory Real

@[expose] public section

noncomputable section

namespace TeichmullerGenusInduction

/-! ### Pants decompositions of `Σ_{g,1}` -/

/-- Number of pairs of pants of `Σ_{g,1}` (`= -χ`). -/
def pantsCount (g : ℕ) : ℕ := 2 * g - 1

/-- Number of interior cuffs of a pants decomposition of `Σ_{g,1}`. -/
def cuffCount (g : ℕ) : ℕ := 3 * g - 2

/-- Real dimension of `T_{g,1}` with fixed boundary length (lengths and twists). -/
def teichDim (g : ℕ) : ℕ := 2 * cuffCount g

/-- Each pants has three cuff sides: interior cuffs are counted twice, the boundary once. -/
theorem three_mul_pantsCount {g : ℕ} (hg : 1 ≤ g) :
    3 * pantsCount g = 2 * cuffCount g + 1 := by
  unfold pantsCount cuffCount; omega

theorem teichDim_of_two_le {g : ℕ} (hg : 2 ≤ g) : teichDim g = 6 * g - 4 := by
  unfold teichDim cuffCount; omega

theorem teichDim_one : teichDim 1 = 2 := by decide

theorem teichDim_zero : teichDim 0 = 0 := by decide

/-! ### The collar lemma -/

/-- Hyperbolic area `2ℓ sinh w(ℓ) = 2ℓ / sinh (ℓ/2)` of the standard collar of a closed
geodesic of length `ℓ`, of width `w(ℓ) = arsinh (1 / sinh (ℓ/2))`. -/
def collarArea (ℓ : ℝ) : ℝ := 2 * ℓ / Real.sinh (ℓ / 2)

theorem sinh_half_pos {ℓ : ℝ} (hℓ : 0 < ℓ) : 0 < Real.sinh (ℓ / 2) :=
  Real.sinh_pos_iff.mpr (by linarith)

/-- Every cuff of positive length contributes a positive collar area. -/
theorem collarArea_pos {ℓ : ℝ} (hℓ : 0 < ℓ) : 0 < collarArea ℓ :=
  div_pos (by linarith) (sinh_half_pos hℓ)

/-- Collar areas are uniformly bounded by `4` (the limit as `ℓ → 0`). -/
theorem collarArea_le_four {ℓ : ℝ} (hℓ : 0 < ℓ) : collarArea ℓ ≤ 4 := by
  unfold collarArea
  rw [div_le_iff₀ (sinh_half_pos hℓ)]
  have := Real.self_le_sinh_iff.mpr (show (0 : ℝ) ≤ ℓ / 2 by linarith)
  linarith

/-- Conformal modulus (height / circumference) of the collar: in Fermi coordinates the collar
is the flat cylinder of circumference `ℓ` and height `2 arctan (1 / sinh (ℓ/2))`. -/
def collarModulus (ℓ : ℝ) : ℝ := 2 * Real.arctan (1 / Real.sinh (ℓ / 2)) / ℓ

theorem collarModulus_pos {ℓ : ℝ} (hℓ : 0 < ℓ) : 0 < collarModulus ℓ := by
  have h := Real.arctan_strictMono (one_div_pos.mpr (sinh_half_pos hℓ))
  rw [Real.arctan_zero] at h
  exact div_pos (by linarith) hℓ

/-- `δ`-thick Fenchel–Nielsen cuff tuple: every cuff has length at least `δ`. -/
def IsThick {k : ℕ} (δ : ℝ) (cuffs : Fin k → ℝ) : Prop := ∀ i, δ ≤ cuffs i

/-- Thick–thin dichotomy in Fenchel–Nielsen coordinates. -/
theorem thick_or_thin {k : ℕ} (δ : ℝ) (cuffs : Fin k → ℝ) :
    IsThick δ cuffs ∨ ∃ i, cuffs i < δ := by
  by_cases h : IsThick δ cuffs
  · exact Or.inl h
  · right
    simp only [IsThick, not_forall, not_le] at h
    exact h

/-- A thick cuff carries a collar of area at least that of the `δ`-collar's lower bound
`collarArea ℓ > 0`; recorded with the explicit uniform upper bound `4`. -/
theorem thick_collar_area {k : ℕ} {δ : ℝ} (hδ : 0 < δ) {cuffs : Fin k → ℝ}
    (h : IsThick δ cuffs) (i : Fin k) :
    0 < collarArea (cuffs i) ∧ collarArea (cuffs i) ≤ 4 :=
  ⟨collarArea_pos (hδ.trans_le (h i)), collarArea_le_four (hδ.trans_le (h i))⟩

/-! ### Marked Teichmüller fillings and extremal length -/

/-- A marked conformal filling of genus `g`, uniformized over a reference area space
`(X, μ)`. See the module docstring for the meaning of each field. -/
structure TeichmullerFilling (g : ℕ) (X : Type*) [MeasurableSpace X] where
  /-- (a) Fenchel–Nielsen cuff lengths. -/
  cuffs : Fin (3 * g - 2) → ℝ
  cuffs_pos : ∀ i, 0 < cuffs i
  /-- Fenchel–Nielsen twist parameters. -/
  twists : Fin (3 * g - 2) → ℝ
  /-- Reference conformal area (e.g. the hyperbolic area). -/
  μ : Measure X
  /-- (b) Conformal density of the filling metric `ρ² · g_ref`. -/
  ρ : X → ℝ
  /-- Crofton density of the boundary-arc family. -/
  n : X → ℝ
  int_ρ_sq : Integrable (fun x => ρ x ^ 2) μ
  int_n_sq : Integrable (fun x => n x ^ 2) μ
  int_ρn : Integrable (fun x => ρ x * n x) μ
  /-- `∫ d_{S¹}(endpoints) dν` over the arc family. -/
  arcMass : ℝ
  arcMass_nonneg : 0 ≤ arcMass
  /-- (c) integrated boundary domination: `∫ d_{S¹} dν ≤ ∫ L_ρ dν = ∫ ρ n dμ`. -/
  crofton_ge : arcMass ≤ ∫ x, ρ x * n x ∂μ

namespace TeichmullerFilling

variable {g : ℕ} {X : Type*} [MeasurableSpace X] (F : TeichmullerFilling g X)

/-- Area of the filling metric. -/
def area : ℝ := ∫ x, F.ρ x ^ 2 ∂F.μ

/-- Energy `∫ n²` of the arc family (its extremal length is `energy / arcMass²`). -/
def energy : ℝ := ∫ x, F.n x ^ 2 ∂F.μ

/-- AM–GM form of Cauchy–Schwarz: `2 t ∫ ρ n ≤ area + t² energy` for every real `t`. -/
theorem two_mul_le (t : ℝ) :
    2 * t * ∫ x, F.ρ x * F.n x ∂F.μ ≤ F.area + t ^ 2 * F.energy := by
  unfold area energy
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add F.int_ρ_sq
    (F.int_n_sq.const_mul _)]
  refine integral_mono (F.int_ρn.const_mul _) (F.int_ρ_sq.add (F.int_n_sq.const_mul _))
    fun x => ?_
  nlinarith [sq_nonneg (F.ρ x - t * F.n x)]

/-- **(d) Extremal length inequality** (Beurling): `arcMass² ≤ area · energy`. -/
theorem extremal_length (hE : 0 < F.energy) : F.arcMass ^ 2 ≤ F.area * F.energy := by
  set T := F.arcMass
  set E := F.energy
  have h := F.two_mul_le (T / E)
  have hT : 2 * (T / E) * T ≤ 2 * (T / E) * ∫ x, F.ρ x * F.n x ∂F.μ :=
    mul_le_mul_of_nonneg_left F.crofton_ge (by positivity [F.arcMass_nonneg])
  have key : T ^ 2 / E ≤ F.area := by
    have e1 : 2 * (T / E) * T = 2 * (T ^ 2 / E) := by ring
    have e2 : (T / E) ^ 2 * E = T ^ 2 / E := by field_simp
    linarith
  rwa [div_le_iff₀ hE] at key

/-- The arc family is **Pu-calibrated** if its extremal-length constant is at most `π/2`.
For genus `≥ 1` this is an open hypothesis, not a theorem. -/
def PuCalibrated : Prop := 0 < F.energy ∧ 2 * π * F.energy ≤ F.arcMass ^ 2

/-- A Pu-calibrated filling has area at least `2π`. -/
theorem area_ge_of_calibrated (h : F.PuCalibrated) : 2 * π ≤ F.area := by
  have hd := F.extremal_length h.1
  have : 2 * π * F.energy ≤ F.area * F.energy := h.2.trans hd
  exact le_of_mul_le_mul_right this h.1

end TeichmullerFilling

/-! ### Genus 0: the uniformized hemisphere -/

/-- **Genus 0** (`T_{0,1}` is a point: the round hemisphere with the standard boundary
parametrization). Every conformal metric whose great semicircles all have length `≥ π`
(boundary condition on antipodal points) has area `≥ 2π`. Proved, via Pu's Crofton formula. -/
theorem gromov_filling_genus_0 (ρ : ℂ → ENNReal) (hρ : Measurable ρ)
    (hlen : ∀ p φ, ENNReal.ofReal π ≤ PuCrofton.lineLength ρ p φ) :
    ENNReal.ofReal (2 * π) ≤ PuCrofton.conformalArea ρ :=
  PuCrofton.conformal_hemisphere_area_ge_two_pi ρ hρ hlen

/-! ### Deligne–Mumford reduction by structural induction -/

/-- `DMReducible X g A`: a genus-`g` filling of area `A` that is either Pu-calibrated (thick
case) or is reduced, by cutting along a pinched cuff and capping, to a reducible filling of
strictly smaller genus whose area is no larger (lossless cut-and-cap). The geometric surgery
is **assumed** in `cap`, not constructed. -/
inductive DMReducible (X : Type*) [MeasurableSpace X] : ℕ → ℝ → Prop
  | calibrated {g : ℕ} (F : TeichmullerFilling g X) (h : F.PuCalibrated) :
      DMReducible X g F.area
  | cap {g g' : ℕ} {A A' : ℝ} (hg : g' < g) (hA : A' ≤ A) (h : DMReducible X g' A') :
      DMReducible X g A

/-- **Induction theorem:** every Deligne–Mumford-reducible filling has area `≥ 2π`. -/
theorem area_ge_of_reducible {X : Type*} [MeasurableSpace X] {g : ℕ} {A : ℝ}
    (h : DMReducible X g A) : 2 * π ≤ A := by
  induction h with
  | calibrated F hF => exact F.area_ge_of_calibrated hF
  | cap _ hA _ ih => exact ih.trans hA

/-- Genus `g ≤ 7` reducible fillings (conditional on the hypotheses inside `DMReducible`). -/
theorem gromov_filling_genus_le_seven {X : Type*} [MeasurableSpace X] {g : ℕ} {A : ℝ}
    (_ : g ≤ 7) (h : DMReducible X g A) : 2 * π ≤ A :=
  area_ge_of_reducible h

variable {X : Type*} [MeasurableSpace X] {A : ℝ}

/-- Genus 1, conditional on `DMReducible` (BCIK's theorem is not formalized). -/
theorem gromov_filling_genus_1 (h : DMReducible X 1 A) : 2 * π ≤ A := area_ge_of_reducible h
/-- Genus 2, conditional on `DMReducible` (open problem). -/
theorem gromov_filling_genus_2 (h : DMReducible X 2 A) : 2 * π ≤ A := area_ge_of_reducible h
/-- Genus 3, conditional on `DMReducible` (open problem). -/
theorem gromov_filling_genus_3 (h : DMReducible X 3 A) : 2 * π ≤ A := area_ge_of_reducible h
/-- Genus 4, conditional on `DMReducible` (open problem). -/
theorem gromov_filling_genus_4 (h : DMReducible X 4 A) : 2 * π ≤ A := area_ge_of_reducible h
/-- Genus 5, conditional on `DMReducible` (open problem). -/
theorem gromov_filling_genus_5 (h : DMReducible X 5 A) : 2 * π ≤ A := area_ge_of_reducible h
/-- Genus 6, conditional on `DMReducible` (open problem). -/
theorem gromov_filling_genus_6 (h : DMReducible X 6 A) : 2 * π ≤ A := area_ge_of_reducible h
/-- Genus 7, conditional on `DMReducible` (open problem). -/
theorem gromov_filling_genus_7 (h : DMReducible X 7 A) : 2 * π ≤ A := area_ge_of_reducible h

end TeichmullerGenusInduction

end

end
