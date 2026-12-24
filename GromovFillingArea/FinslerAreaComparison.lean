/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.FinslerPLFilling
public import GromovFillingArea.PlanarSantalo
public import GromovFillingArea.RandersBusemannCollapse

/-!
# Which Finsler areas can go below Holmes–Thompson?

For a reversible norm with unit ball `B` compare three area densities:

* Busemann–Hausdorff `π / λ(B)`,
* Holmes–Thompson `λ(B°) / π`,
* Gromov's mass `1 / sup {|v ∧ w| : v, w ∈ B}` (`gromovMassDensity`).

Results:

* `holmesThompsonDensity_le_busemannDensity`: **Busemann is never below Holmes–Thompson.** This is
  the Blaschke–Santaló inequality. So a cross-polytope, or any other symmetric unit ball, cannot
  give a Busemann counterexample where the Holmes–Thompson bound holds.
* `holmesThompsonDensity_le_gromovMassDensity`: Gromov's mass is at least `π/4` times
  Holmes–Thompson, and the `ℓ¹` ball attains this (`gromovMassDensity_l1Ball` and
  `holmesThompsonDensity_l1Ball`).
* `busemannArea_ge`, `massArea_ge`: a piecewise linear reversible Finsler filling of the circle of
  length `2π`, **of any genus**, has Busemann area at least `3π/2` and Gromov mass at least
  `3π²/8`.
-/

open MeasureTheory Set PlanarPolar FinslerArea

@[expose] public section

noncomputable section

namespace FinslerAreaComparison

/-! ### Busemann–Hausdorff against Holmes–Thompson -/

/-- **Busemann area is at least Holmes–Thompson area** for every reversible norm. -/
theorem holmesThompsonDensity_le_busemannDensity {B : Set (Fin 2 → ℝ)}
    (hB : 0 < (volume B).toReal) : holmesThompsonDensity B ≤ busemannDensity B := by
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (PlanarSantalo.santalo B)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h
  rw [holmesThompsonDensity, busemannDensity, div_le_div_iff₀ Real.pi_pos hB]
  linarith

/-- The unit disk is its own polar up to measure zero: Blaschke–Santaló is sharp. -/
theorem santalo_disk :
    volume {v : Fin 2 → ℝ | v 0 ^ 2 + v 1 ^ 2 ≤ 1 ^ 2} *
      volume (polar {v : Fin 2 → ℝ | v 0 ^ 2 + v 1 ^ 2 ≤ 1 ^ 2}) =
        ENNReal.ofReal (Real.pi ^ 2) := by
  refine le_antisymm (PlanarSantalo.santalo _) ?_
  have hsub : {v : Fin 2 → ℝ | v 0 ^ 2 + v 1 ^ 2 ≤ 1 ^ 2} ⊆
      polar {v : Fin 2 → ℝ | v 0 ^ 2 + v 1 ^ 2 ≤ 1 ^ 2} := fun v hv u hu => by
    have hv' : v 0 ^ 2 + v 1 ^ 2 ≤ 1 ^ 2 := hv
    have hu' : u 0 ^ 2 + u 1 ^ 2 ≤ 1 ^ 2 := hu
    rw [dot, abs_le]
    constructor <;> nlinarith [sq_nonneg (u 0 - v 0), sq_nonneg (u 1 - v 1),
      sq_nonneg (u 0 + v 0), sq_nonneg (u 1 + v 1)]
  calc ENNReal.ofReal (Real.pi ^ 2) =
      volume {v : Fin 2 → ℝ | v 0 ^ 2 + v 1 ^ 2 ≤ 1 ^ 2} *
        volume {v : Fin 2 → ℝ | v 0 ^ 2 + v 1 ^ 2 ≤ 1 ^ 2} := by
        rw [RandersCollapse.volume_disk zero_le_one, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring
    _ ≤ _ := by gcongr

/-! ### Gromov's mass -/

/-- The areas `|v ∧ w|` of the parallelograms spanned by two vectors of `B`. -/
def wedges (B : Set (Fin 2 → ℝ)) : Set ℝ := {r | ∃ v ∈ B, ∃ w ∈ B, r = |det2 v w|}

/-- Density of Gromov's mass for the norm with unit ball `B`: a parallelogram spanned by `v, w`
costs `‖v‖ ‖w‖`, and an area is charged at the best rate. -/
def gromovMassDensity (B : Set (Fin 2 → ℝ)) : ℝ := (sSup (wedges B))⁻¹

theorem wedge_mul_volume_polar_le {B : Set (Fin 2 → ℝ)} {v w : Fin 2 → ℝ} (hv : v ∈ B)
    (hw : w ∈ B) : |det2 v w| * (volume (polar B)).toReal ≤ 4 := by
  have hBB : B ⊆ polar (polar B) := fun v hv w hw => by
    rw [PlanarSantalo.dot_comm]
    exact hw v hv
  have h := ENNReal.toReal_mono (by norm_num) (abs_det_mul_volume_le_four (hBB hv) (hBB hw))
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _), ENNReal.toReal_ofNat] at h

/-- **Gromov's mass is at least `π/4` times Holmes–Thompson.** `hB` says that the vectors of `B`
span the plane. -/
theorem holmesThompsonDensity_le_gromovMassDensity {B : Set (Fin 2 → ℝ)}
    (hB : ∃ v ∈ B, ∃ w ∈ B, det2 v w ≠ 0) :
    Real.pi / 4 * holmesThompsonDensity B ≤ gromovMassDensity B := by
  obtain ⟨v, hv, w, hw, hvw⟩ := hB
  have hπ := Real.pi_pos
  rcases (ENNReal.toReal_nonneg (a := volume (polar B))).eq_or_lt with h0 | h0
  · rw [holmesThompsonDensity, ← h0, zero_div, mul_zero]
    exact inv_nonneg.2 (Real.sSup_nonneg fun r ⟨_, _, _, _, h⟩ => h ▸ abs_nonneg _)
  have hle : ∀ r ∈ wedges B, r ≤ 4 / (volume (polar B)).toReal := by
    rintro r ⟨a, ha, b, hb, rfl⟩
    exact (le_div_iff₀ h0).2 (wedge_mul_volume_polar_le ha hb)
  have hmem : |det2 v w| ∈ wedges B := ⟨v, hv, w, hw, rfl⟩
  have hpos : 0 < sSup (wedges B) :=
    (abs_pos.2 hvw).trans_le (le_csSup ⟨_, hle⟩ hmem)
  have hs : sSup (wedges B) ≤ 4 / (volume (polar B)).toReal := csSup_le ⟨_, hmem⟩ hle
  rw [gromovMassDensity, holmesThompsonDensity,
    show Real.pi / 4 * ((volume (polar B)).toReal / Real.pi) =
      (4 / (volume (polar B)).toReal)⁻¹ by field_simp]
  exact inv_anti₀ hpos hs

/-! ### The cross-polytope -/

/-- Unit ball of `ℓ¹`, the cross-polytope. -/
def l1Ball : Set (Fin 2 → ℝ) := {v | |v 0| + |v 1| ≤ 1}

theorem l1Ball_eq : l1Ball = pairMap ![1, 1] ![1, -1] ⁻¹' Icc (fun _ => -1) (fun _ => 1) := by
  ext v
  simp only [l1Ball, mem_ofPred_eq, mem_preimage, mem_Icc, Pi.le_def, Fin.forall_fin_two,
    pairMap_apply, dot, Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor
  · intro h
    have h0 := abs_le.1 (le_refl |v 0|)
    have h1 := abs_le.1 (le_refl |v 1|)
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [h0.1, h0.2, h1.1, h1.2]
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    rcases abs_cases (v 0) with ⟨a, -⟩ | ⟨a, -⟩ <;> rcases abs_cases (v 1) with ⟨b, -⟩ | ⟨b, -⟩ <;>
      · rw [a, b]; linarith

theorem volume_l1Ball : volume l1Ball = 2 := by
  have hdet : det2 ![1, 1] ![1, -1] = -2 := by norm_num [det2]
  rw [l1Ball_eq, Measure.addHaar_preimage_linearMap _ (by rw [det_pairMap, hdet]; norm_num),
    det_pairMap, hdet, Real.volume_Icc_pi, Fin.prod_univ_two, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul (by positivity), show (2 : ENNReal) = ENNReal.ofReal 2 by simp]
  congr 1
  norm_num

theorem polar_l1Ball : polar l1Ball = Icc (fun _ => -1) (fun _ => 1) := by
  ext w
  simp only [mem_Icc, Pi.le_def, Fin.forall_fin_two]
  constructor
  · intro h
    have h0 := h ![1, 0] (by simp [l1Ball])
    have h1 := h ![0, 1] (by simp [l1Ball])
    simp only [dot, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, zero_mul, add_zero,
      zero_add, abs_le] at h0 h1
    exact ⟨⟨h0.1, h1.1⟩, h0.2, h1.2⟩
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩ v hv
    have hv' : |v 0| + |v 1| ≤ 1 := hv
    calc |dot v w| ≤ |v 0 * w 0| + |v 1 * w 1| := abs_add_le _ _
      _ = |v 0| * |w 0| + |v 1| * |w 1| := by rw [abs_mul, abs_mul]
      _ ≤ |v 0| * 1 + |v 1| * 1 := by
          gcongr
          · exact abs_le.2 ⟨h1, h3⟩
          · exact abs_le.2 ⟨h2, h4⟩
      _ ≤ 1 := by linarith

theorem busemannDensity_l1Ball : busemannDensity l1Ball = Real.pi / 2 := by
  rw [busemannDensity, volume_l1Ball, ENNReal.toReal_ofNat]

theorem holmesThompsonDensity_l1Ball : holmesThompsonDensity l1Ball = 4 / Real.pi := by
  rw [holmesThompsonDensity, polar_l1Ball, Real.volume_Icc_pi, Fin.prod_univ_two,
    ← ENNReal.ofReal_mul (by norm_num), ENNReal.toReal_ofReal (by norm_num)]
  norm_num

theorem gromovMassDensity_l1Ball : gromovMassDensity l1Ball = 1 := by
  have h : IsGreatest (wedges l1Ball) 1 := by
    refine ⟨⟨![1, 0], by simp [l1Ball], ![0, 1], by simp [l1Ball], by simp [det2]⟩, ?_⟩
    rintro r ⟨v, hv, w, hw, rfl⟩
    have hv' : |v 0| + |v 1| ≤ 1 := hv
    have hw' : |w 0| + |w 1| ≤ 1 := hw
    have p := abs_nonneg (v 0)
    have q := abs_nonneg (v 1)
    have p' := abs_nonneg (w 0)
    have q' := abs_nonneg (w 1)
    calc |det2 v w| ≤ |v 0 * w 1| + |v 1 * w 0| := abs_sub _ _
      _ = |v 0| * |w 1| + |v 1| * |w 0| := by rw [abs_mul, abs_mul]
      _ ≤ 1 := by nlinarith [mul_nonneg p p', mul_nonneg q q']
  rw [gromovMassDensity, h.csSup_eq, inv_one]

/-- For the cross-polytope the Busemann area is **larger** than the Holmes–Thompson area, by the
factor `π²/8 ≈ 1.234`. -/
theorem busemannDensity_l1Ball_eq :
    busemannDensity l1Ball = Real.pi ^ 2 / 8 * holmesThompsonDensity l1Ball := by
  rw [busemannDensity_l1Ball, holmesThompsonDensity_l1Ball]
  field_simp
  norm_num

/-- For the cross-polytope Gromov's mass is `π/4` times the Holmes–Thompson area, the smallest
ratio possible by `holmesThompsonDensity_le_gromovMassDensity`. -/
theorem gromovMassDensity_l1Ball_eq :
    gromovMassDensity l1Ball = Real.pi / 4 * holmesThompsonDensity l1Ball := by
  rw [gromovMassDensity_l1Ball, holmesThompsonDensity_l1Ball]
  field_simp

/-! ### Fillings of the circle, every genus -/

open FinslerPL BoundaryCirculation

variable {M : Type*} [MetricSpace M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {F : OrientedPLFilling M}

/-- Busemann–Hausdorff area of a piecewise linear Finsler filling. -/
def busemannArea (m : PLFinsler F) : ℝ := ∑ f, busemannDensity (m.ball f) / 2

/-- Gromov mass of a piecewise linear Finsler filling. -/
def massArea (m : PLFinsler F) : ℝ := ∑ f, gromovMassDensity (m.ball f) / 2

/-- Every lower bound for the Holmes–Thompson area is one for the Busemann area. -/
theorem htArea_le_busemannArea (m : PLFinsler F) (hB : ∀ f, 0 < (volume (m.ball f)).toReal) :
    m.htArea ≤ busemannArea m :=
  Finset.sum_le_sum fun f _ =>
    div_le_div_of_nonneg_right (holmesThompsonDensity_le_busemannDensity (hB f)) (by norm_num)

theorem htArea_le_massArea (m : PLFinsler F)
    (hB : ∀ f, ∃ v ∈ m.ball f, ∃ w ∈ m.ball f, det2 v w ≠ 0) :
    Real.pi / 4 * m.htArea ≤ massArea m := by
  rw [PLFinsler.htArea, Finset.mul_sum, massArea]
  refine Finset.sum_le_sum fun f _ => ?_
  have := holmesThompsonDensity_le_gromovMassDensity (hB f)
  linarith

/-- **Busemann filling bound, every genus.** A reversible piecewise linear Finsler filling of the
circle of length `2π` without shortcuts has Busemann–Hausdorff area at least `3π/2`. -/
theorem busemannArea_ge (F : OrientedPLFilling M) (m : PLFinsler F)
    (hB : ∀ f, 0 < (volume (m.ball f)).toReal)
    (hlip : ∀ k, m.OneLipschitz (anchor F k)) (t : ℕ → ℝ)
    (hbdry : ∀ k < F.N, F.bdry (k : ZMod F.N) = (t k : Circle2Pi))
    (hmono : ∀ k < F.N, t k ≤ t (k + 1)) (hper : t F.N = t 0 + 2 * Real.pi)
    (hkink : ∀ k < F.N, NoMultiple 4 (t k) (t (k + 1))) :
    3 * Real.pi / 2 ≤ busemannArea m :=
  (htArea_ge F m hlip t hbdry hmono hper hkink).trans (htArea_le_busemannArea m hB)

/-- **Gromov mass filling bound, every genus**: at least `3π²/8`, which is `3π/16 ≈ 58.9 %` of
`2π`. -/
theorem massArea_ge (F : OrientedPLFilling M) (m : PLFinsler F)
    (hB : ∀ f, ∃ v ∈ m.ball f, ∃ w ∈ m.ball f, det2 v w ≠ 0)
    (hlip : ∀ k, m.OneLipschitz (anchor F k)) (t : ℕ → ℝ)
    (hbdry : ∀ k < F.N, F.bdry (k : ZMod F.N) = (t k : Circle2Pi))
    (hmono : ∀ k < F.N, t k ≤ t (k + 1)) (hper : t F.N = t 0 + 2 * Real.pi)
    (hkink : ∀ k < F.N, NoMultiple 4 (t k) (t (k + 1))) :
    3 * Real.pi ^ 2 / 8 ≤ massArea m := by
  have h := htArea_ge F m hlip t hbdry hmono hper hkink
  refine le_trans ?_ (htArea_le_massArea m hB)
  nlinarith [Real.pi_pos]

end FinslerAreaComparison

end

end
