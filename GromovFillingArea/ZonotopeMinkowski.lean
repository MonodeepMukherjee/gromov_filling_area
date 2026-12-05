/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.BrunnMinkowskiPlane
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Algebra.Order.Group.Pointwise.Interval

/-!
# Zonotopes, the Steiner formula and a Minkowski-type inequality

Write `ω_a(x) = a₀ x₁ - a₁ x₀ = det(a, x)` and `w_a(L) = λ(ω_a(L))` for the width of `L`
across the vector `a`. Let `seg a = {t a : |t| ≤ 1}`.

* `volume_add_seg`: **Steiner formula for one segment.** For nonempty compact convex `L ⊆ ℝ²`,
  `λ(L + seg a) = λ(L) + 2 w_a(L)`.
* `volume_add_zono`: adding the zonotope `Z = Σ_k seg a_k` gives
  `λ(L + Z) = λ(L) + 2 Σ_k w_{a_k}(L) + 2 Σ_{k,l} |det(a_k, a_l)|`.
* `volume_mul_le_sq`: with Brunn–Minkowski (`BrunnMinkowski.brunnMinkowski`),
  `λ(L) · 2 Σ_{k,l} |det(a_k, a_l)| ≤ (Σ_k w_{a_k}(L))²`. This is Minkowski's first inequality
  `V(L, Z)² ≥ λ(L) λ(Z)` for a zonotope `Z`.
* `sum_abs_minorN_mul_volume_le`: **the `n`-coordinate per-plane bound.** For a matrix
  `A : ℝ^{n×2}` and a set `B ⊆ ℝ²` on which every coordinate of `A u` oscillates by at most `d`,
  `(Σ_{i,j} |m_ij(A)|) · λ(B) ≤ (n²/2) d²`, where `m_ij` are the `2 × 2` minors. For `n = 3`
  this is `(9/2) d²` for the double sum, i.e. the `9/4` of `LinearImageProjection`. Equality
  holds for the regular configurations, so the constant is sharp for every `n`.
-/

open MeasureTheory Set BrunnMinkowski
open scoped Pointwise ENNReal Matrix

@[expose] public section

noncomputable section

namespace Zonotope

/-! ### Intervals -/

theorem eq_Icc_of_convex {I : Set ℝ} (hI : IsCompact I) (hc : Convex ℝ I) (hne : I.Nonempty) :
    I = Icc (sInf I) (sSup I) := by
  apply Subset.antisymm
  · exact fun x hx => ⟨csInf_le hI.bddBelow hx, le_csSup hI.bddAbove hx⟩
  · exact (convex_iff_ordConnected.1 hc).out (hI.sInf_mem hne) (hI.sSup_mem hne)

theorem volume_add_of_convex {I J : Set ℝ} (hI : IsCompact I) (hJ : IsCompact J)
    (hIc : Convex ℝ I) (hJc : Convex ℝ J) (hIne : I.Nonempty) (hJne : J.Nonempty) :
    volume (I + J) = volume I + volume J := by
  refine le_antisymm ?_ (volume_add_le_volume_add_of_isCompact hI hJ hIne hJne)
  have hI' := eq_Icc_of_convex hI hIc hIne
  have hJ' := eq_Icc_of_convex hJ hJc hJne
  have hab : sInf I ≤ sSup I := csInf_le hI.bddBelow (hI.sSup_mem hIne)
  have hcd : sInf J ≤ sSup J := csInf_le hJ.bddBelow (hJ.sSup_mem hJne)
  have hsub := Set.Icc_add_Icc_subset (sInf I) (sSup I) (sInf J) (sSup J)
  rw [← hI', ← hJ'] at hsub
  have hvI : volume I = ENNReal.ofReal (sSup I - sInf I) := by
    conv_lhs => rw [hI']
    exact Real.volume_Icc
  have hvJ : volume J = ENNReal.ofReal (sSup J - sInf J) := by
    conv_lhs => rw [hJ']
    exact Real.volume_Icc
  calc volume (I + J) ≤ volume (Icc (sInf I + sInf J) (sSup I + sSup J)) := measure_mono hsub
    _ = volume I + volume J := by
        rw [Real.volume_Icc, hvI, hvJ, ← ENNReal.ofReal_add (by linarith) (by linarith)]
        congr 1
        ring

/-! ### Horizontal Steiner formula on `ℝ × ℝ` -/

/-- The horizontal row of `K` at height `y`. -/
def row (K : Set (ℝ × ℝ)) (y : ℝ) : Set ℝ := (fun x => (x, y)) ⁻¹' K

theorem row_add_hseg (K : Set (ℝ × ℝ)) (y : ℝ) :
    row (K + Icc (-1 : ℝ) 1 ×ˢ {0}) y = row K y + Icc (-1 : ℝ) 1 := by
  ext x
  constructor
  · rintro ⟨k, hk, h, ⟨ht, hh0⟩, hsum⟩
    rw [mem_singleton_iff] at hh0
    refine ⟨x - h.1, ?_, h.1, ht, by ring⟩
    have hk2 : k.2 = y := by
      have := congrArg Prod.snd hsum
      simp only [Prod.snd_add, hh0, add_zero] at this
      exact this
    have hk1 : k.1 = x - h.1 := by
      have := congrArg Prod.fst hsum
      simp only [Prod.fst_add] at this
      linarith
    change (x - h.1, y) ∈ K
    rw [← hk1, ← hk2]
    exact hk
  · rintro ⟨u, hu, t, ht, rfl⟩
    exact ⟨(u, y), hu, (t, 0), ⟨ht, rfl⟩, by simp⟩

theorem convex_row {K : Set (ℝ × ℝ)} (hK : Convex ℝ K) (y : ℝ) : Convex ℝ (row K y) := by
  intro x1 h1 x2 h2 a b ha hb hab
  have := hK h1 h2 ha hb hab
  change (a • x1 + b • x2, y) ∈ K
  convert this using 1
  ext
  · simp
  · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    rw [← add_mul, hab, one_mul]

theorem isCompact_row {K : Set (ℝ × ℝ)} (hK : IsCompact K) (y : ℝ) : IsCompact (row K y) :=
  (hK.image continuous_fst).of_isClosed_subset
    (hK.isClosed.preimage (continuous_id.prodMk continuous_const))
    (fun x hx => ⟨(x, y), hx, rfl⟩)

theorem volume_row_add {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hc : Convex ℝ K) (y : ℝ) :
    volume (row (K + Icc (-1 : ℝ) 1 ×ˢ {0}) y) =
      volume (row K y) + (Prod.snd '' K).indicator (fun _ => (2 : ℝ≥0∞)) y := by
  rw [row_add_hseg]
  rcases (row K y).eq_empty_or_nonempty with he | hne
  · have hy : y ∉ Prod.snd '' K := by
      rintro ⟨k, hk, rfl⟩
      have : k.1 ∈ row K k.2 := hk
      rw [he] at this
      exact this
    rw [he, Set.empty_add, indicator_of_notMem hy, measure_empty, add_zero]
  · obtain ⟨x, hx⟩ := hne
    have hy : y ∈ Prod.snd '' K := ⟨(x, y), hx, rfl⟩
    rw [indicator_of_mem hy, volume_add_of_convex (isCompact_row hK y) isCompact_Icc
      (convex_row hc y) (convex_Icc _ _) ⟨x, hx⟩ (nonempty_Icc.2 (by norm_num)),
      Real.volume_Icc]
    norm_num

/-- **Horizontal Steiner formula.** -/
theorem volume_add_hseg {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hc : Convex ℝ K) :
    volume (K + Icc (-1 : ℝ) 1 ×ˢ {0}) = volume K + 2 * volume (Prod.snd '' K) := by
  have hS : IsCompact (K + Icc (-1 : ℝ) 1 ×ˢ {0}) :=
    hK.add (isCompact_Icc.prod isCompact_singleton)
  have hsnd : MeasurableSet (Prod.snd '' K) := (hK.image continuous_snd).measurableSet
  rw [Measure.volume_eq_prod, Measure.prod_apply_symm hS.measurableSet,
    Measure.prod_apply_symm hK.measurableSet]
  simp_rw [show ∀ y, volume ((fun x => (x, y)) ⁻¹' (K + Icc (-1 : ℝ) 1 ×ˢ {0})) =
      volume (row (K + Icc (-1 : ℝ) 1 ×ˢ {0}) y) from fun _ => rfl, volume_row_add hK hc]
  rw [lintegral_add_left (f := fun y => volume (row K y))
    (measurable_measure_prodMk_right hK.measurableSet), lintegral_indicator_const hsnd]
  rfl

/-! ### Transport to `Fin 2 → ℝ` -/

/-- `ω_a(x) = det(a, x)`. -/
def omega (a : Fin 2 → ℝ) : (Fin 2 → ℝ) →ₗ[ℝ] ℝ :=
  a 0 • LinearMap.proj 1 - a 1 • LinearMap.proj 0

theorem omega_apply (a x : Fin 2 → ℝ) : omega a x = a 0 * x 1 - a 1 * x 0 := by
  simp [omega]

/-- The width of `L` across `a`. -/
def width (a : Fin 2 → ℝ) (L : Set (Fin 2 → ℝ)) : ℝ≥0∞ := volume (omega a '' L)

/-- The segment `{t a : |t| ≤ 1}`. -/
def seg (a : Fin 2 → ℝ) : Set (Fin 2 → ℝ) := (fun t : ℝ => t • a) '' Icc (-1) 1

theorem continuous_smul_const (a : Fin 2 → ℝ) : Continuous fun t : ℝ => t • a :=
  continuous_id.smul continuous_const

theorem isCompact_seg (a : Fin 2 → ℝ) : IsCompact (seg a) :=
  isCompact_Icc.image (continuous_smul_const a)

theorem convex_seg (a : Fin 2 → ℝ) : Convex ℝ (seg a) :=
  (convex_Icc (-1 : ℝ) 1).linear_image (LinearMap.toSpanSingleton ℝ _ a)

theorem seg_nonempty (a : Fin 2 → ℝ) : (seg a).Nonempty :=
  (nonempty_Icc.2 (by norm_num : (-1 : ℝ) ≤ 1)).image _

theorem omega_continuous (a : Fin 2 → ℝ) : Continuous (omega a) :=
  LinearMap.continuous_of_finiteDimensional _

theorem width_ne_top (a : Fin 2 → ℝ) {L : Set (Fin 2 → ℝ)} (hL : IsCompact L) :
    width a L ≠ ⊤ :=
  (hL.image (omega_continuous a)).measure_lt_top.ne

theorem convex_omega_image (a : Fin 2 → ℝ) {L : Set (Fin 2 → ℝ)} (hc : Convex ℝ L) :
    Convex ℝ (omega a '' L) :=
  hc.linear_image _

/-- Widths are additive. -/
theorem width_add (c : Fin 2 → ℝ) {X Y : Set (Fin 2 → ℝ)} (hX : IsCompact X)
    (hY : IsCompact Y) (hXc : Convex ℝ X) (hYc : Convex ℝ Y) (hXne : X.Nonempty)
    (hYne : Y.Nonempty) : width c (X + Y) = width c X + width c Y := by
  rw [width, Set.image_add (omega c)]
  exact volume_add_of_convex (hX.image (omega_continuous c)) (hY.image (omega_continuous c))
    (convex_omega_image c hXc) (convex_omega_image c hYc) (hXne.image _) (hYne.image _)

theorem width_seg (c a : Fin 2 → ℝ) :
    width c (seg a) = ENNReal.ofReal (2 * |omega c a|) := by
  have e : omega c '' seg a = (fun t : ℝ => omega c a • t) '' Icc (-1) 1 := by
    rw [seg, image_image]
    refine image_congr fun t _ => ?_
    rw [map_smul, smul_eq_mul, smul_eq_mul, mul_comm]
  rw [width, e, Set.image_smul, Measure.addHaar_smul, Real.volume_Icc]
  simp only [Module.finrank_self, pow_one]
  rw [← ENNReal.ofReal_mul (abs_nonneg _)]
  congr 1
  ring

theorem e2_apply (v : Fin 2 → ℝ) : e2 v = (v 0, v 1) := rfl

/-- The coordinate change `(Fin 2 → ℝ) ≃ ℝ × ℝ` sends `seg e₀` to the horizontal segment. -/
theorem image_e2_seg_e0 : e2 '' seg ![1, 0] = Icc (-1 : ℝ) 1 ×ˢ {0} := by
  rw [seg, image_image]
  ext p
  constructor
  · rintro ⟨t, ht, rfl⟩
    simp only [e2_apply, mem_prod, mem_singleton_iff]
    simpa using ht
  · rintro ⟨ht, hp⟩
    refine ⟨p.1, ht, ?_⟩
    rw [mem_singleton_iff] at hp
    simp only [e2_apply]
    ext
    · simp
    · simp [hp]

theorem image_e2_snd (K : Set (Fin 2 → ℝ)) :
    Prod.snd '' (e2 '' K) = (fun u : Fin 2 → ℝ => u 1) '' K := by
  rw [image_image]
  rfl

theorem convex_image_e2 {K : Set (Fin 2 → ℝ)} (hc : Convex ℝ K) : Convex ℝ (e2 '' K) :=
  hc.linear_image (LinearEquiv.finTwoArrow ℝ ℝ).toLinearMap

/-- Steiner formula for `seg e₀` on `Fin 2 → ℝ`. -/
theorem volume_add_seg_e0 {K : Set (Fin 2 → ℝ)} (hK : IsCompact K) (hc : Convex ℝ K) :
    volume (K + seg ![1, 0]) =
      volume K + 2 * volume ((fun u : Fin 2 → ℝ => u 1) '' K) := by
  have h := volume_add_hseg (hK.image continuous_e2) (convex_image_e2 hc)
  rwa [← image_e2_seg_e0, ← image_e2_add, volume_image_e2, volume_image_e2,
    image_e2_snd] at h

/-! ### The general segment, by a linear change of variables -/

/-- The matrix with columns `a` and `a⊥ = (-a₁, a₀)`. -/
def rotMat (a : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![a 0, -a 1; a 1, a 0]

/-- Its inverse, up to the factor `|a|²`. -/
def rotInv (a : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (a 0 ^ 2 + a 1 ^ 2)⁻¹ • !![a 0, a 1; -a 1, a 0]

theorem det_rotMat (a : Fin 2 → ℝ) : (rotMat a).det = a 0 ^ 2 + a 1 ^ 2 := by
  rw [rotMat, Matrix.det_fin_two_of]
  ring

-- `simp` unfolds the explicit 2×2 matrices and `field_simp`/`ring` finish each entry; the
-- unfolded goals are not worth spelling out, so the flexible-tactic linter is off here only.
set_option linter.flexible false in
theorem rot_rotInv {a : Fin 2 → ℝ} (ha : a 0 ^ 2 + a 1 ^ 2 ≠ 0) (x : Fin 2 → ℝ) :
    Matrix.toLin' (rotMat a) (Matrix.toLin' (rotInv a) x) = x := by
  ext i
  fin_cases i <;>
    simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, rotMat, rotInv]
  all_goals field_simp
  all_goals ring

theorem rotMat_seg (a : Fin 2 → ℝ) : Matrix.toLin' (rotMat a) '' seg ![1, 0] = seg a := by
  rw [seg, seg, image_image]
  congr 1
  funext t
  rw [map_smul, Matrix.toLin'_apply]
  congr 1
  ext i
  fin_cases i <;> simp [rotMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem omega_rotMat (a u : Fin 2 → ℝ) :
    omega a (Matrix.toLin' (rotMat a) u) = (a 0 ^ 2 + a 1 ^ 2) * u 1 := by
  rw [omega_apply, Matrix.toLin'_apply]
  simp [rotMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

/-- **Steiner formula for one segment.** -/
theorem volume_add_seg {L : Set (Fin 2 → ℝ)} (hL : IsCompact L) (hc : Convex ℝ L)
    (a : Fin 2 → ℝ) : volume (L + seg a) = volume L + 2 * width a L := by
  set D := a 0 ^ 2 + a 1 ^ 2 with hD
  rcases eq_or_ne D 0 with h0 | h0
  · have ha0 : a 0 = 0 := by nlinarith [sq_nonneg (a 0), sq_nonneg (a 1)]
    have ha1 : a 1 = 0 := by nlinarith [sq_nonneg (a 0), sq_nonneg (a 1)]
    have ha : a = 0 := by
      ext i
      fin_cases i
      exacts [ha0, ha1]
    have hseg : seg a = {0} := by
      rw [seg, ha]
      simp only [smul_zero]
      exact (nonempty_Icc.2 (by norm_num : (-1 : ℝ) ≤ 1)).image_const 0
    have hw : width a L = 0 := by
      rw [width]
      refine measure_mono_null (t := {0}) ?_ (measure_singleton 0)
      rintro _ ⟨x, -, rfl⟩
      simp [omega_apply, ha0, ha1]
    rw [hseg, Set.add_singleton, hw, mul_zero, add_zero]
    simp
  have hDpos : 0 < D := lt_of_le_of_ne (by positivity) (Ne.symm h0)
  set T := Matrix.toLin' (rotMat a)
  set S := Matrix.toLin' (rotInv a)
  obtain ⟨K, hKdef⟩ : ∃ K, K = S '' L := ⟨_, rfl⟩
  have hTK : T '' K = L := by
    rw [hKdef, image_image]
    simp only [show ∀ x, T (S x) = x from rot_rotInv h0, image_id']
  have hKc : IsCompact K := hKdef ▸ hL.image (LinearMap.continuous_of_finiteDimensional _)
  have hKconv : Convex ℝ K := hKdef ▸ hc.linear_image _
  have hdet : LinearMap.det T = D := by rw [LinearMap.det_toLin', det_rotMat]
  have hvol : ∀ X, volume (T '' X) = ENNReal.ofReal D * volume X := fun X => by
    rw [Measure.addHaar_image_linearMap, hdet, abs_of_pos hDpos]
  have hw : width a L = ENNReal.ofReal D * volume ((fun u : Fin 2 → ℝ => u 1) '' K) := by
    have e : omega a '' L = D • ((fun u : Fin 2 → ℝ => u 1) '' K) := by
      calc omega a '' L = omega a '' (T '' K) := by rw [hTK]
        _ = (fun u : Fin 2 → ℝ => D • u 1) '' K := by
            rw [image_image]
            exact image_congr fun u _ => by rw [omega_rotMat, smul_eq_mul]
        _ = D • ((fun u : Fin 2 → ℝ => u 1) '' K) := by rw [← Set.image_smul, image_image]
    rw [width, e, Measure.addHaar_smul]
    simp [abs_of_pos hDpos]
  calc volume (L + seg a) = volume (T '' (K + seg ![1, 0])) := by
        rw [Set.image_add T, hTK, rotMat_seg]
    _ = ENNReal.ofReal D * (volume K + 2 * volume ((fun u : Fin 2 → ℝ => u 1) '' K)) := by
        rw [hvol, volume_add_seg_e0 hKc hKconv]
    _ = volume L + 2 * width a L := by
        rw [hw, ← hTK, hvol]
        ring

/-! ### Zonotopes -/

/-- The zonotope `Σ_{k ∈ s} seg (a k)`. -/
def zono {ι : Type*} (a : ι → Fin 2 → ℝ) (s : Finset ι) : Set (Fin 2 → ℝ) :=
  ∑ k ∈ s, seg (a k)

theorem zono_props {ι : Type*} (a : ι → Fin 2 → ℝ) (s : Finset ι) :
    IsCompact (zono a s) ∧ Convex ℝ (zono a s) ∧ (zono a s).Nonempty := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [zono, Finset.sum_empty]
    exact ⟨isCompact_singleton, convex_singleton 0, singleton_nonempty 0⟩
  | insert m s hm ih =>
    rw [zono, Finset.sum_insert hm]
    obtain ⟨h1, h2, h3⟩ := ih
    exact ⟨(isCompact_seg _).add h1, (convex_seg _).add h2, (seg_nonempty _).add h3⟩

/-- `|det(a_k, a_l)|` as an extended real. -/
def detAbs {ι : Type*} (a : ι → Fin 2 → ℝ) (k l : ι) : ℝ≥0∞ :=
  ENNReal.ofReal |omega (a k) (a l)|

theorem detAbs_comm {ι : Type*} (a : ι → Fin 2 → ℝ) (k l : ι) :
    detAbs a k l = detAbs a l k := by
  rw [detAbs, detAbs, omega_apply, omega_apply, ← abs_neg]
  congr 2
  ring

theorem detAbs_self {ι : Type*} (a : ι → Fin 2 → ℝ) (k : ι) : detAbs a k k = 0 := by
  simp [detAbs, omega_apply, mul_comm]

theorem width_add_zono {ι : Type*} (a : ι → Fin 2 → ℝ) (c : Fin 2 → ℝ)
    {L : Set (Fin 2 → ℝ)} (hL : IsCompact L) (hc : Convex ℝ L) (hne : L.Nonempty)
    (s : Finset ι) :
    width c (L + zono a s) = width c L + ∑ k ∈ s, 2 * ENNReal.ofReal |omega c (a k)| := by
  classical
  obtain ⟨h1, h2, h3⟩ := zono_props a s
  rw [width_add c hL h1 hc h2 hne h3]
  congr 1
  induction s using Finset.induction_on with
  | empty =>
    simp only [zono, Finset.sum_empty, width]
    rw [Set.image_zero, map_zero]
    simp
  | insert m s hm ih =>
    obtain ⟨g1, g2, g3⟩ := zono_props a s
    rw [zono, Finset.sum_insert hm, ← zono, width_add c (isCompact_seg _) g1 (convex_seg _) g2
      (seg_nonempty _) g3, ih g1 g2 g3, Finset.sum_insert hm, width_seg,
      ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]

/-- **Steiner formula for zonotopes.** -/
theorem volume_add_zono {ι : Type*} (a : ι → Fin 2 → ℝ)
    {L : Set (Fin 2 → ℝ)} (hL : IsCompact L) (hc : Convex ℝ L) (hne : L.Nonempty)
    (s : Finset ι) :
    volume (L + zono a s) = volume L + 2 * ∑ k ∈ s, width (a k) L +
      2 * ∑ k ∈ s, ∑ l ∈ s, detAbs a k l := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zono]
  | insert m s hm ih =>
    obtain ⟨g1, g2, g3⟩ := zono_props a s
    have hP : L + zono a (insert m s) = (L + zono a s) + seg (a m) := by
      rw [zono, Finset.sum_insert hm, ← zono, add_comm (seg (a m)), add_assoc]
    rw [hP, volume_add_seg (hL.add g1) (hc.add g2), ih,
      width_add_zono a (a m) hL hc hne s]
    set Y := ∑ k ∈ s, ENNReal.ofReal |omega (a m) (a k)|
    have hY1 : ∑ x ∈ s, detAbs a x m = Y :=
      Finset.sum_congr rfl fun k _ => detAbs_comm a k m
    have hY2 : ∑ l ∈ s, detAbs a m l = Y := rfl
    have hY3 : ∑ k ∈ s, 2 * ENNReal.ofReal |omega (a m) (a k)| = 2 * Y :=
      (Finset.mul_sum _ _ _).symm
    simp only [Finset.sum_insert hm, Finset.sum_add_distrib, detAbs_self, zero_add, hY1, hY2,
      hY3]
    ring

/-- The area of a zonotope: `λ(Z) = 2 Σ_{k,l} |det(a_k, a_l)|`. -/
theorem volume_zono {ι : Type*} (a : ι → Fin 2 → ℝ) (s : Finset ι) :
    volume (zono a s) = 2 * ∑ k ∈ s, ∑ l ∈ s, detAbs a k l := by
  classical
  have h := volume_add_zono a isCompact_singleton (convex_singleton 0)
    (singleton_nonempty 0) s
  have hw : ∀ k, width (a k) ({0} : Set (Fin 2 → ℝ)) = 0 := fun k => by
    simp [width]
  rw [Set.singleton_add] at h
  simp only [zero_add, image_id', measure_singleton, hw, Finset.sum_const_zero, mul_zero] at h
  exact h

/-! ### Minkowski's inequality for a zonotope -/

/-- **Minkowski-type inequality.** For nonempty compact convex `L`,
`λ(L) · 2 Σ_{k,l} |det(a_k, a_l)| ≤ (Σ_k w_{a_k}(L))²` (all as real numbers). -/
theorem volume_mul_le_sq {ι : Type*} (a : ι → Fin 2 → ℝ)
    {L : Set (Fin 2 → ℝ)} (hL : IsCompact L) (hc : Convex ℝ L) (hne : L.Nonempty)
    (s : Finset ι) :
    (volume L).toReal * (volume (zono a s)).toReal ≤
      (∑ k ∈ s, (width (a k) L).toReal) ^ 2 := by
  classical
  obtain ⟨h1, h2, h3⟩ := zono_props a s
  have bm := brunnMinkowski hL h1 hne h3
  have hZ : volume (zono a s) ≠ ⊤ := h1.measure_lt_top.ne
  have hLt : volume L ≠ ⊤ := hL.measure_lt_top.ne
  have hW : ∀ k, width (a k) L ≠ ⊤ := fun k => width_ne_top _ hL
  have hst : volume (L + zono a s) = volume L + 2 * ∑ k ∈ s, width (a k) L +
      volume (zono a s) := by
    rw [volume_add_zono a hL hc hne s, volume_zono]
  have hreal : (volume (L + zono a s)).toReal = (volume L).toReal +
      2 * ∑ k ∈ s, (width (a k) L).toReal + (volume (zono a s)).toReal := by
    rw [hst, ENNReal.toReal_add (by
        exact ENNReal.add_ne_top.2 ⟨hLt, ENNReal.mul_ne_top (by norm_num)
          (ENNReal.sum_ne_top.2 fun k _ => hW k)⟩) hZ,
      ENNReal.toReal_add hLt (ENNReal.mul_ne_top (by norm_num)
        (ENNReal.sum_ne_top.2 fun k _ => hW k)),
      ENNReal.toReal_mul, ENNReal.toReal_sum fun k _ => hW k]
    norm_num
  rw [hreal] at bm
  set x := (volume L).toReal
  set z := (volume (zono a s)).toReal
  set V := ∑ k ∈ s, (width (a k) L).toReal
  have hx : 0 ≤ x := ENNReal.toReal_nonneg
  have hz : 0 ≤ z := ENNReal.toReal_nonneg
  have hV : 0 ≤ V := Finset.sum_nonneg fun k _ => ENNReal.toReal_nonneg
  have e : (Real.sqrt x + Real.sqrt z) ^ 2 = x + 2 * (Real.sqrt x * Real.sqrt z) + z := by
    rw [add_sq, Real.sq_sqrt hx, Real.sq_sqrt hz]
    ring
  rw [e] at bm
  have hp : Real.sqrt x * Real.sqrt z ≤ V := by linarith
  have hpp : 0 ≤ Real.sqrt x * Real.sqrt z := by positivity
  calc x * z = (Real.sqrt x * Real.sqrt z) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hx, Real.sq_sqrt hz]
    _ ≤ V ^ 2 := pow_le_pow_left₀ hpp hp 2

/-! ### The `n`-coordinate per-plane bound -/

/-- The `2 × 2` minor of `A : ℝ^{n×2}` on rows `i, j`. -/
def minorN {n : ℕ} (A : Matrix (Fin n) (Fin 2) ℝ) (i j : Fin n) : ℝ :=
  A i 0 * A j 1 - A i 1 * A j 0

/-- The row vector of `A` turned so that `ω_{rowVec A k}(u) = (A u)_k`. -/
def rowVec {n : ℕ} (A : Matrix (Fin n) (Fin 2) ℝ) (k : Fin n) : Fin 2 → ℝ :=
  ![A k 1, -A k 0]

theorem omega_rowVec {n : ℕ} (A : Matrix (Fin n) (Fin 2) ℝ) (k : Fin n) (u : Fin 2 → ℝ) :
    omega (rowVec A k) u = (A *ᵥ u) k := by
  simp [omega_apply, rowVec, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

theorem omega_rowVec_rowVec {n : ℕ} (A : Matrix (Fin n) (Fin 2) ℝ) (i j : Fin n) :
    omega (rowVec A i) (rowVec A j) = minorN A i j := by
  simp [omega_apply, rowVec, minorN]
  ring

/-- The slab polygon `{u | m_k ≤ (A u)_k ≤ m_k + d}`. -/
def slab {n : ℕ} (A : Matrix (Fin n) (Fin 2) ℝ) (m : Fin n → ℝ) (d : ℝ) :
    Set (Fin 2 → ℝ) :=
  {u | ∀ k, m k ≤ (A *ᵥ u) k ∧ (A *ᵥ u) k ≤ m k + d}

theorem convex_slab {n : ℕ} (A : Matrix (Fin n) (Fin 2) ℝ) (m : Fin n → ℝ) (d : ℝ) :
    Convex ℝ (slab A m d) := by
  have : slab A m d = ⋂ k, ({u | m k ≤ (A *ᵥ u) k} ∩ {u | (A *ᵥ u) k ≤ m k + d}) := by
    ext u
    simp [slab]
  rw [this]
  refine convex_iInter fun k => Convex.inter ?_ ?_
  · simp_rw [← omega_rowVec A k]
    exact convex_halfSpace_ge (omega (rowVec A k)).isLinear _
  · simp_rw [← omega_rowVec A k]
    exact convex_halfSpace_le (omega (rowVec A k)).isLinear _

theorem isClosed_slab {n : ℕ} (A : Matrix (Fin n) (Fin 2) ℝ) (m : Fin n → ℝ) (d : ℝ) :
    IsClosed (slab A m d) := by
  have : slab A m d = ⋂ k, ({u | m k ≤ (A *ᵥ u) k} ∩ {u | (A *ᵥ u) k ≤ m k + d}) := by
    ext u
    simp [slab]
  rw [this]
  refine isClosed_iInter fun k => IsClosed.inter ?_ ?_
  · simp_rw [← omega_rowVec A k]
    exact isClosed_le continuous_const (omega_continuous _)
  · simp_rw [← omega_rowVec A k]
    exact isClosed_le (omega_continuous _) continuous_const

/-- A slab polygon is bounded as soon as one minor is nonzero. -/
theorem isBounded_slab {n : ℕ} (A : Matrix (Fin n) (Fin 2) ℝ) (m : Fin n → ℝ) (d : ℝ)
    {i j : Fin n} (hij : minorN A i j ≠ 0) : Bornology.IsBounded (slab A m d) := by
  set D := minorN A i j
  set C := (|A j 1| + |A i 1| + |A j 0| + |A i 0|) * (|m i| + |m j| + |d|) / |D|
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨C, fun u hu => ?_⟩
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by positivity)]
  have hi := hu i
  have hj := hu j
  have xi : (A *ᵥ u) i = A i 0 * u 0 + A i 1 * u 1 := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have xj : (A *ᵥ u) j = A j 0 * u 0 + A j 1 * u 1 := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  set p := (A *ᵥ u) i
  set q := (A *ᵥ u) j
  have hp : |p| ≤ |m i| + |m j| + |d| := by
    rw [abs_le]
    constructor <;> linarith [hi.1, hi.2, le_abs_self (m i), neg_abs_le (m i),
      abs_nonneg (m j), le_abs_self d, abs_nonneg d]
  have hq : |q| ≤ |m i| + |m j| + |d| := by
    rw [abs_le]
    constructor <;> linarith [hj.1, hj.2, le_abs_self (m j), neg_abs_le (m j),
      abs_nonneg (m i), le_abs_self d, abs_nonneg d]
  have u0 : u 0 = (A j 1 * p - A i 1 * q) / D := by
    rw [eq_div_iff hij, xi, xj]
    simp only [D, minorN]
    ring
  have u1 : u 1 = (A i 0 * q - A j 0 * p) / D := by
    rw [eq_div_iff hij, xi, xj]
    simp only [D, minorN]
    ring
  have hD : 0 < |D| := abs_pos.2 hij
  have hR := (abs_nonneg p).trans hp
  intro k
  rw [Real.norm_eq_abs]
  fin_cases k
  · change |u 0| ≤ C
    rw [u0, abs_div, div_le_div_iff_of_pos_right hD]
    calc |A j 1 * p - A i 1 * q| ≤ |A j 1| * |p| + |A i 1| * |q| := by
          rw [← abs_mul, ← abs_mul]; exact abs_sub _ _
      _ ≤ |A j 1| * (|m i| + |m j| + |d|) + |A i 1| * (|m i| + |m j| + |d|) := by gcongr
      _ ≤ _ := by
          rw [← add_mul]
          refine mul_le_mul_of_nonneg_right ?_ hR
          linarith [abs_nonneg (A j 0), abs_nonneg (A i 0)]
  · change |u 1| ≤ C
    rw [u1, abs_div, div_le_div_iff_of_pos_right hD]
    calc |A i 0 * q - A j 0 * p| ≤ |A i 0| * |q| + |A j 0| * |p| := by
          rw [← abs_mul, ← abs_mul]; exact abs_sub _ _
      _ ≤ |A i 0| * (|m i| + |m j| + |d|) + |A j 0| * (|m i| + |m j| + |d|) := by gcongr
      _ ≤ _ := by
          rw [← add_mul]
          refine mul_le_mul_of_nonneg_right ?_ hR
          linarith [abs_nonneg (A j 1), abs_nonneg (A i 1)]

theorem width_slab_le {n : ℕ} (A : Matrix (Fin n) (Fin 2) ℝ) (m : Fin n → ℝ) {d : ℝ}
    (hd : 0 ≤ d) (k : Fin n) : (width (rowVec A k) (slab A m d)).toReal ≤ d := by
  have hsub : omega (rowVec A k) '' slab A m d ⊆ Icc (m k) (m k + d) := by
    rintro _ ⟨u, hu, rfl⟩
    rw [omega_rowVec]
    exact hu k
  have : width (rowVec A k) (slab A m d) ≤ ENNReal.ofReal d := by
    calc width (rowVec A k) (slab A m d) ≤ volume (Icc (m k) (m k + d)) := measure_mono hsub
      _ = ENNReal.ofReal d := by rw [Real.volume_Icc]; ring_nf
  exact ENNReal.toReal_le_of_le_ofReal hd this

theorem exists_lower {n : ℕ} (A : Matrix (Fin n) (Fin 2) ℝ) {B : Set (Fin 2 → ℝ)} {d : ℝ}
    (hne : B.Nonempty) (hB : ∀ u ∈ B, ∀ v ∈ B, ∀ k, (A *ᵥ u) k - (A *ᵥ v) k ≤ d) :
    ∃ m : Fin n → ℝ, B ⊆ slab A m d := by
  obtain ⟨u0, hu0⟩ := hne
  have hbdd : ∀ k, BddBelow ((fun u => (A *ᵥ u) k) '' B) := fun k =>
    ⟨(A *ᵥ u0) k - d, by rintro _ ⟨v, hv, rfl⟩; linarith [hB u0 hu0 v hv k]⟩
  refine ⟨fun k => sInf ((fun u => (A *ᵥ u) k) '' B), fun u hu k => ⟨?_, ?_⟩⟩
  · exact csInf_le (hbdd k) ⟨u, hu, rfl⟩
  · have : (A *ᵥ u) k - d ≤ sInf ((fun u => (A *ᵥ u) k) '' B) :=
      le_csInf ⟨_, u0, hu0, rfl⟩ (by rintro _ ⟨v, hv, rfl⟩; linarith [hB u hu v hv k])
    linarith

/-- **The `n`-coordinate per-plane bound.** If every coordinate of `A u` oscillates by at
most `d` on `B`, then `(Σ_{i,j} |m_ij(A)|) · λ(B) ≤ (n²/2) d²`. -/
theorem sum_abs_minorN_mul_volume_le {n : ℕ} (A : Matrix (Fin n) (Fin 2) ℝ)
    (B : Set (Fin 2 → ℝ)) {d : ℝ} (hd : 0 ≤ d)
    (hB : ∀ u ∈ B, ∀ v ∈ B, ∀ k, (A *ᵥ u) k - (A *ᵥ v) k ≤ d) :
    ENNReal.ofReal (∑ i, ∑ j, |minorN A i j|) * volume B ≤
      ENNReal.ofReal ((n : ℝ) ^ 2 / 2 * d ^ 2) := by
  rcases B.eq_empty_or_nonempty with rfl | hne
  · simp
  by_cases hz : ∀ i j, minorN A i j = 0
  · simp [hz]
  push Not at hz
  obtain ⟨i, j, hij⟩ := hz
  obtain ⟨m, hBm⟩ := exists_lower A hne hB
  set L := slab A m d
  have hLc : IsCompact L :=
    Metric.isCompact_of_isClosed_isBounded (isClosed_slab A m d) (isBounded_slab A m d hij)
  have hLne : L.Nonempty := hne.mono hBm
  have key := volume_mul_le_sq (rowVec A) hLc (convex_slab A m d) hLne Finset.univ
  have hz : (volume (zono (rowVec A) Finset.univ)).toReal = 2 * ∑ i, ∑ j, |minorN A i j| := by
    rw [volume_zono, ENNReal.toReal_mul, ENNReal.toReal_ofNat]
    congr 1
    simp only [detAbs]
    rw [ENNReal.toReal_sum (fun k _ => ENNReal.sum_ne_top.2 fun l _ => ENNReal.ofReal_ne_top)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [ENNReal.toReal_sum (fun l _ => ENNReal.ofReal_ne_top)]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [ENNReal.toReal_ofReal (abs_nonneg _), omega_rowVec_rowVec]
  rw [hz] at key
  have hV : ∑ k, (width (rowVec A k) L).toReal ≤ n * d := by
    calc ∑ k, (width (rowVec A k) L).toReal ≤ ∑ _k : Fin n, d :=
          Finset.sum_le_sum fun k _ => width_slab_le A m hd k
      _ = n * d := by simp
  have hV0 : 0 ≤ ∑ k, (width (rowVec A k) L).toReal :=
    Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  have hS0 : 0 ≤ ∑ i, ∑ j, |minorN A i j| :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hreal : (volume L).toReal * (∑ i, ∑ j, |minorN A i j|) ≤ (n : ℝ) ^ 2 / 2 * d ^ 2 := by
    have h2 : (volume L).toReal * (2 * ∑ i, ∑ j, |minorN A i j|) ≤ (n * d) ^ 2 :=
      key.trans (pow_le_pow_left₀ hV0 hV 2)
    nlinarith
  calc ENNReal.ofReal (∑ i, ∑ j, |minorN A i j|) * volume B
      ≤ ENNReal.ofReal (∑ i, ∑ j, |minorN A i j|) * volume L := by gcongr
    _ = ENNReal.ofReal ((volume L).toReal * ∑ i, ∑ j, |minorN A i j|) := by
        rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,
          ENNReal.ofReal_toReal hLc.measure_lt_top.ne, mul_comm]
    _ ≤ ENNReal.ofReal ((n : ℝ) ^ 2 / 2 * d ^ 2) := ENNReal.ofReal_le_ofReal hreal

end Zonotope
