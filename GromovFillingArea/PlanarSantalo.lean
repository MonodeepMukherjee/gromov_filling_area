/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.BrunnMinkowskiPlane
public import GromovFillingArea.PlanarPolarBody
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# The Blaschke–Santaló inequality in the plane

For **every** set `B ⊆ ℝ²` and its symmetric polar `B° = {w | ∀ v ∈ B, |v · w| ≤ 1}`,

`λ(B) · λ(B°) ≤ π²` (`santalo`),

with equality for the disk (`FinslerAreaComparison.santalo_disk`). No convexity, compactness or
symmetry of `B` is needed. `FinslerAreaComparison.lean` uses this to compare the
Busemann–Hausdorff and the Holmes–Thompson area of a reversible Finsler metric.

## Proof

* `prekopaLeindler`: if `F x · G y ≤ H((x + y)/2)²` then `∫F · ∫G ≤ (∫H)²`. Superlevel sets of `F`
  and `G` add up to superlevel sets of `H`; apply Brunn–Minkowski on the line at every level.
* `slice_pairing`: let `f(u)` be the length of the vertical slice of `B` at `u`, and `g(s)` the
  length of the horizontal slice of `B°` at `s`. Then `u g(s) + s f(u) ≤ 2` for `u, s > 0`. This
  is Steiner symmetrization in one line.
* With `φ = f/2` and `ψ(y) = λ{s > 0 | y < g(s)/2}` this gives `φ(u) ψ(y) ≤ 1 - u y`. In the
  coordinates `u = eˣ` the first step applies with `H(z) = eᶻ √(1 - e²ᶻ)`, whose integral is
  `∫₀¹ √(1 - w²) dw = π/4`. By symmetry `λ(B) = 4 ∫φ` and `λ(B°) = 4 ∫ψ`.
-/

open MeasureTheory Set BrunnMinkowski PlanarPolar
open scoped ENNReal Pointwise

@[expose] public section

noncomputable section

namespace PlanarSantalo

/-! ### A one-dimensional Prékopa–Leindler inequality -/

/-- A nonnegative bounded function that is positive somewhere has a positive supremum. -/
theorem exists_sup {F : ℝ → ℝ} {K : ℝ} (hK : ∀ x, F x ≤ K) {x0 : ℝ} (hx0 : 0 < F x0) :
    ∃ M : ℝ, 0 < M ∧ (∀ x, F x ≤ M) ∧ ∀ r < 1, ∃ x, r * M < F x := by
  have hb : BddAbove (range F) := ⟨K, by rintro _ ⟨x, rfl⟩; exact hK x⟩
  have hle : ∀ x, F x ≤ sSup (range F) := fun x => le_csSup hb ⟨x, rfl⟩
  have hM : 0 < sSup (range F) := hx0.trans_le (hle x0)
  refine ⟨_, hM, hle, fun r hr => ?_⟩
  obtain ⟨_, ⟨x, rfl⟩, hx⟩ := exists_lt_of_lt_csSup (range_nonempty F)
    (show r * sSup (range F) < sSup (range F) by nlinarith)
  exact ⟨x, hx⟩

theorem ofReal_inv_mul_lintegral {F : ℝ → ℝ} (hF : Measurable F) {M : ℝ} (hM : 0 < M) :
    ENNReal.ofReal M⁻¹ * ∫⁻ x, ENNReal.ofReal (F x) = ∫⁻ x, ENNReal.ofReal (M⁻¹ * F x) := by
  rw [← lintegral_const_mul _ hF.ennreal_ofReal]
  simp_rw [ENNReal.ofReal_mul (inv_nonneg.2 hM.le)]

/-- Superlevel sets of `F` and `G` add up to those of `H`. -/
theorem normalized_le {F G H : ℝ → ℝ} (hF : Measurable F) (hG : Measurable G) (hH : Measurable H)
    (F0 : ∀ x, 0 ≤ F x) (G0 : ∀ x, 0 ≤ G x) (H0 : ∀ x, 0 ≤ H x)
    (h : ∀ x y, F x * G y ≤ H ((x + y) / 2) ^ 2) {MF MG M : ℝ} (hMF : 0 < MF) (hMG : 0 < MG)
    (hM : 0 < M) (hMM : M ^ 2 = MF * MG) (leF : ∀ x, F x ≤ MF) (leG : ∀ x, G x ≤ MG)
    (sF : ∀ r < 1, ∃ x, r * MF < F x) (sG : ∀ r < 1, ∃ x, r * MG < G x) :
    ENNReal.ofReal MF⁻¹ * (∫⁻ x, ENNReal.ofReal (F x)) +
        ENNReal.ofReal MG⁻¹ * (∫⁻ x, ENNReal.ofReal (G x)) ≤
      2 * (ENNReal.ofReal M⁻¹ * ∫⁻ x, ENNReal.ofReal (H x)) := by
  have nF : ∀ x, 0 ≤ MF⁻¹ * F x := fun x => mul_nonneg (inv_nonneg.2 hMF.le) (F0 x)
  have nG : ∀ x, 0 ≤ MG⁻¹ * G x := fun x => mul_nonneg (inv_nonneg.2 hMG.le) (G0 x)
  have nH : ∀ x, 0 ≤ M⁻¹ * H x := fun x => mul_nonneg (inv_nonneg.2 hM.le) (H0 x)
  have hlt : ∀ {m f t : ℝ}, 0 < m → (t < m⁻¹ * f ↔ t * m < f) := fun hm => by
    rw [lt_inv_mul_iff₀ hm, mul_comm]
  rw [ofReal_inv_mul_lintegral hF hMF, ofReal_inv_mul_lintegral hG hMG,
    ofReal_inv_mul_lintegral hH hM, layercake (hF.const_mul _) nF, layercake (hG.const_mul _) nG,
    layercake (hH.const_mul _) nH, ← lintegral_add_left (measurable_meas_lt _),
    ← lintegral_const_mul _ (measurable_meas_lt _)]
  refine lintegral_mono_ae ((ae_restrict_iff' measurableSet_Ioi).2
    (Filter.Eventually.of_forall fun t ht => ?_))
  rw [mem_Ioi] at ht
  rcases lt_or_ge t 1 with ht1 | ht1
  · obtain ⟨x0, hx0⟩ := sF t ht1
    obtain ⟨y0, hy0⟩ := sG t ht1
    have hscale : volume ((fun w : ℝ => (1 / 2 : ℝ) * w) ⁻¹' {z | t < M⁻¹ * H z}) =
        2 * volume {z | t < M⁻¹ * H z} := by
      rw [Real.volume_preimage_mul_left (by norm_num)]
      norm_num
    rw [← hscale]
    refine (volume_add_le_volume_add (measurableSet_lt measurable_const (hF.const_mul _))
      (measurableSet_lt measurable_const (hG.const_mul _)) ⟨x0, (hlt hMF).2 hx0⟩
      ⟨y0, (hlt hMG).2 hy0⟩).trans (measure_mono ?_)
    rintro _ ⟨x, hx, y, hy, rfl⟩
    have hx1 : t * MF < F x := (hlt hMF).1 hx
    have hy1 : t * MG < G y := (hlt hMG).1 hy
    change t < M⁻¹ * H (1 / 2 * (x + y))
    rw [hlt hM, show 1 / 2 * (x + y) = (x + y) / 2 by ring]
    refine lt_of_pow_lt_pow_left₀ 2 (H0 _) ?_
    calc (t * M) ^ 2 = (t * MF) * (t * MG) := by rw [mul_pow, hMM]; ring
      _ < F x * G y := mul_lt_mul'' hx1 hy1 (by positivity) (by positivity)
      _ ≤ _ := h x y
  · have eF : {x | t < MF⁻¹ * F x} = ∅ := by
      ext x
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
      calc MF⁻¹ * F x ≤ MF⁻¹ * MF := mul_le_mul_of_nonneg_left (leF x) (inv_nonneg.2 hMF.le)
        _ = 1 := inv_mul_cancel₀ hMF.ne'
        _ ≤ t := ht1
    have eG : {x | t < MG⁻¹ * G x} = ∅ := by
      ext x
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
      calc MG⁻¹ * G x ≤ MG⁻¹ * MG := mul_le_mul_of_nonneg_left (leG x) (inv_nonneg.2 hMG.le)
        _ = 1 := inv_mul_cancel₀ hMG.ne'
        _ ≤ t := ht1
    rw [eF, eG, measure_empty, add_zero]
    exact zero_le

/-- **Prékopa–Leindler on the line** for exponents `1/2, 1/2` and a bounded integrable `H`. -/
theorem prekopaLeindler {F G H : ℝ → ℝ} (hF : Measurable F) (hG : Measurable G)
    (hH : Measurable H) (F0 : ∀ x, 0 ≤ F x) (G0 : ∀ x, 0 ≤ G x) (H0 : ∀ x, 0 ≤ H x) {K : ℝ}
    (hK : ∀ x, H x ≤ K) (h : ∀ x y, F x * G y ≤ H ((x + y) / 2) ^ 2)
    (hfin : ∫⁻ x, ENNReal.ofReal (H x) ≠ ⊤) :
    (∫⁻ x, ENNReal.ofReal (F x)) * (∫⁻ x, ENNReal.ofReal (G x)) ≤
      (∫⁻ x, ENNReal.ofReal (H x)) ^ 2 := by
  by_cases hF' : ∀ x, F x = 0
  · simp [hF']
  by_cases hG' : ∀ x, G x = 0
  · simp [hG']
  push Not at hF' hG'
  obtain ⟨x0, hx0⟩ := hF'
  obtain ⟨y0, hy0⟩ := hG'
  have px : 0 < F x0 := lt_of_le_of_ne (F0 x0) (Ne.symm hx0)
  have py : 0 < G y0 := lt_of_le_of_ne (G0 y0) (Ne.symm hy0)
  have hK2 : ∀ x y, F x * G y ≤ K ^ 2 := fun x y =>
    (h x y).trans (pow_le_pow_left₀ (H0 _) (hK _) 2)
  obtain ⟨MF, hMF, leF, sF⟩ := exists_sup (F := F) (K := K ^ 2 / G y0)
    (fun x => (le_div_iff₀ py).2 (hK2 x y0)) px
  obtain ⟨MG, hMG, leG, sG⟩ := exists_sup (F := G) (K := K ^ 2 / F x0)
    (fun y => (le_div_iff₀ px).2 (by rw [mul_comm]; exact hK2 x0 y)) py
  have hM : 0 < √(MF * MG) := Real.sqrt_pos.2 (mul_pos hMF hMG)
  have hMM : √(MF * MG) ^ 2 = MF * MG := Real.sq_sqrt (mul_pos hMF hMG).le
  have key := normalized_le hF hG hH F0 G0 H0 h hMF hMG hM hMM leF leG sF sG
  set M := √(MF * MG)
  set a := ∫⁻ x, ENNReal.ofReal (F x)
  set b := ∫⁻ x, ENNReal.ofReal (G x)
  set c := ∫⁻ x, ENNReal.ofReal (H x)
  have hR : 2 * (ENNReal.ofReal M⁻¹ * c) ≠ ⊤ :=
    ENNReal.mul_ne_top (by norm_num) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin)
  have fin : ∀ {m : ℝ} {d : ℝ≥0∞}, 0 < m → ENNReal.ofReal m⁻¹ * d ≠ ⊤ → d ≠ ⊤ := by
    intro m d hm hd hd'
    rw [hd', ENNReal.mul_top (by simpa using hm)] at hd
    exact hd rfl
  have ha : a ≠ ⊤ := fin hMF (ne_top_of_le_ne_top hR (le_self_add.trans key))
  have hb : b ≠ ⊤ := fin hMG (ne_top_of_le_ne_top hR (le_add_self.trans key))
  have key' : MF⁻¹ * a.toReal + MG⁻¹ * b.toReal ≤ 2 * (M⁻¹ * c.toReal) := by
    have := ENNReal.toReal_mono hR key
    rwa [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ha)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hb), ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.2 hMF.le),
      ENNReal.toReal_ofReal (inv_nonneg.2 hMG.le), ENNReal.toReal_ofReal (inv_nonneg.2 hM.le),
      ENNReal.toReal_ofNat] at this
  have hreal : a.toReal * b.toReal ≤ c.toReal ^ 2 := by
    have a0 : 0 ≤ a.toReal := ENNReal.toReal_nonneg
    have b0 : 0 ≤ b.toReal := ENNReal.toReal_nonneg
    set p := MF⁻¹ * a.toReal with hp
    set q := MG⁻¹ * b.toReal with hq
    set r := M⁻¹ * c.toReal with hr
    have p0 : 0 ≤ p := mul_nonneg (inv_nonneg.2 hMF.le) a0
    have q0 : 0 ≤ q := mul_nonneg (inv_nonneg.2 hMG.le) b0
    have hpq : p * q ≤ r ^ 2 := by nlinarith [sq_nonneg (p - q)]
    have ea : a.toReal = MF * p := by rw [hp]; field_simp
    have eb : b.toReal = MG * q := by rw [hq]; field_simp
    have ec : c.toReal = M * r := by rw [hr]; field_simp
    calc a.toReal * b.toReal = (MF * MG) * (p * q) := by rw [ea, eb]; ring
      _ ≤ (MF * MG) * r ^ 2 := mul_le_mul_of_nonneg_left hpq (mul_pos hMF hMG).le
      _ = c.toReal ^ 2 := by rw [ec, ← hMM]; ring
  rw [← ENNReal.ofReal_toReal ha, ← ENNReal.ofReal_toReal hb, ← ENNReal.ofReal_toReal hfin,
    ← ENNReal.ofReal_mul ENNReal.toReal_nonneg, ← ENNReal.ofReal_pow ENNReal.toReal_nonneg]
  exact ENNReal.ofReal_le_ofReal hreal

/-! ### Exponential coordinates on the half line -/

theorem lintegral_Ioi_eq_exp (g : ℝ → ℝ≥0∞) :
    ∫⁻ u in Ioi 0, g u = ∫⁻ x, ENNReal.ofReal (Real.exp x) * g (Real.exp x) := by
  have h := lintegral_image_eq_lintegral_abs_deriv_mul (s := univ) MeasurableSet.univ
    (f := Real.exp) (f' := Real.exp) (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt)
    Real.exp_injective.injOn g
  rw [image_univ, Real.range_exp, Measure.restrict_univ] at h
  simpa only [abs_of_pos (Real.exp_pos _)] using h

/-- The extremal profile `w √(1 - w²)` in the coordinate `w = eᶻ`. -/
def profile (z : ℝ) : ℝ := Real.exp z * √(1 - Real.exp z ^ 2)

theorem lintegral_sqrt : ∫⁻ w in Ioi (0 : ℝ), ENNReal.ofReal √(1 - w ^ 2) =
    ENNReal.ofReal (Real.pi / 4) := by
  have hc : Continuous fun w : ℝ => √(1 - w ^ 2) := by fun_prop
  have hsplit : ∫⁻ w in Ioi (0 : ℝ), ENNReal.ofReal √(1 - w ^ 2) =
      ∫⁻ w in Ioc (0 : ℝ) 1, ENNReal.ofReal √(1 - w ^ 2) := by
    rw [← Ioc_union_Ioi_eq_Ioi zero_le_one,
      lintegral_union measurableSet_Ioi (Ioc_disjoint_Ioi le_rfl)]
    have : ∫⁻ w in Ioi (1 : ℝ), ENNReal.ofReal √(1 - w ^ 2) = 0 := by
      rw [setLIntegral_congr_fun measurableSet_Ioi (g := fun _ => 0) fun w hw => ?_]
      · simp
      · have hw' : (1 : ℝ) < w := hw
        simp only [ENNReal.ofReal_eq_zero]
        rw [Real.sqrt_eq_zero_of_nonpos (by nlinarith)]
    rw [this, add_zero]
  have hval : ∫ w in (0 : ℝ)..1, √(1 - w ^ 2) = Real.pi / 4 := by
    have h1 := integral_sqrt_one_sub_sq
    have h2 : ∫ w in (-1 : ℝ)..0, √(1 - w ^ 2) = ∫ w in (0 : ℝ)..1, √(1 - w ^ 2) := by
      have := intervalIntegral.integral_comp_neg (a := 0) (b := 1) fun w : ℝ => √(1 - w ^ 2)
      simp only [neg_sq, neg_zero] at this
      exact this.symm
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := 0)
      (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _), h2] at h1
    linarith
  rw [hsplit, ← ofReal_integral_eq_lintegral_ofReal
    (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    (Filter.Eventually.of_forall fun _ => Real.sqrt_nonneg _),
    ← intervalIntegral.integral_of_le zero_le_one, hval]

theorem lintegral_profile : ∫⁻ z, ENNReal.ofReal (profile z) = ENNReal.ofReal (Real.pi / 4) := by
  rw [← lintegral_sqrt, lintegral_Ioi_eq_exp]
  refine lintegral_congr fun z => ?_
  rw [profile, ENNReal.ofReal_mul (Real.exp_pos z).le]

theorem profile_nonneg (z : ℝ) : 0 ≤ profile z :=
  mul_nonneg (Real.exp_pos z).le (Real.sqrt_nonneg _)

theorem profile_le_one (z : ℝ) : profile z ≤ 1 := by
  have h1 : 0 < Real.exp z := Real.exp_pos z
  rcases le_total (Real.exp z) 1 with h | h
  · have h2 : √(1 - Real.exp z ^ 2) ≤ 1 := Real.sqrt_le_one.2 (by nlinarith)
    exact (mul_le_mul h h2 (Real.sqrt_nonneg _) zero_le_one).trans_eq (one_mul 1)
  · rw [profile, Real.sqrt_eq_zero_of_nonpos (by nlinarith), mul_zero]
    exact zero_le_one

/-- **Quarter-plane inequality.** If `φ(u) ψ(y) ≤ 1 - u y` whenever `φ(u), ψ(y) > 0`, then
`∫φ · ∫ψ ≤ (π/4)²` over the half line. -/
theorem lintegral_mul_le {φ ψ : ℝ → ℝ} (hφ : Measurable φ) (hψ : Measurable ψ)
    (φ0 : ∀ u, 0 ≤ φ u) (ψ0 : ∀ y, 0 ≤ ψ y)
    (h : ∀ u y, 0 < u → 0 < y → 0 < φ u → 0 < ψ y → φ u * ψ y ≤ 1 - u * y) :
    (∫⁻ u in Ioi 0, ENNReal.ofReal (φ u)) * (∫⁻ y in Ioi 0, ENNReal.ofReal (ψ y)) ≤
      ENNReal.ofReal (Real.pi / 4) ^ 2 := by
  have e : ∀ f : ℝ → ℝ, ∫⁻ u in Ioi 0, ENNReal.ofReal (f u) =
      ∫⁻ x, ENNReal.ofReal (Real.exp x * f (Real.exp x)) := fun f => by
    rw [lintegral_Ioi_eq_exp]
    exact lintegral_congr fun x => (ENNReal.ofReal_mul (Real.exp_pos x).le).symm
  rw [e φ, e ψ, ← lintegral_profile]
  refine prekopaLeindler (Real.measurable_exp.mul (hφ.comp Real.measurable_exp))
    (Real.measurable_exp.mul (hψ.comp Real.measurable_exp)) (by unfold profile; fun_prop)
    (fun x => mul_nonneg (Real.exp_pos x).le (φ0 _))
    (fun x => mul_nonneg (Real.exp_pos x).le (ψ0 _))
    profile_nonneg profile_le_one (fun x y => ?_)
    (by rw [lintegral_profile]; exact ENNReal.ofReal_ne_top)
  have hu := Real.exp_pos x
  have hy := Real.exp_pos y
  have hw : Real.exp ((x + y) / 2) ^ 2 = Real.exp x * Real.exp y := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    push_cast
    ring
  rcases (φ0 (Real.exp x)).eq_or_lt with h1 | h1
  · rw [← h1, mul_zero, zero_mul]; positivity
  rcases (ψ0 (Real.exp y)).eq_or_lt with h2 | h2
  · rw [← h2, mul_zero, mul_zero]; positivity
  have h3 := h _ _ hu hy h1 h2
  have h4 : 0 ≤ 1 - Real.exp x * Real.exp y := (mul_pos h1 h2).le.trans h3
  rw [profile, mul_pow, hw, Real.sq_sqrt h4]
  calc Real.exp x * φ (Real.exp x) * (Real.exp y * ψ (Real.exp y)) =
      Real.exp x * Real.exp y * (φ (Real.exp x) * ψ (Real.exp y)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h3 (mul_pos hu hy).le

/-! ### Slices of a symmetric set and of its polar -/

theorem slice_le_sub {S : Set (ℝ × ℝ)} (hS : IsCompact S) {u : ℝ} (h : 0 < sliceLen S u) :
    ∃ a b, (u, a) ∈ S ∧ (u, b) ∈ S ∧ sliceLen S u ≤ b - a := by
  have hne := slice_nonempty_of_pos h
  have hc := isCompact_slice hS u
  refine ⟨sInf (slice S u), sSup (slice S u), hc.sInf_mem hne, hc.sSup_mem hne, ?_⟩
  have hsub : slice S u ⊆ Icc (sInf (slice S u)) (sSup (slice S u)) := fun t ht =>
    ⟨csInf_le hc.bddBelow ht, le_csSup hc.bddAbove ht⟩
  have h1 : sInf (slice S u) ≤ sSup (slice S u) := by
    obtain ⟨t, ht⟩ := hne
    exact (hsub ht).1.trans (hsub ht).2
  have h2 := ENNReal.toReal_mono (by simp) (measure_mono (μ := volume) hsub)
  rwa [Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)] at h2

/-- **Slices of a set and of its polar.** `C` is the polar with its coordinates exchanged. -/
theorem slice_pairing {A C : Set (ℝ × ℝ)} (hA : IsCompact A) (hC : IsCompact C)
    (h : ∀ p ∈ A, ∀ q ∈ C, |p.1 * q.2 + p.2 * q.1| ≤ 1) {u s : ℝ} (hu : 0 < sliceLen A u)
    (hs : 0 < sliceLen C s) (hu0 : 0 < u) (hs0 : 0 < s) :
    u * sliceLen C s + s * sliceLen A u ≤ 2 := by
  obtain ⟨a, b, ha, hb, hab⟩ := slice_le_sub hA hu
  obtain ⟨c, d, hc, hd, hcd⟩ := slice_le_sub hC hs
  have h1 := (abs_le.1 (h _ hb _ hd)).2
  have h2 := (abs_le.1 (h _ ha _ hc)).1
  simp only at h1 h2
  nlinarith [mul_le_mul_of_nonneg_left hab hs0.le, mul_le_mul_of_nonneg_left hcd hu0.le]

/-- A symmetric set has twice the area of its right half. -/
theorem volume_eq_two_mul {S : Set (ℝ × ℝ)} (hS : IsCompact S) (hs : ∀ p ∈ S, -p ∈ S) :
    volume S = 2 * ∫⁻ u in Ioi 0, ENNReal.ofReal (sliceLen S u) := by
  have hsym : ∀ u, sliceLen S (-u) = sliceLen S u := fun u => by
    have : slice S (-u) = Neg.neg ⁻¹' slice S u := by
      ext t
      constructor
      · intro ht
        have := hs _ ht
        simpa [slice] using this
      · intro ht
        have := hs _ ht
        simpa [slice] using this
    rw [sliceLen, this, Measure.measure_preimage_neg, sliceLen]
  have hneg : ∫⁻ u in Iio 0, ENNReal.ofReal (sliceLen S u) =
      ∫⁻ u in Ioi 0, ENNReal.ofReal (sliceLen S u) := by
    have h1 := (Measure.measurePreserving_neg (volume : Measure ℝ)).setLIntegral_comp_preimage
      (s := Ioi (0 : ℝ)) measurableSet_Ioi
      (measurable_sliceLen hS.measurableSet).ennreal_ofReal
    rw [← h1]
    simp only [hsym]
    congr 2
    ext u
    simp
  rw [volume_eq_lintegral_sliceLen hS, ← lintegral_add_compl _ (measurableSet_Iio (a := (0 : ℝ))),
    hneg, compl_Iio, setLIntegral_congr Ioi_ae_eq_Ici.symm, two_mul]

/-- **Blaschke–Santaló for compact symmetric sets in duality** (coordinates of `C` exchanged). -/
theorem santalo_prod {A C : Set (ℝ × ℝ)} (hA : IsCompact A) (hC : IsCompact C)
    (sA : ∀ p ∈ A, -p ∈ A) (sC : ∀ p ∈ C, -p ∈ C)
    (h : ∀ p ∈ A, ∀ q ∈ C, |p.1 * q.2 + p.2 * q.1| ≤ 1) :
    volume A * volume C ≤ ENNReal.ofReal (Real.pi ^ 2) := by
  have mf := measurable_sliceLen hA.measurableSet
  have mg := measurable_sliceLen hC.measurableSet
  set φ : ℝ → ℝ := fun u => sliceLen A u / 2 with hφ
  set L : ℝ → Set ℝ := fun y => {s | y < sliceLen C s / 2} with hL
  set ψ : ℝ → ℝ := fun y => ((volume.restrict (Ioi (0 : ℝ))) (L y)).toReal with hψ
  -- a level set of the slice function of `C` is bounded
  obtain ⟨R, hR⟩ := (hC.image continuous_fst).isBounded.subset_closedBall 0
  have hLR : ∀ y, 0 < y → L y ⊆ Icc (-R) R := fun y hy s hs => by
    have hs' : 0 < sliceLen C s := by
      have : y < sliceLen C s / 2 := hs
      linarith
    obtain ⟨t, ht⟩ := slice_nonempty_of_pos hs'
    have := hR ⟨(s, t), ht, rfl⟩
    rwa [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_le] at this
  have hfin : ∀ y, 0 < y → (volume.restrict (Ioi (0 : ℝ))) (L y) ≠ ⊤ := fun y hy =>
    ne_top_of_le_ne_top (by simp : volume (Icc (-R) R) ≠ ⊤)
      ((Measure.restrict_apply_le _ _).trans (measure_mono (hLR y hy)))
  have mL : ∀ y, MeasurableSet (L y) := fun y => measurableSet_lt measurable_const (mg.div_const _)
  have mψ : Measurable ψ := by
    refine Measurable.ennreal_toReal
      (Antitone.measurable fun s t hst => measure_mono fun x hx => ?_)
    exact lt_of_le_of_lt hst hx
  have key := lintegral_mul_le (φ := φ) (ψ := ψ) (mf.div_const _) mψ
    (fun u => div_nonneg (sliceLen_nonneg _ _) (by norm_num)) (fun _ => ENNReal.toReal_nonneg)
    fun u y hu hy h1 h2 => by
      have hfu : 0 < sliceLen A u := by
        have : 0 < sliceLen A u / 2 := h1
        linarith
      have hpos : 0 < (volume.restrict (Ioi (0 : ℝ))) (L y) :=
        (ENNReal.toReal_pos_iff.1 h2).1
      have hsub : L y ∩ Ioi 0 ⊆ Ioo 0 ((1 - u * y) / φ u) := fun s hs => by
        have hs1 : y < sliceLen C s / 2 := hs.1
        have hs2 : 0 < s := hs.2
        have hp := slice_pairing hA hC h hfu (by linarith) hu hs2
        refine ⟨hs2, (lt_div_iff₀ h1).2 ?_⟩
        simp only [hφ]
        nlinarith
      have hne : (L y ∩ Ioi 0).Nonempty := by
        rw [Measure.restrict_apply (mL y)] at hpos
        exact nonempty_of_measure_ne_zero hpos.ne'
      obtain ⟨s, hs⟩ := hne
      have h0 : 0 < (1 - u * y) / φ u := (hsub hs).1.trans (hsub hs).2
      have h3 : ψ y ≤ (1 - u * y) / φ u := by
        have := ENNReal.toReal_mono (by simp) (measure_mono (μ := volume) hsub)
        rw [Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal h0.le] at this
        simpa only [hψ, Measure.restrict_apply (mL y)] using this
      rw [mul_comm]
      exact (le_div_iff₀ h1).1 h3
  have eA : volume A = 4 * ∫⁻ u in Ioi 0, ENNReal.ofReal (φ u) := by
    rw [volume_eq_two_mul hA sA]
    have : ∀ u, ENNReal.ofReal (sliceLen A u) = 2 * ENNReal.ofReal (φ u) := fun u => by
      rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num)]
      congr 1
      simp only [hφ]
      ring
    simp only [this]
    rw [lintegral_const_mul _ (mf.div_const _).ennreal_ofReal, ← mul_assoc]
    congr 1
    norm_num
  have eC : volume C = 4 * ∫⁻ y in Ioi 0, ENNReal.ofReal (ψ y) := by
    rw [volume_eq_two_mul hC sC]
    have h1 : ∀ s, ENNReal.ofReal (sliceLen C s) = 2 * ENNReal.ofReal (sliceLen C s / 2) :=
      fun s => by
        rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num)]
        congr 1
        ring
    simp only [h1]
    rw [lintegral_const_mul _ (mg.div_const _).ennreal_ofReal, ← mul_assoc,
      lintegral_eq_lintegral_meas_lt (volume.restrict (Ioi 0))
        (Filter.Eventually.of_forall fun s => div_nonneg (sliceLen_nonneg C s) (by norm_num))
        (mg.div_const _).aemeasurable]
    congr 1
    · norm_num
    · refine setLIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
      exact (ENNReal.ofReal_toReal (hfin y hy)).symm
  rw [eA, eC]
  calc 4 * (∫⁻ u in Ioi 0, ENNReal.ofReal (φ u)) * (4 * ∫⁻ y in Ioi 0, ENNReal.ofReal (ψ y))
      = 16 * ((∫⁻ u in Ioi 0, ENNReal.ofReal (φ u)) * ∫⁻ y in Ioi 0, ENNReal.ofReal (ψ y)) := by
        ring
    _ ≤ 16 * ENNReal.ofReal (Real.pi / 4) ^ 2 := by gcongr
    _ = ENNReal.ofReal (Real.pi ^ 2) := by
        rw [← ENNReal.ofReal_pow (by positivity), show (16 : ℝ≥0∞) = ENNReal.ofReal 16 by simp,
          ← ENNReal.ofReal_mul (by norm_num)]
        congr 1
        ring

/-! ### The inequality for every planar set -/

theorem dot_comm (u v : Fin 2 → ℝ) : dot u v = dot v u := by
  simp only [dot]
  ring

/-- Exchange of the two coordinates. -/
def swapMap : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) := pairMap ![0, 1] ![1, 0]

theorem swapMap_apply (v : Fin 2 → ℝ) : swapMap v = ![v 1, v 0] := by
  simp [swapMap, pairMap_apply, dot]

theorem volume_image_swapMap (S : Set (Fin 2 → ℝ)) : volume (swapMap '' S) = volume S := by
  rw [swapMap, Measure.addHaar_image_linearMap, det_pairMap]
  simp [det2]

theorem santalo_of_isCompact {A C : Set (Fin 2 → ℝ)} (hA : IsCompact A) (hC : IsCompact C)
    (sA : ∀ v ∈ A, -v ∈ A) (sC : ∀ v ∈ C, -v ∈ C) (h : ∀ v ∈ A, ∀ w ∈ C, |dot v w| ≤ 1) :
    volume A * volume C ≤ ENNReal.ofReal (Real.pi ^ 2) := by
  have h1 := santalo_prod (hA.image continuous_e2)
    ((hC.image swapMap.continuous_of_finiteDimensional).image continuous_e2) ?_ ?_ ?_
  · rwa [volume_image_e2, volume_image_e2, volume_image_swapMap] at h1
  · rintro _ ⟨v, hv, rfl⟩
    exact ⟨-v, sA v hv, rfl⟩
  · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨swapMap (-v), ⟨-v, sC v hv, rfl⟩, by rw [map_neg]; rfl⟩
  · rintro _ ⟨v, hv, rfl⟩ _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    rw [swapMap_apply]
    exact h v hv w hw

theorem volume_eq_iSup (S : Set (Fin 2 → ℝ)) :
    volume S = ⨆ n : ℕ, volume (S ∩ Metric.closedBall 0 (n : ℝ)) := by
  have h : S = ⋃ n : ℕ, S ∩ Metric.closedBall 0 (n : ℝ) := by
    rw [← inter_iUnion, Metric.iUnion_closedBall_nat, inter_univ]
  conv_lhs => rw [h]
  exact Monotone.measure_iUnion fun m n hmn =>
    inter_subset_inter_right _ (Metric.closedBall_subset_closedBall (by exact_mod_cast hmn))

/-- **The Blaschke–Santaló inequality in the plane.** For every set `B ⊆ ℝ²`,
`λ(B) · λ(B°) ≤ π²`, where `B°` is the symmetric polar. -/
theorem santalo (B : Set (Fin 2 → ℝ)) :
    volume B * volume (polar B) ≤ ENNReal.ofReal (Real.pi ^ 2) := by
  have hBB : B ⊆ polar (polar B) := fun v hv w hw => by
    rw [dot_comm]
    exact hw v hv
  have hK : ∀ (C : Set (Fin 2 → ℝ)) (n : ℕ),
      IsCompact (polar C ∩ Metric.closedBall 0 (n : ℝ)) := fun C n =>
    (isCompact_closedBall _ _).inter_left (isClosed_polar C)
  have hs : ∀ (C : Set (Fin 2 → ℝ)) (n : ℕ), ∀ v ∈ polar C ∩ Metric.closedBall 0 (n : ℝ),
      -v ∈ polar C ∩ Metric.closedBall 0 (n : ℝ) := fun C n v hv => by
    refine ⟨neg_mem_polar hv.1, ?_⟩
    have := hv.2
    rw [mem_closedBall_zero_iff] at this ⊢
    rwa [norm_neg]
  calc volume B * volume (polar B) ≤ volume (polar (polar B)) * volume (polar B) := by gcongr
    _ ≤ _ := by
      rw [volume_eq_iSup (polar (polar B)), ENNReal.iSup_mul]
      refine iSup_le fun m => ?_
      rw [volume_eq_iSup (polar B), ENNReal.mul_iSup]
      refine iSup_le fun n => santalo_of_isCompact (hK _ m) (hK _ n) (hs _ m) (hs _ n) ?_
      intro v hv w hw
      rw [dot_comm]
      exact hv.1 w hw.1

end PlanarSantalo

end

end
