/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.FinslerAreaDensities
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The four-anchor inequality for the Holmes–Thompson area density

For covectors `a, b, c, d` in the dual unit ball `polar B` of a normed plane,

  `det(a, b) + det(b, c) + det(c, d) + det(a, d) ≤ λ(polar B) = π · HT(B)`

(`four_anchor_le_volume_polar`, `four_anchor_le_holmesThompson`). The Kuratowski bound uses one
pair of coordinates and gives `2 |det(a, b)| ≤ λ(polar B)`; four coordinates taken with the signs
of a cyclic quadrilateral give twice as many determinants for the same area. The constant is
sharp: for `a = (1, 1)`, `b = (0, 1)`, `c = (-1, 1)`, `d = (-1, 0)` and the square dual ball both
sides are `4`.

## Proof

Write `p = (a - c) / 2`, `q = (a + c) / 2`, `D = det(p, q)`, `b = β p + Y q`, `-d = X p + ξ q`.
The left side is `2 D (X + Y)`. In the coordinates `(s, t) ↦ s p + t q` the dual ball contains the
square `[-1, 1]²` and, when `X, Y ≥ 1` and `|β| ≤ 1`, four disjoint triangles over its sides
with apexes `±(X, ξ)`, `±(β, Y)`: total area `4 + 2 (X - 1) + 2 (Y - 1)`
(`octagon_le_volume`). All other positions reduce to this one or to three covectors
(`three_anchor_le`).
-/

open MeasureTheory Set PlanarPolar
open scoped Pointwise

@[expose] public section

noncomputable section

namespace FinslerFourAnchor

/-! ### Areas of the pieces -/

/-- The open triangle with base `{1} × (-1, 1)` and apex `(X, ξ)`. -/
def rightTri (X ξ : ℝ) : Set (ℝ × ℝ) :=
  regionBetween (fun s => -1 + (ξ + 1) * ((s - 1) / (X - 1)))
    (fun s => 1 + (ξ - 1) * ((s - 1) / (X - 1))) (Ioo 1 X)

theorem measurableSet_rightTri (X ξ : ℝ) : MeasurableSet (rightTri X ξ) :=
  measurableSet_regionBetween (by fun_prop) (by fun_prop) measurableSet_Ioo

theorem integral_width {X : ℝ} (hX : 1 < X) :
    ∫ s in (1 : ℝ)..X, (2 - 2 * ((s - 1) / (X - 1))) = X - 1 := by
  have h0 : X - 1 ≠ 0 := by linarith
  have hd : ∀ s ∈ uIcc 1 X, HasDerivAt (fun s => 2 * s - (s - 1) ^ 2 / (X - 1))
      (2 - 2 * ((s - 1) / (X - 1))) s := by
    intro s _
    have h1 : HasDerivAt (fun s : ℝ => (s - 1) ^ 2) (2 * (s - 1)) s := by
      simpa using ((hasDerivAt_id' s).sub_const 1).fun_pow 2
    have h2 := ((hasDerivAt_id' s).const_mul 2).fun_sub (h1.div_const (X - 1))
    exact h2.congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  field_simp
  ring

theorem volume_rightTri {X : ℝ} (hX : 1 ≤ X) (ξ : ℝ) :
    volume (rightTri X ξ) = ENNReal.ofReal (X - 1) := by
  rcases hX.eq_or_lt with rfl | hX
  · simp [rightTri, regionBetween]
  have hpos : 0 < X - 1 := by linarith
  rw [rightTri, Measure.volume_eq_prod, volume_regionBetween_eq_integral]
  · congr 1
    refine Eq.trans ?_ (integral_width hX)
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hX.le]
    refine intervalIntegral.integral_congr fun s _ => ?_
    simp only [Pi.sub_apply]
    ring
  · exact (Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioo_subset_Icc_self
  · exact (Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioo_subset_Icc_self
  · exact measurableSet_Ioo
  · intro s hs
    have h1 : (s - 1) / (X - 1) ≤ 1 := by
      rw [div_le_one hpos]; linarith [hs.2]
    nlinarith

theorem volume_square :
    volume (Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1) = ENNReal.ofReal 4 := by
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo,
    ← ENNReal.ofReal_mul (by norm_num)]
  norm_num

theorem volume_neg_set (S : Set (ℝ × ℝ)) : volume (-S) = volume S := by
  have h := ((Measure.measurePreserving_neg (volume : Measure ℝ)).prod
    (Measure.measurePreserving_neg (volume : Measure ℝ)))
  exact h.measure_preimage_equiv (f := (MeasurableEquiv.neg ℝ).prodCongr (MeasurableEquiv.neg ℝ)) S

/-- The square with triangles over its four sides. -/
def star (X ξ β Y : ℝ) : Set (ℝ × ℝ) :=
  ((Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1) ∪ (rightTri X ξ ∪ -rightTri X ξ)) ∪
    (Prod.swap ⁻¹' rightTri Y β ∪ -(Prod.swap ⁻¹' rightTri Y β))

theorem fst_gt_of_mem {X ξ : ℝ} {z : ℝ × ℝ} (hz : z ∈ rightTri X ξ) : 1 < z.1 := hz.1.1

theorem abs_snd_le_of_mem {Y β : ℝ} (hβ : |β| ≤ 1) {z : ℝ × ℝ} (hz : z ∈ rightTri Y β) :
    |z.2| ≤ 1 := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hz
  have hY : 0 < Y - 1 := by linarith
  have hb := abs_le.1 hβ
  have l0 : 0 ≤ (z.1 - 1) / (Y - 1) := div_nonneg (by linarith) hY.le
  simp only at h3 h4
  exact abs_le.2 ⟨by nlinarith, by nlinarith⟩

theorem volume_star {X ξ β Y : ℝ} (hX : 1 ≤ X) (hY : 1 ≤ Y) (hβ : |β| ≤ 1) :
    volume (star X ξ β Y) = ENNReal.ofReal (2 * (X + Y)) := by
  have mR := measurableSet_rightTri X ξ
  have mT : MeasurableSet (Prod.swap ⁻¹' rightTri Y β) :=
    measurable_swap (measurableSet_rightTri Y β)
  have vT : volume (Prod.swap ⁻¹' rightTri Y β) = ENNReal.ofReal (Y - 1) := by
    rw [← volume_rightTri hY β]
    exact Measure.measurePreserving_swap.measure_preimage
      (measurableSet_rightTri Y β).nullMeasurableSet
  have dR : Disjoint (rightTri X ξ) (-rightTri X ξ) := by
    refine Set.disjoint_left.2 fun z h1 h2 => ?_
    have a := fst_gt_of_mem h1
    have b := fst_gt_of_mem (Set.mem_neg.1 h2)
    simp only [Prod.fst_neg] at b
    linarith
  have dT : Disjoint (Prod.swap ⁻¹' rightTri Y β) (-(Prod.swap ⁻¹' rightTri Y β)) := by
    refine Set.disjoint_left.2 fun z h1 h2 => ?_
    have a := fst_gt_of_mem (mem_preimage.1 h1)
    have b := fst_gt_of_mem (mem_preimage.1 (Set.mem_neg.1 h2))
    simp only [Prod.fst_swap, Prod.snd_neg] at a b
    linarith
  have dS : Disjoint (Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1) (rightTri X ξ ∪ -rightTri X ξ) := by
    refine Set.disjoint_left.2 fun z h1 h2 => ?_
    have a := (mem_prod.1 h1).1
    rcases h2 with h2 | h2
    · have b := fst_gt_of_mem h2
      linarith [a.2]
    · have b := fst_gt_of_mem (Set.mem_neg.1 h2)
      simp only [Prod.fst_neg] at b
      linarith [a.1]
  have dU : Disjoint ((Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1) ∪ (rightTri X ξ ∪ -rightTri X ξ))
      (Prod.swap ⁻¹' rightTri Y β ∪ -(Prod.swap ⁻¹' rightTri Y β)) := by
    refine Set.disjoint_left.2 fun z h1 h2 => ?_
    have key : |z.1| ≤ 1 ∧ 1 < |z.2| := by
      rcases h2 with h2 | h2
      · have a := fst_gt_of_mem (mem_preimage.1 h2)
        have b := abs_snd_le_of_mem hβ (mem_preimage.1 h2)
        exact ⟨b, lt_of_lt_of_le a (le_abs_self _)⟩
      · have a := fst_gt_of_mem (mem_preimage.1 (Set.mem_neg.1 h2))
        have b := abs_snd_le_of_mem hβ (mem_preimage.1 (Set.mem_neg.1 h2))
        simp only [Prod.fst_swap, Prod.snd_swap, Prod.snd_neg, Prod.fst_neg, abs_neg] at a b
        exact ⟨b, lt_of_lt_of_le a (neg_le_abs _)⟩
    have k1 := abs_le.1 key.1
    rcases h1 with h1 | h1 | h1
    · have a := (mem_prod.1 h1).2
      exact absurd (abs_lt.2 ⟨a.1, a.2⟩) (not_lt.2 key.2.le)
    · linarith [fst_gt_of_mem h1]
    · have b := fst_gt_of_mem (Set.mem_neg.1 h1)
      simp only [Prod.fst_neg] at b
      linarith
  rw [star, measure_union dU (mT.union mT.neg), measure_union dS (mR.union mR.neg),
    measure_union dR mR.neg, measure_union dT mT.neg, volume_neg_set, volume_neg_set,
    vT, volume_rightTri hX, volume_square, ← ENNReal.ofReal_add (by linarith) (by linarith),
    ← ENNReal.ofReal_add (by linarith) (by linarith),
    ← ENNReal.ofReal_add (by linarith) (by linarith),
    ← ENNReal.ofReal_add (by linarith) (by linarith)]
  congr 1
  ring

/-! ### The dual ball contains the pieces -/

theorem comb_mem_polar {B : Set (Fin 2 → ℝ)} {u v w : Fin 2 → ℝ} (hu : u ∈ polar B)
    (hv : v ∈ polar B) (hw : w ∈ polar B) {r s t : ℝ} (h : |r| + |s| + |t| ≤ 1) :
    (fun i => r * u i + s * v i + t * w i) ∈ polar B := by
  intro x hx
  have h1 := hu x hx
  have h2 := hv x hx
  have h3 := hw x hx
  have e : dot x (fun i => r * u i + s * v i + t * w i) =
      r * dot x u + s * dot x v + t * dot x w := by simp only [dot]; ring
  rw [e]
  calc |r * dot x u + s * dot x v + t * dot x w|
      ≤ |r * dot x u| + |s * dot x v| + |t * dot x w| := abs_add_three _ _ _
    _ = |r| * |dot x u| + |s| * |dot x v| + |t| * |dot x w| := by simp only [abs_mul]
    _ ≤ |r| * 1 + |s| * 1 + |t| * 1 := by gcongr
    _ ≤ 1 := by linarith

theorem rightTri_mem_polar {B : Set (Fin 2 → ℝ)} {p q : Fin 2 → ℝ} {X ξ : ℝ}
    (ha : (fun i => p i + q i) ∈ polar B) (hc : (fun i => p i - q i) ∈ polar B)
    (hd : (fun i => X * p i + ξ * q i) ∈ polar B) {z : ℝ × ℝ} (hz : z ∈ rightTri X ξ) :
    (fun i => z.1 * p i + z.2 * q i) ∈ polar B := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hz
  have hX : 0 < X - 1 := by linarith
  simp only at h3 h4
  set l := (z.1 - 1) / (X - 1) with hl
  have l0 : 0 ≤ l := div_nonneg (by linarith) hX.le
  have hl1 : l * (X - 1) = z.1 - 1 := by rw [hl]; field_simp
  have hm := comb_mem_polar hd ha hc (r := l) (s := (1 - l + (z.2 - l * ξ)) / 2)
    (t := (1 - l - (z.2 - l * ξ)) / 2) (by
      rw [abs_of_nonneg l0, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      linarith)
  convert hm using 2 with i
  have : z.1 = l * (X - 1) + 1 := by linarith
  rw [this]
  ring

/-- The linear map `(s, t) ↦ s p + t q`. -/
def frame (p q : Fin 2 → ℝ) : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
  Matrix.toLin' !![p 0, q 0; p 1, q 1]

theorem frame_apply (p q x : Fin 2 → ℝ) : frame p q x = fun i => x 0 * p i + x 1 * q i := by
  ext i
  fin_cases i <;> simp [frame, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

theorem det_frame (p q : Fin 2 → ℝ) : LinearMap.det (frame p q) = det2 p q := by
  rw [frame, LinearMap.det_toLin', Matrix.det_fin_two_of, det2]
  ring

/-- If a planar region, read in the frame `(p, q)`, lies in the dual ball, its area times
`|det(p, q)|` is at most the area of the dual ball. -/
theorem volume_mul_le_of_frame {B : Set (Fin 2 → ℝ)} {p q : Fin 2 → ℝ} {S : Set (ℝ × ℝ)}
    (h : ∀ z ∈ S, (fun i => z.1 * p i + z.2 * q i) ∈ polar B) :
    volume S * ENNReal.ofReal |det2 p q| ≤ volume (polar B) := by
  rcases eq_or_ne (det2 p q) 0 with h0 | h0
  · simp [h0]
  have hS : volume S ≤ volume (frame p q ⁻¹' polar B) := by
    rw [← (volume_preserving_finTwoArrow ℝ).measure_preimage_equiv S]
    refine measure_mono fun x hx => ?_
    have := h _ (mem_preimage.1 hx)
    simp only [MeasurableEquiv.finTwoArrow_apply] at this
    rw [mem_preimage, frame_apply]
    exact this
  rw [Measure.addHaar_preimage_linearMap _ (by rw [det_frame]; exact h0), det_frame] at hS
  calc volume S * ENNReal.ofReal |det2 p q|
      ≤ ENNReal.ofReal |(det2 p q)⁻¹| * volume (polar B) * ENNReal.ofReal |det2 p q| := by gcongr
    _ = ENNReal.ofReal (|(det2 p q)⁻¹| * |det2 p q|) * volume (polar B) := by
        rw [ENNReal.ofReal_mul (abs_nonneg _)]; ring
    _ = volume (polar B) := by
        rw [← abs_mul, inv_mul_cancel₀ h0]; simp

/-- **Octagon lemma.** The dual ball containing `±(p + q)`, `±(q - p)`, `±(β p + Y q)`,
`±(X p + ξ q)` with `X, Y ≥ 1` and `|β| ≤ 1` has area at least `2 (X + Y) |det(p, q)|`. -/
theorem octagon_le_volume {B : Set (Fin 2 → ℝ)} {p q : Fin 2 → ℝ} {X Y β ξ : ℝ}
    (ha : (fun i => p i + q i) ∈ polar B) (hc : (fun i => q i - p i) ∈ polar B)
    (hb : (fun i => β * p i + Y * q i) ∈ polar B) (hd : (fun i => X * p i + ξ * q i) ∈ polar B)
    (hX : 1 ≤ X) (hY : 1 ≤ Y) (hβ : |β| ≤ 1) :
    ENNReal.ofReal (2 * (X + Y) * |det2 p q|) ≤ volume (polar B) := by
  have hc' : (fun i => p i - q i) ∈ polar B := by
    have := neg_mem_polar hc
    convert this using 1
    ext i; simp
  have ha' : (fun i => q i + p i) ∈ polar B := by simpa only [add_comm] using ha
  have hb' : (fun i => Y * q i + β * p i) ∈ polar B := by simpa only [add_comm] using hb
  have hR : ∀ z ∈ rightTri X ξ, (fun i => z.1 * p i + z.2 * q i) ∈ polar B :=
    fun z hz => rightTri_mem_polar ha hc' hd hz
  have hT : ∀ z ∈ Prod.swap ⁻¹' rightTri Y β, (fun i => z.1 * p i + z.2 * q i) ∈ polar B := by
    intro z hz
    have := rightTri_mem_polar ha' hc hb' (mem_preimage.1 hz)
    simpa only [Prod.fst_swap, Prod.snd_swap, add_comm] using this
  have hneg : ∀ {S : Set (ℝ × ℝ)}, (∀ z ∈ S, (fun i => z.1 * p i + z.2 * q i) ∈ polar B) →
      ∀ z ∈ -S, (fun i => z.1 * p i + z.2 * q i) ∈ polar B := by
    intro S hS z hz
    have := neg_mem_polar (hS _ (Set.mem_neg.1 hz))
    convert this using 1
    ext i; simp only [Prod.fst_neg, Prod.snd_neg, Pi.neg_apply]; ring
  have hSq : ∀ z ∈ Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1,
      (fun i => z.1 * p i + z.2 * q i) ∈ polar B := by
    intro z hz
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := mem_prod.1 hz
    have hm := comb_mem_polar ha hc ha (r := (z.1 + z.2) / 2) (s := (z.2 - z.1) / 2) (t := 0) (by
      rw [abs_zero, add_zero]
      rcases abs_cases ((z.1 + z.2) / 2) with ⟨h, -⟩ | ⟨h, -⟩ <;>
      rcases abs_cases ((z.2 - z.1) / 2) with ⟨h', -⟩ | ⟨h', -⟩ <;>
      · rw [h, h']; linarith)
    convert hm using 2 with i
    ring
  have hall : ∀ z ∈ star X ξ β Y, (fun i => z.1 * p i + z.2 * q i) ∈ polar B := by
    rintro z ((h | h | h) | h | h)
    · exact hSq z h
    · exact hR z h
    · exact hneg hR z h
    · exact hT z h
    · exact hneg hT z h
  have := volume_mul_le_of_frame hall
  rw [volume_star hX hY hβ, ← ENNReal.ofReal_mul (by linarith)] at this
  exact this

/-! ### Three and four covectors -/

section Covectors

variable {B : Set (Fin 2 → ℝ)}

/-- Real-valued form of `two_abs_det_le_volume_polar`. -/
theorem two_abs_det_le {a b : Fin 2 → ℝ} (ha : a ∈ polar B) (hb : b ∈ polar B)
    (hfin : volume (polar B) ≠ ⊤) : 2 * |det2 a b| ≤ (volume (polar B)).toReal := by
  have h := ENNReal.toReal_mono hfin (two_abs_det_le_volume_polar ha hb)
  rwa [ENNReal.toReal_ofReal (by positivity)] at h

/-- Real-valued form of `octagon_le_volume`. -/
theorem octagon_le {p q : Fin 2 → ℝ} {X Y β ξ : ℝ}
    (ha : (fun i => p i + q i) ∈ polar B) (hc : (fun i => q i - p i) ∈ polar B)
    (hb : (fun i => β * p i + Y * q i) ∈ polar B) (hd : (fun i => X * p i + ξ * q i) ∈ polar B)
    (hX : 1 ≤ X) (hY : 1 ≤ Y) (hβ : |β| ≤ 1) (hfin : volume (polar B) ≠ ⊤) :
    2 * (X + Y) * |det2 p q| ≤ (volume (polar B)).toReal := by
  have h := ENNReal.toReal_mono hfin (octagon_le_volume ha hc hb hd hX hY hβ)
  have h0 : 0 ≤ 2 * (X + Y) * |det2 p q| := by
    have := abs_nonneg (det2 p q); positivity
  rwa [ENNReal.toReal_ofReal h0] at h

/-- Cramer's rule in the frame `(p, q)`. -/
theorem cramer {p q : Fin 2 → ℝ} (h : det2 p q ≠ 0) (v : Fin 2 → ℝ) :
    (fun i => det2 v q / det2 p q * p i + det2 p v / det2 p q * q i) = v := by
  ext i
  have : (det2 v q * p i + det2 p v * q i) / det2 p q = v i := by
    rw [div_eq_iff h]
    fin_cases i <;> simp only [det2, Fin.zero_eta, Fin.mk_one] <;> ring
  rw [← this]
  ring

/-- **Three covectors**: `det(x, y) + det(y, z) + det(x, z) ≤ λ(polar B)`. -/
theorem three_anchor_le {x y z : Fin 2 → ℝ} (hx : x ∈ polar B) (hy : y ∈ polar B)
    (hz : z ∈ polar B) (hfin : volume (polar B) ≠ ⊤) :
    det2 x y + det2 y z + det2 x z ≤ (volume (polar B)).toReal := by
  set V := (volume (polar B)).toReal with hV
  set p : Fin 2 → ℝ := fun i => (x i - z i) / 2 with hp
  set q : Fin 2 → ℝ := fun i => (x i + z i) / 2 with hq
  have hpm : p ∈ polar B := by
    have := comb_mem_polar hx hz hx (r := 1 / 2) (s := -(1 / 2)) (t := 0) (by norm_num [abs_div])
    convert this using 1
    ext i; simp only [hp]; ring
  have hxz : det2 x z = 2 * det2 p q := by simp only [det2, hp, hq]; ring
  have hxy : det2 x y = det2 p y - det2 y q := by simp only [det2, hp, hq]; ring
  have hyz : det2 y z = det2 y q + det2 p y := by simp only [det2, hp, hq]; ring
  have f1 := two_abs_det_le hx hz hfin
  have f2 := two_abs_det_le hx hy hfin
  have f3 := two_abs_det_le hy hz hfin
  have f4 := two_abs_det_le hpm hy hfin
  rcases le_or_gt (det2 p q) 0 with hD | hD
  · have := le_abs_self (det2 p y)
    linarith
  · have hne : det2 p q ≠ 0 := hD.ne'
    set D := det2 p q with hDdef
    set Y := det2 p y / D with hY
    set β := det2 y q / D with hβ
    have eY : det2 p y = Y * D := by rw [hY]; field_simp
    have eβ : det2 y q = β * D := by rw [hβ]; field_simp
    rw [hxy, hyz, hxz, eY, eβ]
    rw [hxz] at f1
    rw [hxy, eY, eβ] at f2
    rw [hyz, eY, eβ] at f3
    have g1 := le_abs_self (2 * D)
    have g2 := le_abs_self (Y * D - β * D)
    have g3 := le_abs_self (β * D + Y * D)
    rcases le_or_gt Y 1 with h1 | h1
    · nlinarith
    · rcases le_or_gt |β| 1 with h2 | h2
      · have hx' : (fun i => p i + q i) ∈ polar B := by
          convert hx using 1; ext i; simp only [hp, hq]; ring
        have hz' : (fun i => q i - p i) ∈ polar B := by
          convert hz using 1; ext i; simp only [hp, hq]; ring
        have hy' : (fun i => β * p i + Y * q i) ∈ polar B := by
          rw [hβ, hY, hDdef, cramer hne]; exact hy
        have hp' : (fun i => (1 : ℝ) * p i + 0 * q i) ∈ polar B := by
          simpa only [one_mul, zero_mul, add_zero] using hpm
        have := octagon_le hx' hz' hy' hp' le_rfl h1.le h2 hfin
        rw [abs_of_pos hD] at this
        linarith
      · rcases lt_abs.1 h2 with h2 | h2 <;> nlinarith

/-- The real arithmetic behind `four_anchor_frame`, normalised by `det(p, q)`: `v` is the area of
the dual ball in units of `det(p, q)`, `b = β p + Y q` and `-d = X p + ξ q`. -/
theorem frame_arith {v X Y β ξ : ℝ} (g2 : 2 * (Y - β) ≤ v) (g3 : 2 * (β + Y) ≤ v)
    (g4 : 2 * (X - ξ) ≤ v) (g5 : 2 * (X + ξ) ≤ v) (t1 : 2 * Y + 2 ≤ v) (t2 : 2 * X + 2 ≤ v)
    (t3 : β + Y + (X + ξ) + (X * Y - β * ξ) ≤ v) (t4 : Y - β + (X * Y - β * ξ) + (X - ξ) ≤ v)
    (o : 1 ≤ X → 1 ≤ Y → (|β| ≤ 1 ∨ |ξ| ≤ 1) → 2 * (X + Y) ≤ v) : 2 * (X + Y) ≤ v := by
  rcases lt_or_ge X 1 with hX1 | hX1
  · linarith
  rcases lt_or_ge Y 1 with hY1 | hY1
  · linarith
  rcases le_or_gt |β| 1 with hb1 | hb1
  · exact o hX1 hY1 (Or.inl hb1)
  rcases le_or_gt |ξ| 1 with hx1 | hx1
  · exact o hX1 hY1 (Or.inr hx1)
  rcases le_or_gt X |β| with hbX | hbX
  · rcases le_abs.1 hbX with h | h <;> linarith
  rcases le_or_gt Y |ξ| with hxY | hxY
  · rcases le_abs.1 hxY with h | h <;> linarith
  have hXY : 0 ≤ (X - 1) * (Y - 1) := mul_nonneg (by linarith) (by linarith)
  have bx := abs_lt.1 hbX
  have xy := abs_lt.1 hxY
  rcases lt_abs.1 hb1 with h1 | h1
  · have key : (β - 1) * (ξ - 1) ≤ (X - 1) * (Y - 1) := by
      rcases lt_abs.1 hx1 with h2 | h2
      · exact mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
      · have := mul_nonneg (show 0 ≤ β - 1 by linarith) (show 0 ≤ 1 - ξ by linarith)
        linarith
    linarith
  · have key : (β + 1) * (ξ + 1) ≤ (X - 1) * (Y - 1) := by
      rcases lt_abs.1 hx1 with h2 | h2
      · have := mul_nonneg (show 0 ≤ -(β + 1) by linarith) (show 0 ≤ ξ + 1 by linarith)
        linarith
      · have := mul_le_mul (show -(β + 1) ≤ X - 1 by linarith) (show -(ξ + 1) ≤ Y - 1 by linarith)
          (by linarith) (by linarith)
        linarith
    linarith

/-- The four-anchor inequality in a positively oriented frame, with coordinates
`b = β p + Y q` and `e = -d = X p + ξ q`. -/
theorem four_anchor_coords {p q : Fin 2 → ℝ} {X Y β ξ : ℝ} (hD : 0 < det2 p q)
    (ha : (fun i => p i + q i) ∈ polar B) (hc : (fun i => q i - p i) ∈ polar B)
    (hb : (fun i => β * p i + Y * q i) ∈ polar B) (he : (fun i => X * p i + ξ * q i) ∈ polar B)
    (hfin : volume (polar B) ≠ ⊤) :
    2 * (X + Y) * det2 p q ≤ (volume (polar B)).toReal := by
  have hc' : (fun i => p i - q i) ∈ polar B := by
    convert neg_mem_polar hc using 1
    ext i; simp
  have hd : (fun i => -(X * p i + ξ * q i)) ∈ polar B := neg_mem_polar he
  obtain ⟨v, hv⟩ : ∃ v, (volume (polar B)).toReal = v * det2 p q :=
    ⟨(volume (polar B)).toReal / det2 p q, by field_simp⟩
  have cancel : ∀ {x : ℝ} {y : ℝ}, y ≤ (volume (polar B)).toReal → y = x * det2 p q → x ≤ v := by
    intro x y h e
    rw [hv, e] at h
    exact le_of_mul_le_mul_right h hD
  have dbl : ∀ {x y : Fin 2 → ℝ}, x ∈ polar B → y ∈ polar B →
      2 * det2 x y ≤ (volume (polar B)).toReal := by
    intro x y hx hy
    linarith [le_abs_self (det2 x y), two_abs_det_le hx hy hfin]
  rw [hv]
  refine mul_le_mul_of_nonneg_right ?_ hD.le
  refine frame_arith (β := β) (ξ := ξ) (cancel (dbl ha hb) ?_)
    (cancel (dbl hb hc) ?_) (cancel (dbl he ha) ?_) (cancel (dbl hc' he) ?_)
    (cancel (three_anchor_le ha hb hc hfin) ?_) (cancel (three_anchor_le hc' he ha hfin) ?_)
    (cancel (three_anchor_le hb hc hd hfin) ?_) (cancel (three_anchor_le ha hb hd hfin) ?_) ?_
  iterate 8 · simp only [det2]; ring
  intro hX hY h
  rcases h with h | h
  · refine cancel (octagon_le ha hc hb he hX hY h hfin) ?_
    rw [abs_of_pos hD]
  · have ha' : (fun i => q i + p i) ∈ polar B := by simpa only [add_comm] using ha
    have he' : (fun i => ξ * q i + X * p i) ∈ polar B := by simpa only [add_comm] using he
    have hb' : (fun i => Y * q i + β * p i) ∈ polar B := by simpa only [add_comm] using hb
    refine cancel (octagon_le ha' hc' he' hb' hY hX h hfin) ?_
    rw [show det2 q p = -det2 p q by simp only [det2]; ring, abs_neg, abs_of_pos hD]
    ring

/-- The four-anchor inequality in a positively oriented frame: with `a = p + q`, `c = q - p` and
`e = -d`, the sum of four determinants is `2 det(p, b) + 2 det(e, q)`. -/
theorem four_anchor_frame {p q b e : Fin 2 → ℝ} (hD : 0 < det2 p q)
    (ha : (fun i => p i + q i) ∈ polar B) (hc : (fun i => q i - p i) ∈ polar B)
    (hb : b ∈ polar B) (he : e ∈ polar B) (hfin : volume (polar B) ≠ ⊤) :
    2 * det2 p b + 2 * det2 e q ≤ (volume (polar B)).toReal := by
  have hne : det2 p q ≠ 0 := hD.ne'
  have h := four_anchor_coords (X := det2 e q / det2 p q) (ξ := det2 p e / det2 p q)
    (β := det2 b q / det2 p q) (Y := det2 p b / det2 p q) hD ha hc
    (by rw [cramer hne]; exact hb) (by rw [cramer hne]; exact he) hfin
  have e1 : 2 * (det2 e q / det2 p q + det2 p b / det2 p q) * det2 p q =
      2 * det2 p b + 2 * det2 e q := by
    field_simp
    ring
  rwa [e1] at h

/-- **The four-anchor inequality**, real-valued form. -/
theorem four_anchor_le {a b c d : Fin 2 → ℝ} (ha : a ∈ polar B) (hb : b ∈ polar B)
    (hc : c ∈ polar B) (hd : d ∈ polar B) (hfin : volume (polar B) ≠ ⊤) :
    det2 a b + det2 b c + det2 c d + det2 a d ≤ (volume (polar B)).toReal := by
  set p : Fin 2 → ℝ := fun i => (a i - c i) / 2 with hp
  set q : Fin 2 → ℝ := fun i => (a i + c i) / 2 with hq
  have ha' : (fun i => p i + q i) ∈ polar B := by
    convert ha using 1; ext i; simp only [hp, hq]; ring
  have hc' : (fun i => q i - p i) ∈ polar B := by
    convert hc using 1; ext i; simp only [hp, hq]; ring
  rcases lt_trichotomy (det2 p q) 0 with hD | hD | hD
  · have hD' : 0 < det2 q p := by
      have : det2 q p = -det2 p q := by simp only [det2]; ring
      linarith
    have h1 : (fun i => q i + p i) ∈ polar B := by simpa only [add_comm] using ha'
    have h2 : (fun i => p i - q i) ∈ polar B := by
      convert neg_mem_polar hc' using 1; ext i; simp
    have h := four_anchor_frame hD' h1 h2 hd (neg_mem_polar hb) hfin
    have e : 2 * det2 q d + 2 * det2 (-b) p =
        det2 a b + det2 b c + det2 c d + det2 a d := by
      simp only [det2, hp, hq, Pi.neg_apply]; ring
    linarith
  · set V := (volume (polar B)).toReal with hV
    have hac : det2 a c = 0 := by
      have : det2 a c = 2 * det2 p q := by simp only [det2, hp, hq]; ring
      rw [this, hD, mul_zero]
    have pl : det2 a b * det2 c d + det2 b c * det2 a d = 0 := by
      have : det2 a b * det2 c d + det2 b c * det2 a d = det2 a c * det2 b d := by
        simp only [det2]; ring
      rw [this, hac, zero_mul]
    have g1 := (abs_le.1 (show |det2 a b| ≤ V / 2 by linarith [two_abs_det_le ha hb hfin]))
    have g2 := (abs_le.1 (show |det2 b c| ≤ V / 2 by linarith [two_abs_det_le hb hc hfin]))
    have g3 := (abs_le.1 (show |det2 c d| ≤ V / 2 by linarith [two_abs_det_le hc hd hfin]))
    have g4 := (abs_le.1 (show |det2 a d| ≤ V / 2 by linarith [two_abs_det_le ha hd hfin]))
    have hV0 : 0 ≤ V := ENNReal.toReal_nonneg
    rcases hV0.eq_or_lt with h0 | h0
    · linarith
    · have m1 := mul_nonneg (sub_nonneg.2 g1.2) (sub_nonneg.2 g3.2)
      have m2 := mul_nonneg (sub_nonneg.2 g2.2) (sub_nonneg.2 g4.2)
      have : 0 ≤ V / 2 * (V - (det2 a b + det2 b c + det2 c d + det2 a d)) := by nlinarith
      have := nonneg_of_mul_nonneg_right this (by linarith)
      linarith
  · have h := four_anchor_frame hD ha' hc' hb (neg_mem_polar hd) hfin
    have e : 2 * det2 p b + 2 * det2 (-d) q =
        det2 a b + det2 b c + det2 c d + det2 a d := by
      simp only [det2, hp, hq, Pi.neg_apply]; ring
    linarith

/-- **The four-anchor inequality**, as a lower bound for the measure of the dual ball. -/
theorem four_anchor_le_volume_polar {a b c d : Fin 2 → ℝ} (ha : a ∈ polar B)
    (hb : b ∈ polar B) (hc : c ∈ polar B) (hd : d ∈ polar B) :
    ENNReal.ofReal (det2 a b + det2 b c + det2 c d + det2 a d) ≤ volume (polar B) := by
  rcases eq_or_ne (volume (polar B)) ⊤ with h | h
  · rw [h]; exact le_top
  · exact ENNReal.ofReal_le_of_le_toReal (four_anchor_le ha hb hc hd h)

/-- **The four-anchor inequality for the Holmes–Thompson density.** -/
theorem four_anchor_le_holmesThompson {a b c d : Fin 2 → ℝ} (ha : a ∈ polar B)
    (hb : b ∈ polar B) (hc : c ∈ polar B) (hd : d ∈ polar B) (hfin : volume (polar B) ≠ ⊤) :
    det2 a b + det2 b c + det2 c d + det2 a d ≤
      Real.pi * FinslerArea.holmesThompsonDensity B := by
  have h := four_anchor_le ha hb hc hd hfin
  unfold FinslerArea.holmesThompsonDensity
  rwa [mul_div_cancel₀ _ Real.pi_ne_zero]

end Covectors

end FinslerFourAnchor

end

end
