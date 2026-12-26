/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.SurfaceOrientation
public import GromovFillingArea.BoxStokes
public import GromovFillingArea.ChartStokes
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Geometry.Manifold.Riemannian.Basic

/-!
# The flat Möbius band as a surface

The Möbius band is the strip `[0, π] × ℝ` modulo the glide reflection `(s, x) ↦ (π - s, x + π)`.
Its boundary is one circle, the image of the line `s = 0`, of length `2π`.

We realize it as the set `Band` of the points `emb s x = (exp (2ix), (π/2 - s) exp (ix))` in `ℂ²`,
which gives a compact Hausdorff space. The charts `chart a` are the inverses of the quotient map
`proj` on the half-open strips `s < π`, `|x - a| < π/2`. All coordinate changes are powers of the
glide reflection (`change_eventuallyEq`), so `Band` is a `C¹` surface with boundary.
-/

@[expose] public section

noncomputable section

namespace MobiusBand

open Set Filter Topology Manifold RiemannArea BoxStokes SurfaceOrientation
open scoped ContDiff

/-- The point of `ℂ²` with strip coordinates `(s, x)`. -/
def emb (s x : ℝ) : ℂ × ℂ :=
  (Complex.exp ((2 * x : ℝ) * Complex.I),
    ((Real.pi / 2 - s : ℝ) : ℂ) * Complex.exp (x * Complex.I))

theorem continuous_emb : Continuous fun p : ℝ × ℝ => emb p.1 p.2 := by
  unfold emb
  fun_prop

theorem exp_add_int_mul_pi (x : ℝ) (k : ℤ) : Complex.exp ((x + k * Real.pi : ℝ) * Complex.I) =
    (-1) ^ k * Complex.exp (x * Complex.I) := by
  rw [show ((x + k * Real.pi : ℝ) : ℂ) * Complex.I = x * Complex.I + k * (Real.pi * Complex.I) by
    push_cast; ring, Complex.exp_add, Complex.exp_int_mul, Complex.exp_pi_mul_I, mul_comm]

/-- The first coordinate of the `k`-th power of the glide reflection. -/
def flip (k : ℤ) (s : ℝ) : ℝ := Real.pi / 2 + (-1) ^ k * (s - Real.pi / 2)

theorem sign_or (k : ℤ) : ((-1 : ℝ) ^ k = 1) ∨ ((-1 : ℝ) ^ k = -1) := by
  rcases Int.even_or_odd k with h | h
  · exact Or.inl h.neg_one_zpow
  · exact Or.inr h.neg_one_zpow

theorem flip_or (k : ℤ) (s : ℝ) : flip k s = s ∨ flip k s = Real.pi - s := by
  unfold flip
  rcases sign_or k with h | h <;> rw [h]
  · left; ring
  · right; ring

theorem flip_mem {k : ℤ} {s : ℝ} (hs : s ∈ Icc 0 Real.pi) : flip k s ∈ Icc 0 Real.pi := by
  rcases flip_or k s with h | h <;> rw [h]
  · exact hs
  · exact ⟨by linarith [hs.2], by linarith [hs.1]⟩

theorem emb_flip (k : ℤ) (s x : ℝ) : emb (flip k s) (x + k * Real.pi) = emb s x := by
  have h2 : ((-1 : ℂ) ^ k) * (-1) ^ k = 1 := by
    rcases Int.even_or_odd k with h | h <;> rw [h.neg_one_zpow] <;> norm_num
  ext1
  · change Complex.exp ((2 * (x + k * Real.pi) : ℝ) * Complex.I) = Complex.exp _
    rw [show (2 * (x + k * Real.pi) : ℝ) = 2 * x + ((2 * k : ℤ) : ℝ) * Real.pi by push_cast; ring,
      exp_add_int_mul_pi, (even_two_mul k).neg_one_zpow, one_mul]
  · change ((Real.pi / 2 - flip k s : ℝ) : ℂ) * Complex.exp _ = _ * Complex.exp _
    rw [exp_add_int_mul_pi, flip]
    push_cast
    linear_combination ((Real.pi : ℂ) / 2 - s) * Complex.exp (x * Complex.I) * h2

/-- Two points of the strip have the same image iff a power of the glide reflection relates
them. -/
theorem exists_of_emb_eq {s x s' x' : ℝ} (h : emb s' x' = emb s x) :
    ∃ k : ℤ, x' = x + k * Real.pi ∧ s' = flip k s := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 (congrArg Prod.fst h)
  have hx : x' = x + n * Real.pi := by
    have h1 : ((2 * x' : ℝ) : ℂ) = ((2 * x + n * (2 * Real.pi) : ℝ) : ℂ) := by
      refine mul_right_cancel₀ Complex.I_ne_zero (hn.trans ?_)
      push_cast
      ring
    linarith [Complex.ofReal_injective h1]
  refine ⟨n, hx, ?_⟩
  have h2 : ((Real.pi / 2 - s' : ℝ) : ℂ) * Complex.exp (x' * Complex.I) =
    ((Real.pi / 2 - s : ℝ) : ℂ) * Complex.exp (x * Complex.I) := congrArg Prod.snd h
  rw [hx, exp_add_int_mul_pi, ← mul_assoc] at h2
  have h3 := mul_right_cancel₀ (Complex.exp_ne_zero _) h2
  have h4 : (Real.pi / 2 - s') * (-1) ^ n = Real.pi / 2 - s := by
    refine Complex.ofReal_injective (Eq.trans ?_ h3)
    push_cast
    ring
  unfold flip
  rcases sign_or n with h5 | h5 <;> rw [h5] at h4 ⊢ <;> linarith

/-- **The flat Möbius band.** -/
def Band : Type := ((fun p : ℝ × ℝ => emb p.1 p.2) '' (Icc 0 Real.pi ×ˢ univ) : Set (ℂ × ℂ))

/-- The point in `ℂ²`. -/
def val (y : Band) : ℂ × ℂ := Subtype.val y

instance : TopologicalSpace Band := inferInstanceAs (TopologicalSpace (Subtype _))
instance : T3Space Band := inferInstanceAs (T3Space (Subtype _))

theorem continuous_val : Continuous val := continuous_subtype_val

theorem val_injective : Function.Injective val := Subtype.val_injective

theorem clamp_mem (v : Pl) : emb (max 0 (min (v 0) Real.pi)) (v 1) ∈
    (fun p : ℝ × ℝ => emb p.1 p.2) '' (Icc 0 Real.pi ×ˢ univ) :=
  ⟨(max 0 (min (v 0) Real.pi), v 1), ⟨⟨le_max_left _ _,
    max_le Real.pi_pos.le (min_le_right _ _)⟩, mem_univ _⟩, rfl⟩

/-- The quotient map from the strip. The first coordinate is first projected to `[0, π]`. -/
def proj (v : Pl) : Band :=
  ⟨emb (max 0 (min (v 0) Real.pi)) (v 1), clamp_mem v⟩

theorem continuous_proj : Continuous proj :=
  Continuous.subtype_mk (continuous_emb.comp (by fun_prop :
    Continuous fun v : Pl => (max 0 (min (v 0) Real.pi), v 1))) clamp_mem

/-- The closed strip. -/
def strip : Set Pl := {v | v 0 ∈ Icc 0 Real.pi}

theorem val_proj {v : Pl} (hv : v ∈ strip) : val (proj v) = emb (v 0) (v 1) := by
  change emb (max 0 (min (v 0) Real.pi)) (v 1) = _
  rw [min_eq_left hv.2, max_eq_right hv.1]

/-- The `k`-th power of the glide reflection. -/
def glide (k : ℤ) (v : Pl) : Pl := toPl (flip k (v 0), v 1 + k * Real.pi)

theorem glide_mem {k : ℤ} {v : Pl} (hv : v ∈ strip) : glide k v ∈ strip := flip_mem hv

theorem proj_glide (k : ℤ) {v : Pl} (hv : v ∈ strip) : proj (glide k v) = proj v :=
  val_injective (by rw [val_proj hv, val_proj (glide_mem hv)]; exact emb_flip k _ _)

theorem exists_glide {v w : Pl} (hv : v ∈ strip) (hw : w ∈ strip) (h : proj w = proj v) :
    ∃ k : ℤ, w = glide k v := by
  have h1 := congrArg val h
  rw [val_proj hv, val_proj hw] at h1
  obtain ⟨k, hx, hs⟩ := exists_of_emb_eq h1
  exact ⟨k, by rw [glide, ← hx, ← hs, toPl_eta]⟩

theorem exists_rep (y : Band) : ∃ v ∈ strip, v 0 < Real.pi ∧ proj v = y := by
  obtain ⟨_, ⟨s, x⟩, ⟨hs, -⟩, rfl⟩ := y
  have h : toPl (s, x) ∈ strip := hs
  have hy : proj (toPl (s, x)) = ⟨emb s x, ⟨(s, x), ⟨hs, mem_univ _⟩, rfl⟩⟩ :=
    val_injective (val_proj h)
  rcases hs.2.eq_or_lt with h1 | h1
  · refine ⟨glide 1 (toPl (s, x)), glide_mem h, ?_, (proj_glide 1 h).trans hy⟩
    change flip 1 s < _
    simp only at h1
    rw [flip, h1, zpow_one]
    linarith [Real.pi_pos]
  · exact ⟨_, h, h1, hy⟩

instance : CompactSpace Band := by
  refine isCompact_iff_compactSpace.1 ?_
  have h : (fun p : ℝ × ℝ => emb p.1 p.2) '' (Icc 0 Real.pi ×ˢ univ) =
      (fun p : ℝ × ℝ => emb p.1 p.2) '' (Icc 0 Real.pi ×ˢ Icc 0 Real.pi) := by
    refine Subset.antisymm ?_ (image_mono (prod_mono_right (subset_univ _)))
    rintro _ ⟨⟨s, x⟩, ⟨hs, -⟩, rfl⟩
    obtain ⟨k, hk, -⟩ := existsUnique_add_zsmul_mem_Ico Real.pi_pos x 0
    rw [zero_add, zsmul_eq_mul] at hk
    exact ⟨(flip k s, x + k * Real.pi), ⟨flip_mem hs, Ico_subset_Icc_self hk⟩, emb_flip k s x⟩
  rw [h]
  exact (isCompact_Icc.prod isCompact_Icc).image continuous_emb

/-! ### Charts -/

/-- The first complex coordinate, turned by the angle `-2a`. -/
def turn (a : ℝ) (y : Band) : ℂ := (val y).1 * Complex.exp ((-(2 * a) : ℝ) * Complex.I)

/-- The coordinate `x`, with values in `(a - π/2, a + π/2]`. -/
def xc (a : ℝ) (y : Band) : ℝ := a + Complex.arg (turn a y) / 2

/-- The coordinate `s`. -/
def sc (a : ℝ) (y : Band) : ℝ :=
  Real.pi / 2 - ((val y).2 * Complex.exp ((-(xc a y) : ℝ) * Complex.I)).re

theorem turn_proj (a : ℝ) {v : Pl} (hv : v ∈ strip) :
    turn a (proj v) = Complex.exp ((2 * (v 1 - a) : ℝ) * Complex.I) := by
  rw [turn, val_proj hv]
  change Complex.exp _ * _ = _
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem coords_proj {a : ℝ} {v : Pl} (hv : v ∈ strip) (h : v 1 ∈ Ioc (a - Real.pi / 2)
    (a + Real.pi / 2)) : xc a (proj v) = v 1 ∧ sc a (proj v) = v 0 := by
  have h1 : xc a (proj v) = v 1 := by
    rw [xc, turn_proj a hv, Complex.arg_exp_mul_I, (toIocMod_eq_self Real.two_pi_pos).2
      ⟨by linarith [h.1], by linarith [h.2]⟩]
    ring
  refine ⟨h1, ?_⟩
  rw [sc, h1, val_proj hv]
  change Real.pi / 2 - (((Real.pi / 2 - v 0 : ℝ) : ℂ) * Complex.exp (v 1 * Complex.I) *
    Complex.exp _).re = _
  rw [mul_assoc, ← Complex.exp_add, show ((v 1 : ℝ) : ℂ) * Complex.I + ((-(v 1) : ℝ) : ℂ) *
    Complex.I = 0 by push_cast; ring, Complex.exp_zero, mul_one, Complex.ofReal_re]
  ring

theorem exists_rep_near (a : ℝ) (y : Band) :
    ∃ v ∈ strip, v 1 ∈ Ioc (a - Real.pi / 2) (a + Real.pi / 2) ∧ proj v = y := by
  obtain ⟨v, hv, -, rfl⟩ := exists_rep y
  obtain ⟨k, hk, -⟩ := existsUnique_add_zsmul_mem_Ioc Real.pi_pos (v 1) (a - Real.pi / 2)
  rw [zsmul_eq_mul] at hk
  exact ⟨glide k v, glide_mem hv, ⟨hk.1, hk.2.trans (by linarith)⟩, proj_glide k hv⟩

theorem sc_mem (a : ℝ) (y : Band) : sc a y ∈ Icc 0 Real.pi := by
  obtain ⟨v, hv, h, rfl⟩ := exists_rep_near a y
  rw [(coords_proj hv h).2]
  exact hv

theorem turn_mem_slitPlane {a : ℝ} {v : Pl} (hv : v ∈ strip)
    (h : v 1 ∈ Ioo (a - Real.pi / 2) (a + Real.pi / 2)) :
    turn a (proj v) ∈ Complex.slitPlane := by
  rw [turn_proj a hv, Complex.mem_slitPlane_iff_arg]
  refine ⟨?_, Complex.exp_ne_zero _⟩
  rw [Complex.arg_exp_mul_I, (toIocMod_eq_self Real.two_pi_pos).2
    ⟨by linarith [h.1], by linarith [h.2]⟩]
  linarith [h.2]

theorem mem_Ioo_of_mem_slitPlane {a : ℝ} {v : Pl} (hv : v ∈ strip)
    (h : v 1 ∈ Ioc (a - Real.pi / 2) (a + Real.pi / 2))
    (hs : turn a (proj v) ∈ Complex.slitPlane) :
    v 1 ∈ Ioo (a - Real.pi / 2) (a + Real.pi / 2) := by
  refine ⟨h.1, lt_of_le_of_ne h.2 fun he => ?_⟩
  rw [turn_proj a hv, he, show ((2 * (a + Real.pi / 2 - a) : ℝ) : ℂ) = Real.pi by push_cast; ring,
    Complex.exp_pi_mul_I] at hs
  norm_num [Complex.slitPlane] at hs

theorem continuous_turn (a : ℝ) : Continuous (turn a) :=
  (continuous_fst.comp continuous_val).mul continuous_const

theorem continuousOn_xc (a : ℝ) : ContinuousOn (xc a) (turn a ⁻¹' Complex.slitPlane) := fun _ hy =>
  (continuousAt_const.add (((Complex.continuousAt_arg hy).comp
    (continuous_turn a).continuousAt).div_const 2)).continuousWithinAt

theorem continuousOn_sc (a : ℝ) : ContinuousOn (sc a) (turn a ⁻¹' Complex.slitPlane) := by
  refine continuousOn_const.sub (Complex.continuous_re.comp_continuousOn ?_)
  refine (continuous_snd.comp continuous_val).continuousOn.mul
    (Complex.continuous_exp.comp_continuousOn ?_)
  exact (Complex.continuous_ofReal.comp_continuousOn
    (continuousOn_xc a).neg).mul continuousOn_const

/-- The chart with `|x - a| < π/2` and `s < π`. -/
def chart (a : ℝ) : OpenPartialHomeomorph Band (EuclideanHalfSpace 2) where
  toFun y := ⟨toPl (sc a y, xc a y), (sc_mem a y).1⟩
  invFun v := proj v.1
  source := (turn a ⁻¹' Complex.slitPlane) ∩ sc a ⁻¹' Iio Real.pi
  target := {v | v.1 0 < Real.pi ∧ v.1 1 ∈ Ioo (a - Real.pi / 2) (a + Real.pi / 2)}
  map_source' y hy := by
    obtain ⟨v, hv, h, rfl⟩ := exists_rep_near a y
    have h1 := mem_Ioo_of_mem_slitPlane hv h hy.1
    refine ⟨hy.2, ?_⟩
    change xc a (proj v) ∈ _
    rwa [(coords_proj hv h).1]
  map_target' v hv := by
    have hs : v.1 ∈ strip := ⟨v.2, hv.1.le⟩
    refine ⟨turn_mem_slitPlane hs hv.2, ?_⟩
    change sc a (proj v.1) < _
    rw [(coords_proj hs (Ioo_subset_Ioc_self hv.2)).2]
    exact hv.1
  left_inv' y hy := by
    obtain ⟨v, hv, h, rfl⟩ := exists_rep_near a y
    change proj (toPl _) = _
    rw [(coords_proj hv h).1, (coords_proj hv h).2, toPl_eta]
  right_inv' v hv := by
    have hs : v.1 ∈ strip := ⟨v.2, hv.1.le⟩
    have h := coords_proj hs (Ioo_subset_Ioc_self hv.2)
    refine Subtype.ext ?_
    change toPl (sc a (proj v.1), xc a (proj v.1)) = v.1
    rw [h.1, h.2, toPl_eta]
  open_source := (continuousOn_sc a).isOpen_inter_preimage
    (Complex.isOpen_slitPlane.preimage (continuous_turn a)) isOpen_Iio
  open_target := by
    have h0 : Continuous fun v : EuclideanHalfSpace 2 => v.1 0 := by fun_prop
    have h1 : Continuous fun v : EuclideanHalfSpace 2 => v.1 1 := by fun_prop
    exact (isOpen_Iio.preimage h0).inter (isOpen_Ioo.preimage h1)
  continuousOn_toFun := by
    exact continuousOn_iff_continuous_domRestrict.2 (Continuous.subtype_mk
      (continuousOn_iff_continuous_domRestrict.1 (toPl.continuous.comp_continuousOn
        (((continuousOn_sc a).prodMk (continuousOn_xc a)).mono inter_subset_left))) _)
  continuousOn_invFun := (continuous_proj.comp continuous_subtype_val).continuousOn

/-- The part of the strip covered by the chart. -/
def piece (a : ℝ) : Set Pl :=
  {v | v 0 ∈ Ico 0 Real.pi ∧ v 1 ∈ Ioo (a - Real.pi / 2) (a + Real.pi / 2)}

theorem piece_subset (a : ℝ) : piece a ⊆ strip := fun _ hv => Ico_subset_Icc_self hv.1

theorem proj_mem_source {a : ℝ} {v : Pl} (hv : v ∈ piece a) : proj v ∈ (chart a).source :=
  (chart a).map_target (x := ⟨v, hv.1.1⟩) ⟨hv.1.2, hv.2⟩

theorem exists_piece {a : ℝ} {y : Band} (hy : y ∈ (chart a).source) :
    ∃ v ∈ piece a, proj v = y := by
  have h := (chart a).map_source hy
  exact ⟨_, ⟨⟨(chart a y).2, h.1⟩, h.2⟩, (chart a).left_inv hy⟩

theorem extend_proj {a : ℝ} {v : Pl} (hv : v ∈ piece a) : (chart a).extend (𝓡∂ 2) (proj v) = v :=
  congrArg Subtype.val ((chart a).right_inv (x := ⟨v, hv.1.1⟩) ⟨hv.1.2, hv.2⟩)

theorem extend_symm {a : ℝ} {v : Pl} (hv : v ∈ range (𝓡∂ 2)) :
    ((chart a).extend (𝓡∂ 2)).symm v = proj v := by
  obtain ⟨w, rfl⟩ := hv
  rw [OpenPartialHomeomorph.extend_coe_symm, Function.comp_apply, (𝓡∂ 2).left_inv]
  rfl

/-- The coordinate used for the preferred chart at `y`. -/
def base (y : Band) : ℝ := (exists_rep y).choose 1

instance : ChartedSpace (EuclideanHalfSpace 2) Band where
  atlas := range chart
  chartAt y := chart (base y)
  mem_chart_source y := by
    have h := (exists_rep y).choose_spec
    have h1 : (exists_rep y).choose ∈ piece (base y) :=
      ⟨⟨h.1.1, h.2.1⟩, sub_lt_self _ (by positivity), lt_add_of_pos_right _ (by positivity)⟩
    have h2 := proj_mem_source h1
    rwa [h.2.2] at h2
  chart_mem_atlas y := mem_range_self _

/-! ### Coordinate changes -/

/-- The linear part of the `k`-th power of the glide reflection. -/
def lin (k : ℤ) : Pl →L[ℝ] Pl :=
  (toPl : (ℝ × ℝ) →L[ℝ] Pl) ∘L
    (((-1 : ℝ) ^ k • EuclideanSpace.proj 0).prod (EuclideanSpace.proj 1))

@[simp] theorem lin_zero (k : ℤ) (v : Pl) : lin k v 0 = (-1) ^ k * v 0 := rfl
@[simp] theorem lin_one (k : ℤ) (v : Pl) : lin k v 1 = v 1 := rfl

theorem glide_eq (k : ℤ) (v : Pl) :
    glide k v = lin k v + toPl (Real.pi / 2 - (-1) ^ k * (Real.pi / 2), k * Real.pi) := by
  ext i
  fin_cases i
  · change flip k (v 0) = (-1) ^ k * v 0 + (Real.pi / 2 - (-1) ^ k * (Real.pi / 2))
    unfold flip
    ring
  · rfl

theorem contDiff_glide (k : ℤ) : ContDiff ℝ ω (glide k) := by
  rw [show glide k = fun v => lin k v + _ from funext (glide_eq k)]
  exact (lin k).contDiff.add contDiff_const

theorem hasFDerivAt_glide (k : ℤ) (v : Pl) : HasFDerivAt (glide k) (lin k) v := by
  rw [show glide k = fun v => lin k v + _ from funext (glide_eq k)]
  exact (lin k).hasFDerivAt.add_const _

theorem inner_lin (k : ℤ) (v w : Pl) : inner ℝ (lin k v) (lin k w) = inner ℝ v w := by
  simp only [PiLp.inner_apply, Fin.sum_univ_two, lin_zero, lin_one, RCLike.inner_apply,
    conj_trivial]
  rcases sign_or k with h | h <;> rw [h] <;> ring

theorem norm_lin (k : ℤ) (v : Pl) : ‖lin k v‖ = ‖v‖ := by
  rw [@norm_eq_sqrt_real_inner, inner_lin, ← @norm_eq_sqrt_real_inner]

theorem glide_sub (k : ℤ) (v w : Pl) : glide k v - glide k w = lin k (v - w) := by
  rw [glide_eq, glide_eq, map_sub]
  abel

theorem mem_range_iff {v : Pl} : v ∈ range (𝓡∂ 2) ↔ 0 ≤ v 0 := by
  rw [range_modelWithCornersEuclideanHalfSpace]
  rfl

theorem isOpen_piece_cond (b : ℝ) :
    IsOpen {v : Pl | v 0 < Real.pi ∧ v 1 ∈ Ioo (b - Real.pi / 2) (b + Real.pi / 2)} := by
  have h0 : Continuous fun v : Pl => v 0 := by fun_prop
  have h1 : Continuous fun v : Pl => v 1 := by fun_prop
  exact (isOpen_Iio.preimage h0).inter (isOpen_Ioo.preimage h1)

/-- **Coordinate changes are glide reflections.** -/
theorem extend_eventuallyEq {b : ℝ} {k : ℤ} {v : Pl} (hk : glide k v ∈ piece b) :
    ∀ᶠ w in 𝓝[strip] v, (chart b).extend (𝓡∂ 2) (proj w) = glide k w := by
  have h := (contDiff_glide k).continuous.continuousAt.preimage_mem_nhds
    ((isOpen_piece_cond b).mem_nhds ⟨hk.1.2, hk.2⟩)
  filter_upwards [mem_nhdsWithin_of_mem_nhds h, self_mem_nhdsWithin] with w hw hws
  rw [← proj_glide k hws]
  exact extend_proj ⟨⟨(glide_mem hws).1, hw.1⟩, hw.2⟩

theorem strip_mem {a : ℝ} {v : Pl} (hv : v ∈ piece a) : strip ∈ 𝓝[range (𝓡∂ 2)] v := by
  filter_upwards [mem_nhdsWithin_of_mem_nhds ((isOpen_piece_cond a).mem_nhds ⟨hv.1.2, hv.2⟩),
    self_mem_nhdsWithin] with w hw hwr
  exact ⟨mem_range_iff.1 hwr, hw.1.le⟩

theorem change_eventuallyEq {a b : ℝ} {k : ℤ} {v : Pl} (hv : v ∈ piece a)
    (hk : glide k v ∈ piece b) :
    ((chart b).extend (𝓡∂ 2) ∘ ((chart a).extend (𝓡∂ 2)).symm) =ᶠ[𝓝[range (𝓡∂ 2)] v]
      glide k := by
  filter_upwards [nhdsWithin_le_iff.2 (strip_mem hv) (extend_eventuallyEq hk),
    self_mem_nhdsWithin] with w hw hwr
  rw [Function.comp_apply, extend_symm hwr, hw]

theorem exists_change {a b : ℝ} {v : Pl} (hv : v ∈ piece a) (hb : proj v ∈ (chart b).source) :
    ∃ k : ℤ, glide k v ∈ piece b := by
  obtain ⟨w, hw, he⟩ := exists_piece hb
  obtain ⟨k, rfl⟩ := exists_glide (piece_subset a hv) (piece_subset b hw) he
  exact ⟨k, hw⟩

theorem fderivWithin_change {a b : ℝ} {k : ℤ} {v : Pl} (hv : v ∈ piece a)
    (hk : glide k v ∈ piece b) :
    fderivWithin ℝ ((chart b).extend (𝓡∂ 2) ∘ ((chart a).extend (𝓡∂ 2)).symm)
      (range (𝓡∂ 2)) v = lin k := by
  have hr : v ∈ range (𝓡∂ 2) := mem_range_iff.2 hv.1.1
  rw [(change_eventuallyEq hv hk).fderivWithin_eq
    ((change_eventuallyEq hv hk).self_of_nhdsWithin hr)]
  exact (hasFDerivAt_glide k v).hasFDerivWithinAt.fderivWithin ((𝓡∂ 2).uniqueDiffOn v hr)

theorem det_lin (k : ℤ) : (lin k).det = (-1) ^ k := by
  change LinearMap.det (lin k : Pl →ₗ[ℝ] Pl) = _
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply]

/-- The Jacobian of the coordinate change is the sign of the glide reflection. -/
theorem coordDet_chart {a b : ℝ} {k : ℤ} {v : Pl} (hv : v ∈ piece a) (hk : glide k v ∈ piece b) :
    coordDet (chart a) (chart b) (proj v) = (-1) ^ k := by
  rw [coordDet, extend_proj hv, fderivWithin_change hv hk, det_lin]

instance : IsManifold (𝓡∂ 2) 1 Band := by
  refine isManifold_of_contDiffOn _ _ _ ?_
  intro e e' he he' v hvr
  obtain ⟨a, rfl⟩ := he
  obtain ⟨b, rfl⟩ := he'
  obtain ⟨hv, hr⟩ := hvr
  obtain ⟨w, rfl⟩ := hr
  simp only [mem_preimage, (𝓡∂ 2).left_inv] at hv
  rw [OpenPartialHomeomorph.trans_source] at hv
  have hva : w.1 ∈ piece a := ⟨⟨w.2, hv.1.1⟩, hv.1.2⟩
  obtain ⟨k, hk⟩ := exists_change (v := w.1) (b := b) hva hv.2
  have he := change_eventuallyEq hva hk
  have h1 : ContDiffWithinAt ℝ 1 ((chart b).extend (𝓡∂ 2) ∘ ((chart a).extend (𝓡∂ 2)).symm)
      (range (𝓡∂ 2)) w.1 :=
    ((contDiff_glide k).of_le le_top).contDiffWithinAt.congr_of_eventuallyEq he
      (he.self_of_nhdsWithin (mem_range_self w))
  exact h1.mono inter_subset_right

end MobiusBand

end

end
