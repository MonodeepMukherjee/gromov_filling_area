/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.CatOneFilling
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality

/-!
# Gluing thin triangles in a locally CAT(1) space

A geodesic triangle is *good* (`Good`) if each of its angles is at most the comparison angle on the
unit sphere. In a space whose small triangles satisfy the CAT(1) condition (`LocCat`), two good
triangles with a common side glue to a good triangle, as long as the perimeter stays below `2 π`
(`glue`). Cutting a thin triangle into small pieces shows that thin triangles are good (`thin`).
-/

@[expose] public section

open Real Set Filter Topology

namespace GromovFillingArea.ShortLoop

open CatOneFilling

variable {X : Type*} [MetricSpace X]

/-! ### Segments -/

/-- The path `γ` on `[0, a]` run backwards. -/
def rev (γ : ℝ → X) (a : ℝ) : ℝ → X := fun t => γ (a - t)

/-- The path `γ` started at time `a`. -/
def shift (γ : ℝ → X) (a : ℝ) : ℝ → X := fun t => γ (a + t)

omit [MetricSpace X] in
@[simp] theorem rev_rev (γ : ℝ → X) (a : ℝ) : rev (rev γ a) a = γ := by
  funext t; simp [rev]

omit [MetricSpace X] in
theorem rev_shift (γ : ℝ → X) (a b : ℝ) : rev (shift γ a) b = rev γ (a + b) := by
  funext t; simp only [rev, shift]; congr 1; ring

omit [MetricSpace X] in
theorem rev_rev_sub (γ : ℝ → X) (L t : ℝ) : rev (rev γ L) (L - t) = shift γ t := by
  funext u; simp only [rev, shift]; congr 1; ring

/-- `γ` on `[0, a]` is a shortest path from `x` to `y`, parametrized by arc length. -/
structure Seg (γ : ℝ → X) (x y : X) (a : ℝ) : Prop where
  geod : IsGeod x γ a
  stop : γ a = y
  nonneg : 0 ≤ a

variable {γ η : ℝ → X} {x y z p : X} {a b c r : ℝ}

theorem Seg.length (h : Seg γ x y a) : dist x y = a := by
  rw [← h.stop]; exact h.geod.dist_start ⟨h.nonneg, le_rfl⟩

theorem Seg.rev (h : Seg γ x y a) : Seg (rev γ a) y x a := by
  refine ⟨⟨by simp [ShortLoop.rev, h.stop], fun s hs t ht => ?_⟩, ?_, h.nonneg⟩
  · simp only [ShortLoop.rev]
    rw [h.geod.dist_eq _ ⟨by linarith [hs.2], by linarith [hs.1]⟩ _
      ⟨by linarith [ht.2], by linarith [ht.1]⟩, abs_sub_comm]
    congr 1; ring
  · simp [ShortLoop.rev, h.geod.start]

theorem Seg.left (h : Seg γ x y a) {s : ℝ} (hs : s ∈ Icc 0 a) : Seg γ x (γ s) s :=
  ⟨h.geod.mono hs.2, rfl, hs.1⟩

theorem Seg.right (h : Seg γ x y a) {s : ℝ} (hs : s ∈ Icc 0 a) :
    Seg (shift γ s) (γ s) y (a - s) := by
  refine ⟨⟨by simp [shift], fun u hu v hv => ?_⟩, ?_, by linarith [hs.2]⟩
  · simp only [shift]
    rw [h.geod.dist_eq _ ⟨by linarith [hs.1, hu.1], by linarith [hu.2]⟩ _
      ⟨by linarith [hs.1, hv.1], by linarith [hv.2]⟩]
    congr 1; ring
  · simp only [shift, add_sub_cancel]; exact h.stop

/-- Every two points are joined by a shortest path. -/
def Geodesic (X : Type*) [MetricSpace X] : Prop := ∀ x y : X, ∃ γ, Seg γ x y (dist x y)

/-- Triangles whose sides at one corner have length at most `r` satisfy the CAT(1) condition at
that corner. -/
def LocCat (X : Type*) [MetricSpace X] (r : ℝ) : Prop :=
  ∀ (q : X) (γ η : ℝ → X) (a b : ℝ), IsGeod q γ a → IsGeod q η b → a ≤ r → b ≤ r →
    ∀ s ∈ Ioc 0 a, ∀ t ∈ Ioc 0 b, compCos γ η a b ≤ compCos γ η s t

theorem LocCat.mono {r' : ℝ} (h : LocCat X r) (hr : r' ≤ r) : LocCat X r' :=
  fun q γ η a b h1 h2 h3 h4 => h q γ η a b h1 h2 (h3.trans hr) (h4.trans hr)

/-- In a locally CAT(1) space shortest paths make an angle. -/
theorem LocCat.exists_hasAngle (hl : LocCat X r) (hr : 0 < r) (hγ : IsGeod p γ a)
    (hη : IsGeod p η b) (ha : 0 < a) (hb : 0 < b) : ∃ θ, HasAngle γ η θ := by
  set m := min (min a b) (min r 1) with hm
  have hm0 : 0 < m := lt_min (lt_min ha hb) (lt_min hr one_pos)
  have hma : m ≤ a := (min_le_left _ _).trans (min_le_left _ _)
  have hmb : m ≤ b := (min_le_left _ _).trans (min_le_right _ _)
  have hmr : m ≤ r := (min_le_right _ _).trans (min_le_left _ _)
  have hm1 : m ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  exact exists_hasAngle_of_mono (hγ.mono hma) (hη.mono hmb) hm0 hm1
    fun s hs t ht u hu v hv => hl p γ η s t (hγ.mono (hs.2.trans hma)) (hη.mono (ht.2.trans hmb))
      (hs.2.trans hmr) (ht.2.trans hmr) u hu v hv

/-! ### Hinges and good triangles -/

/-- The angle at the common start of `γ` and `η` is at most the comparison angle. -/
def Hinge (γ : ℝ → X) (a : ℝ) (η : ℝ → X) (b : ℝ) : Prop :=
  ∀ θ, HasAngle γ η θ →
    cos (dist (γ a) (η b)) ≤ cos a * cos b + sin a * sin b * cos θ

theorem Hinge.symm (h : Hinge γ a η b) : Hinge η b γ a := fun θ hθ => by
  have := h θ hθ.symm
  rw [dist_comm]; linarith

theorem hinge_zero (hγ : IsGeod p γ a) (hη : IsGeod p η 0) (ha : 0 ≤ a) : Hinge γ a η 0 :=
  fun θ _ => by
    rw [hη.start, dist_comm, hγ.dist_start ⟨ha, le_rfl⟩, cos_zero, sin_zero]; linarith

theorem LocCat.hinge (hl : LocCat X r) (hr : r ≤ 1) (hγ : IsGeod p γ a) (hη : IsGeod p η b)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (har : a ≤ r) (hbr : b ≤ r) : Hinge γ a η b := by
  rcases ha.eq_or_lt with rfl | ha
  · exact (hinge_zero hη hγ hb).symm
  rcases hb.eq_or_lt with rfl | hb
  · exact hinge_zero hγ hη ha.le
  intro θ hθ
  have hπ := pi_gt_three
  exact hθ.hinge_of_mono ⟨ha, by linarith⟩ ⟨hb, by linarith⟩ (hl p γ η a b hγ hη har hbr)

/-- All three angles of the triangle with sides `f : x → y`, `g : x → z`, `h : y → z` are at most
the comparison angles. -/
structure Good (f g h : ℝ → X) (a b c : ℝ) : Prop where
  fst : Hinge f a g b
  snd : Hinge (rev f a) a h c
  trd : Hinge (rev g b) b (rev h c) c

variable {f g h : ℝ → X}

theorem Good.swap (H : Good f g h a b c) : Good g f (rev h c) b a c :=
  ⟨H.fst.symm, H.trd, by rw [rev_rev]; exact H.snd⟩

theorem Good.rot (H : Good f g h a b c) : Good (rev f a) h g a c b :=
  ⟨H.snd, by rw [rev_rev]; exact H.fst, H.trd.symm⟩

theorem LocCat.good (hl : LocCat X r) (hr : r ≤ 1) (hf : Seg f x y a) (hg : Seg g x z b)
    (hh : Seg h y z c) (ha : a ≤ r) (hb : b ≤ r) (hc : c ≤ r) : Good f g h a b c :=
  ⟨hl.hinge hr hf.geod hg.geod hf.nonneg hg.nonneg ha hb,
    hl.hinge hr hf.rev.geod hh.geod hf.nonneg hh.nonneg ha hc,
    hl.hinge hr hg.rev.geod hh.rev.geod hg.nonneg hh.nonneg hb hc⟩

/-! ### Spherical trigonometry -/

/-- Triangle inequality on the unit sphere, in polar coordinates. -/
theorem arccos_polar_le (b c d θ φ ψ : ℝ) :
    arccos (cos b * cos d + sin b * sin d * cos (θ - ψ)) ≤
      arccos (cos b * cos c + sin b * sin c * cos (θ - φ)) +
      arccos (cos c * cos d + sin c * sin d * cos (φ - ψ)) := by
  have key : ∀ s t α β : ℝ, InnerProductGeometry.angle (polar s α) (polar t β) =
      arccos (cos s * cos t + sin s * sin t * cos (α - β)) := by
    intro s t α β
    have h1 := dist_polar_sq s t α β
    rw [dist_eq_norm, norm_sub_sq_real, norm_polar, norm_polar] at h1
    rw [InnerProductGeometry.angle, norm_polar, norm_polar]
    congr 1; linarith
  rw [← key, ← key, ← key]
  exact InnerProductGeometry.angle_le_angle_add_angle _ _ _

theorem abs_polar_le_one (b c θ : ℝ) : |cos b * cos c + sin b * sin c * cos θ| ≤ 1 := by
  have h := dist_polar_sq b c θ 0
  have h' := dist_polar_sq b c (θ + π) 0
  have h2 := dist_polar_sq (π - b) c (θ + π) 0
  rw [sub_zero] at h h2
  rw [cos_pi_sub, sin_pi_sub, cos_add_pi] at h2
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (dist (polar b θ) (polar c 0)),
    sq_nonneg (dist (polar (π - b) (θ + π)) (polar c 0))]

/-- Two hinges with a common side `c` and angles `φ₁, φ₂` at a corner. If the outer sides `b, b'`
are together at least as long as the opposite side `a + a'`, the angle `θ ≤ φ₁ + φ₂` is at most the
comparison angle. -/
theorem sphere_hinge {a a' b b' c θ φ₁ φ₂ : ℝ} (ha : 0 ≤ a) (ha' : 0 ≤ a')
    (hb' : b' ∈ Ioo 0 π) (hc : c ∈ Ioo 0 π) (hT : a + a' < π)
    (htri : a + a' ≤ b + b') (hper : a + a' + (b + b') < 2 * π)
    (h1 : cos a ≤ cos b * cos c + sin b * sin c * cos φ₁)
    (h2 : cos a' ≤ cos c * cos b' + sin c * sin b' * cos φ₂)
    (hφ₁ : φ₁ ∈ Icc 0 π) (hφ₂ : φ₂ ∈ Icc 0 π) (hθ : θ ∈ Icc 0 π) (hle : θ ≤ φ₁ + φ₂)
    (hbs : 0 ≤ sin b) :
    cos (a + a') ≤ cos b * cos b' + sin b * sin b' * cos θ := by
  have hsb' := sin_pos_of_pos_of_lt_pi hb'.1 hb'.2
  have hsc := sin_pos_of_pos_of_lt_pi hc.1 hc.2
  have e1 : arccos (cos b * cos c + sin b * sin c * cos φ₁) ≤ a := by
    have := arccos_le_arccos h1
    rwa [arccos_cos ha (by linarith)] at this
  rcases le_or_gt (φ₁ + φ₂) π with hs | hs
  · have e2 : arccos (cos c * cos b' + sin c * sin b' * cos φ₂) ≤ a' := by
      have := arccos_le_arccos h2
      rwa [arccos_cos ha' (by linarith)] at this
    have e3 := arccos_polar_le b c b' 0 φ₁ (φ₁ + φ₂)
    rw [zero_sub, cos_neg, zero_sub, cos_neg, show φ₁ - (φ₁ + φ₂) = -φ₂ by ring, cos_neg] at e3
    have e4 := cos_le_cos_of_nonneg_of_le_pi (arccos_nonneg _) hT.le (e3.trans (add_le_add e1 e2))
    have e5 := abs_le.1 (abs_polar_le_one b b' (φ₁ + φ₂))
    rw [cos_arccos e5.1 e5.2] at e4
    have e6 := cos_le_cos_of_nonneg_of_le_pi hθ.1 hs hle
    linarith [mul_le_mul_of_nonneg_left e6 (mul_nonneg hbs hsb'.le)]
  · exfalso
    have e6 : cos φ₂ < cos (π - φ₁) :=
      cos_lt_cos_of_nonneg_of_le_pi (by linarith [hφ₁.2]) hφ₂.2 (by linarith)
    have e7 : cos a' < cos c * cos b' + sin c * sin b' * cos (π - φ₁) := by
      linarith [mul_lt_mul_of_pos_left e6 (mul_pos hsc hsb')]
    have e2 : arccos (cos c * cos b' + sin c * sin b' * cos (π - φ₁)) < a' := by
      have := arccos_lt_arccos (neg_one_le_cos a') e7
        (abs_le.1 (abs_polar_le_one c b' (π - φ₁))).2
      rwa [arccos_cos ha' (by linarith)] at this
    have e3 := arccos_polar_le b c b' 0 φ₁ π
    rw [zero_sub, cos_neg, zero_sub, cos_neg, show φ₁ - π = -(π - φ₁) by ring, cos_neg,
      cos_pi, show cos b * cos b' + sin b * sin b' * -1 = cos (b + b') by rw [cos_add]; ring]
      at e3
    rcases le_or_gt (b + b') π with h | h
    · rw [arccos_cos (by linarith [hb'.1]) h] at e3; linarith
    · rw [show cos (b + b') = cos (2 * π - (b + b')) by rw [cos_two_pi_sub],
        arccos_cos (by linarith) (by linarith)] at e3
      linarith

/-! ### Gluing -/

variable {F : ℝ → X} {m g' : ℝ → X} {a' b' : ℝ} {q : X}

/-- Stewart's inequality: hinges at an inner point of a segment bound the distance from that point
to a third point `y`. -/
theorem stewart (hl : LocCat X r) (hr : 0 < r) (hF : Seg F p q (a + a')) (ha : 0 < a)
    (ha' : 0 < a') (hT : a + a' < π) (hm : Seg m (F a) y c) (hc : c ≤ π)
    (H₁ : Hinge (rev F a) a m c) (H₂ : Hinge (shift F a) a' m c) :
    sin a' * cos (dist p y) + sin a * cos (dist q y) ≤ sin (a + a') * cos c := by
  have hin : a ∈ Icc 0 (a + a') := ⟨ha.le, by linarith⟩
  have h1 := (hF.left hin).rev
  have h2 := hF.right hin
  rw [add_sub_cancel_left] at h2
  rcases hm.nonneg.eq_or_lt with rfl | hc0
  · have e : y = F a := by rw [← hm.stop, hm.geod.start]
    rw [e, (hF.left hin).length, dist_comm, h2.length, cos_zero, sin_add]
    linarith
  obtain ⟨α, hα⟩ := hl.exists_hasAngle hr h1.geod hm.geod ha hc0
  obtain ⟨β, hβ⟩ := hl.exists_hasAngle hr hm.geod h2.geod hc0 ha'
  have hop : HasAngle (rev F a) (shift F a) π := by
    refine hasAngle_opposite (a := min a a') (lt_min ha ha') fun s hs t ht => ?_
    have hsa := hs.2.trans (min_le_left _ _)
    have hta := ht.2.trans (min_le_right _ _)
    simp only [rev, shift]
    rw [hF.geod.dist_eq _ ⟨by linarith, by linarith [hs.1]⟩ _
      ⟨by linarith [ht.1], by linarith⟩, abs_sub_comm, abs_of_nonneg (by linarith [hs.1, ht.1])]
    ring
  have hsum := hop.triangle hα hβ h1.geod hm.geod h2.geod ha hc0 ha'
  have hcos : cos α + cos β ≤ 0 := by
    have := cos_le_cos_of_nonneg_of_le_pi (x := π - β) (by linarith [hβ.1.2]) hα.1.2
      (by linarith)
    rw [cos_pi_sub] at this; linarith
  have k1 := H₁ α hα
  have k2 := H₂ β hβ.symm
  rw [hm.stop, h1.stop] at k1
  rw [hm.stop, h2.stop] at k2
  have sa := sin_pos_of_pos_of_lt_pi ha (by linarith)
  have sa' := sin_pos_of_pos_of_lt_pi ha' (by linarith)
  have sc := sin_nonneg_of_nonneg_of_le_pi hc0.le hc
  have k3 := mul_le_mul_of_nonneg_left k1 sa'.le
  have k4 := mul_le_mul_of_nonneg_left k2 sa.le
  have k5 := mul_nonneg (mul_nonneg (mul_nonneg sa.le sa'.le) sc) (neg_nonneg.2 hcos)
  rw [sin_add]
  nlinarith

/-- **Gluing two good triangles** `p, F a, y` and `F a, q, y` along the segment from `F a` to
`y`. -/
theorem glue (hl : LocCat X r) (hr : 0 < r) {T : ℝ} (hT : a + a' = T) (hF : Seg F p q T)
    (ha : 0 < a) (ha' : 0 < a') (hTπ : T < π) (hg : Seg g p y b) (hg' : Seg g' q y b')
    (hm : Seg m (F a) y c) (hper : T + (b + b') < 2 * π)
    (G₁ : Good F g m a b c) (G₂ : Good (shift F a) m g' a' c b') : Good F g g' T b b' := by
  subst hT
  have hin : a ∈ Icc 0 (a + a') := ⟨ha.le, by linarith⟩
  have h2 := hF.right hin
  rw [add_sub_cancel_left] at h2
  have dpq := hF.length
  have dpa := (hF.left hin).length
  have dqa := h2.length
  have t1 : a + a' ≤ b + b' := by
    have := dist_triangle_right p q y
    rwa [dpq, hg.length, hg'.length] at this
  have t2 : b ≤ a + a' + b' := by
    have := dist_triangle p q y
    rwa [dpq, hg.length, hg'.length] at this
  have t3 : b' ≤ a + a' + b := by
    have := dist_triangle_left q y p
    rwa [dpq, hg.length, hg'.length] at this
  have t4 : c ≤ a + b := by
    have := dist_triangle_left (F a) y p
    rwa [dpa, hg.length, hm.length] at this
  have t5 : c ≤ a' + b' := by
    have := dist_triangle (F a) q y
    rwa [dqa, hg'.length, hm.length] at this
  have hbπ : b < π := by linarith
  have hb'π : b' < π := by linarith
  have hcπ : c < π := by linarith
  have St := stewart hl hr hF ha ha' hTπ hm hcπ.le G₁.snd G₂.fst
  rw [hg.length, hg'.length] at St
  have sa := sin_pos_of_pos_of_lt_pi ha (by linarith)
  have sa' := sin_pos_of_pos_of_lt_pi ha' (by linarith)
  have sT := sin_pos_of_pos_of_lt_pi (by linarith : 0 < a + a') hTπ
  refine ⟨fun θ hθ => ?_, fun θ hθ => ?_, fun θ hθ => ?_⟩
  · have k := G₁.fst θ hθ
    rw [hg.stop, hm.length] at k
    rw [hF.stop, hg.stop, hg'.length]
    have k2 := mul_le_mul_of_nonneg_left k sT.le
    refine le_of_mul_le_mul_left ?_ sa
    have e : sin (a + a') * cos a - sin a' = sin a * cos (a + a') := by
      rw [sin_add, cos_add]; linear_combination sin a' * sin_sq_add_cos_sq a
    linear_combination St + k2 + cos b * e
  · have k := G₂.snd θ (by rw [rev_shift]; exact hθ)
    rw [h2.rev.stop, hg'.stop, hm.length] at k
    rw [hF.rev.stop, hg'.stop, hg.length]
    have k2 := mul_le_mul_of_nonneg_left k sT.le
    refine le_of_mul_le_mul_left ?_ sa'
    have e : sin (a + a') * cos a' - sin a = sin a' * cos (a + a') := by
      rw [sin_add, cos_add]; linear_combination sin a * sin_sq_add_cos_sq a'
    linear_combination St + k2 + cos b' * e
  · rw [hg.rev.stop, hg'.rev.stop, dpq]
    rcases hg.nonneg.eq_or_lt with rfl | hb0
    · rw [cos_zero, sin_zero, show a + a' = b' by linarith]; linarith
    rcases hg'.nonneg.eq_or_lt with rfl | hb0'
    · rw [cos_zero, sin_zero, show a + a' = b by linarith]; linarith
    have sb := sin_pos_of_pos_of_lt_pi hb0 hbπ
    have sb' := sin_pos_of_pos_of_lt_pi hb0' hb'π
    rcases hm.nonneg.eq_or_lt with rfl | hc0
    · have e : y = F a := by rw [← hm.stop, hm.geod.start]
      have e1 : b = a := by rw [← hg.length, e, dpa]
      have e2 : b' = a' := by rw [← hg'.length, e, dist_comm, dqa]
      rw [e1, e2, cos_add]
      nlinarith [mul_pos sa sa', neg_one_le_cos θ]
    obtain ⟨φ₁, h₁⟩ := hl.exists_hasAngle hr hg.rev.geod hm.rev.geod hb0 hc0
    obtain ⟨φ₂, h₂⟩ := hl.exists_hasAngle hr hm.rev.geod hg'.rev.geod hc0 hb0'
    have k1 := G₁.trd φ₁ h₁
    have k2 := G₂.trd φ₂ h₂
    rw [hg.rev.stop, hm.rev.stop, dpa] at k1
    rw [hm.rev.stop, hg'.rev.stop, dqa] at k2
    exact sphere_hinge ha.le ha'.le ⟨hb0', hb'π⟩ ⟨hc0, hcπ⟩ hTπ t1 hper k1 k2 h₁.1 h₂.1 hθ.1
      (hθ.triangle h₁ h₂ hg.rev.geod hm.rev.geod hg'.rev.geod hb0 hc0 hb0') sb.le

/-! ### Thin triangles -/

/-- The triangle cut off by `σ s` and `τ t` is good, whatever shortest path joins these points. -/
def AllGood (σ τ : ℝ → X) (s t : ℝ) : Prop :=
  ∀ ζ c, Seg ζ (σ s) (τ t) c → Good σ τ ζ s t c

variable {σ τ : ℝ → X}

theorem AllGood.symm {s t : ℝ} (h : AllGood σ τ s t) : AllGood τ σ t s := fun ζ c hζ => by
  have := (h _ _ hζ.rev).swap
  rwa [rev_rev] at this

/-- One step along `σ`. -/
theorem AllGood.extend (hl : LocCat X r) (hr : 0 < r) (hr1 : r ≤ 1) (geo : Geodesic X)
    {s s₀ t : ℝ} (hσ : IsGeod p σ s) (hτ : IsGeod p τ t) (ht : 0 ≤ t) (hs₀ : 0 < s₀)
    (hs : s₀ ≤ s) (hsπ : s < π) (hstep : s - s₀ ≤ r) (h1 : dist (σ s₀) (τ t) ≤ r)
    (h2 : dist (σ s) (τ t) ≤ r) (hper : s + t + r < 2 * π) (H : AllGood σ τ s₀ t) :
    AllGood σ τ s t := by
  rcases hs.eq_or_lt with rfl | hs
  · exact H
  intro ζ c hζ
  obtain ⟨m, hm⟩ := geo (σ s₀) (τ t)
  have hS : Seg σ p (σ s) s := ⟨hσ, rfl, by linarith⟩
  have hc := hζ.length
  refine glue hl hr (a' := s - s₀) (by ring) hS hs₀ (by linarith) hsπ ⟨hτ, rfl, ht⟩ hζ hm
    (by linarith) (H m _ hm) ?_
  exact hl.good hr1 (hS.right ⟨hs₀.le, hs.le⟩) hm hζ hstep h1 (by linarith)

/-- **Thin triangles are good.** -/
theorem thin (hl : LocCat X r) (hr : 0 < r) (hr1 : r ≤ 1) (geo : Geodesic X)
    (hσ : IsGeod p σ a) (hτ : IsGeod p τ b) (ha : a < π) (hb : b < π) (hab : a + b + r < 2 * π)
    (near : ∀ t, 0 ≤ t → t ≤ a → t ≤ b → dist (σ t) (τ t) ≤ r / 4) :
    ∀ s ∈ Icc 0 a, ∀ t ∈ Icc 0 b, |s - t| ≤ r / 4 → AllGood σ τ s t := by
  have hd : ∀ s ∈ Icc 0 a, ∀ t ∈ Icc 0 b, dist (σ s) (τ t) ≤ r / 4 + |s - t| := by
    intro s hs t ht
    rcases le_total s t with h | h
    · have h1 := near s hs.1 hs.2 (h.trans ht.2)
      have h2 := hτ.dist_eq s ⟨hs.1, h.trans ht.2⟩ t ht
      linarith [dist_triangle (σ s) (τ s) (τ t)]
    · have h1 := near t ht.1 (h.trans hs.2) ht.2
      have h2 := hσ.dist_eq s hs t ⟨ht.1, h.trans hs.2⟩
      linarith [dist_triangle (σ s) (σ t) (τ t)]
  have key : ∀ n : ℕ, ∀ s ∈ Icc 0 a, ∀ t ∈ Icc 0 b, s ≤ n * (r / 4) → t ≤ n * (r / 4) →
      |s - t| ≤ r / 4 → AllGood σ τ s t := by
    intro n
    induction n with
    | zero =>
      intro s hs t ht h1 h2 h3 ζ c hζ
      rw [Nat.cast_zero, zero_mul] at h1 h2
      have := hd s hs t ht
      have := hζ.length
      exact hl.good hr1 ⟨hσ.mono hs.2, rfl, hs.1⟩ ⟨hτ.mono ht.2, rfl, ht.1⟩ hζ (by linarith)
        (by linarith) (by linarith)
    | succ n ih =>
      intro s hs t ht h1 h2 h3
      have hdst := hd s hs t ht
      have h3' := abs_le.1 h3
      by_cases hsmall : s ≤ r ∧ t ≤ r
      · intro ζ c hζ
        have := hζ.length
        exact hl.good hr1 ⟨hσ.mono hs.2, rfl, hs.1⟩ ⟨hτ.mono ht.2, rfl, ht.1⟩ hζ hsmall.1 hsmall.2
          (by linarith)
      have hbig : 3 * r / 4 < s ∧ 3 * r / 4 < t := by
        rw [not_and_or, not_le, not_le] at hsmall
        rcases hsmall with h | h <;> constructor <;> linarith
      push_cast at h1 h2
      -- one step back on both sides
      have hs0 : s - r / 4 ∈ Icc 0 a := ⟨by linarith, by linarith [hs.2]⟩
      have ht0 : t - r / 4 ∈ Icc 0 b := ⟨by linarith, by linarith [ht.2]⟩
      have H := ih _ hs0 _ ht0 (by linarith) (by linarith) (by convert h3 using 2; ring)
      have e1 : |s - r / 4 - (t - r / 4)| = |s - t| := by congr 1; ring
      have e2 : |s - (t - r / 4)| ≤ r / 2 := abs_le.2 ⟨by linarith, by linarith⟩
      have d1 := hd _ hs0 _ ht0
      have d2 := hd _ hs _ ht0
      have H1 : AllGood σ τ s (t - r / 4) :=
        H.extend hl hr hr1 geo (hσ.mono hs.2) (hτ.mono ht0.2) ht0.1 (by linarith) (by linarith)
          (by linarith [hs.2]) (by linarith) (by linarith) (by linarith)
          (by linarith [hs.2, ht.2])
      refine (H1.symm.extend hl hr hr1 geo (hτ.mono ht.2) (hσ.mono hs.2) hs.1 (by linarith)
        (by linarith) (by linarith [ht.2]) (by linarith) ?_ ?_ (by linarith [hs.2, ht.2])).symm
      · rw [dist_comm]; linarith
      · rw [dist_comm]; linarith
  intro s hs t ht hst
  obtain ⟨n, hn⟩ := exists_nat_ge (max s t / (r / 4))
  rw [div_le_iff₀ (by linarith)] at hn
  exact key n s hs t ht ((le_max_left _ _).trans hn) ((le_max_right _ _).trans hn) hst

end GromovFillingArea.ShortLoop
