/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.Girard
public import GromovFillingArea.ShortLoop
public import GromovFillingArea.SphericalFilling
public import GromovFillingArea.TriangulatedGaussBonnet

/-!
# The area of a disk made of spherical triangles

Girard's theorem for a triangle given by its corners (`girard`) and Gauss-Bonnet for triangulated
surfaces give the area of a surface glued from spherical triangles. If it is a disk, no interior
vertex has total angle below `2 π`, and no boundary vertex total angle below `π` (the boundary is
nowhere convex), then its area is at least `2 π`, or `8` in Mathlib's normalization
(`SphericalDisk.eight_le`).

So the Gauss-Bonnet assumption in the theorem on short loops can be dropped if the disks bounded by
short closed geodesics are triangulated in this way (`eight_le_muH_of_triangulated`).
-/

@[expose] public section

open Real Set MeasureTheory InnerProductGeometry
open scoped ENNReal

namespace GromovFillingArea.Girard

open Hemisphere (E3 norm_sq_E3)

/-! ### Triangles given by their corners -/

/-- The cross product. -/
noncomputable def cr (u v : E3) : E3 :=
  !₂[u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

theorem inner_E3 (u v : E3) : inner ℝ u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
  ring

/-- The direction at `x` of the great circle arc from `x` to `y`. -/
noncomputable def dir (x y : E3) : E3 := y - (inner ℝ x y : ℝ) • x

/-- The angle at `x` of the spherical triangle `x y z`. -/
noncomputable def corner (x y z : E3) : ℝ := angle (dir x y) (dir x z)

/-- The open spherical triangle with corners `x, y, z`, as an intersection of hemispheres. -/
def tri (x y z : E3) : Set E3 :=
  {p | ‖p‖ = 1 ∧ 0 < inner ℝ (cr y z) p ∧ 0 < inner ℝ (cr z x) p ∧ 0 < inner ℝ (cr x y) p}

/-- For corners in positive order, `tri x y z` is the positive cone over the corners, cut with the
sphere. -/
theorem mem_tri_iff {x y z : E3} (hd : 0 < inner ℝ x (cr y z)) (p : E3) :
    p ∈ tri x y z ↔ ‖p‖ = 1 ∧ ∃ a b c : ℝ, 0 < a ∧ 0 < b ∧ 0 < c ∧
      p = a • x + b • y + c • z := by
  simp only [tri, mem_ofPred_eq]
  refine and_congr_right fun _ => ⟨fun ⟨h1, h2, h3⟩ => ?_, ?_⟩
  · refine ⟨_, _, _, div_pos h1 hd, div_pos h2 hd, div_pos h3 hd, ?_⟩
    have hd' := hd.ne'
    ext i
    fin_cases i <;>
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one,
        Fin.reduceFinMk]
      field_simp
      simp only [inner_E3, cr, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      ring
  · rintro ⟨a, b, c, ha, hb, hc, rfl⟩
    have e1 : inner ℝ (cr y z) (a • x + b • y + c • z) = a * inner ℝ x (cr y z) := by
      simp only [inner_E3, cr, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    have e2 : inner ℝ (cr z x) (a • x + b • y + c • z) = b * inner ℝ x (cr y z) := by
      simp only [inner_E3, cr, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    have e3 : inner ℝ (cr x y) (a • x + b • y + c • z) = c * inner ℝ x (cr y z) := by
      simp only [inner_E3, cr, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    rw [e1, e2, e3]
    exact ⟨mul_pos ha hd, mul_pos hb hd, mul_pos hc hd⟩

theorem norm_dir {x y : E3} (hx : ‖x‖ = 1) : ‖dir x y‖ = ‖cr x y‖ := by
  have h := norm_sq_E3 x
  rw [hx] at h
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [norm_sq_E3, norm_sq_E3]
  simp only [dir, inner_E3, cr, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  linear_combination ((y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2) - (x 0 * y 0 + x 1 * y 1 + x 2 * y 2) ^ 2) * h

theorem corner_eq {x : E3} (hx : ‖x‖ = 1) (y z : E3) :
    corner x y z = π - angle (cr z x) (cr x y) := by
  have h := norm_sq_E3 x
  rw [hx] at h
  have hi : inner ℝ (dir x y) (dir x z) = inner ℝ (cr z x) (-cr x y) := by
    rw [inner_neg_right]
    simp only [dir, inner_E3, cr, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination ((y 0 * z 0 + y 1 * z 1 + y 2 * z 2) -
      (x 0 * y 0 + x 1 * y 1 + x 2 * y 2) * (x 0 * z 0 + x 1 * z 1 + x 2 * z 2)) * h
  have hn : ‖cr x z‖ = ‖cr z x‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [norm_sq_E3, norm_sq_E3]
    simp only [cr, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  rw [← angle_neg_right, corner, angle, angle, hi, norm_dir hx, norm_dir hx, hn, norm_neg,
    mul_comm ‖cr z x‖]

/-- **Girard's theorem.** The area of a spherical triangle is proportional to its angle excess. -/
theorem girard {x y z : E3} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1)
    (hd : 0 < inner ℝ x (cr y z)) :
    (μH[2] : Measure E3).real (tri x y z) =
      sph.real univ / (4 * π) * (corner x y z + corner y z x + corner z x y - π) := by
  have d2 : inner ℝ y (cr z x) = inner ℝ x (cr y z) := by
    simp only [inner_E3, cr, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    ring
  have d3 : inner ℝ z (cr x y) = inner ℝ x (cr y z) := by
    simp only [inner_E3, cr, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    ring
  have n1 : cr y z ≠ 0 := fun h => by rw [h, inner_zero_right] at hd; exact lt_irrefl _ hd
  have n2 : cr z x ≠ 0 := fun h => by
    rw [← d2, h, inner_zero_right] at hd; exact lt_irrefl _ hd
  have n3 : cr x y ≠ 0 := fun h => by
    rw [← d3, h, inner_zero_right] at hd; exact lt_irrefl _ hd
  have h := girard_normals n1 n2 n3
  have hset : (μH[2] : Measure E3).real (tri x y z) = sph.real
      {p | 0 < inner ℝ (cr y z) p ∧ 0 < inner ℝ (cr z x) p ∧ 0 < inner ℝ (cr x y) p} := by
    rw [Measure.real, Measure.real, sph,
      Measure.restrict_apply' Metric.isClosed_sphere.measurableSet]
    congr 2
    ext p
    simp only [tri, mem_ofPred_eq, mem_inter_iff, mem_sphere_zero_iff_norm]
    tauto
  rw [hset, h, corner_eq hx, corner_eq hy, corner_eq hz, angle_comm (cr y z) (cr x y)]
  ring

/-- The sphere has measure at least `16`, twice the hemisphere. -/
theorem sixteen_le_sph : 16 ≤ sph.real univ := by
  let e₂ : E3 := EuclideanSpace.single 2 1
  have ie : ∀ p : E3, inner ℝ e₂ p = p 2 := fun p => by
    simp [e₂, EuclideanSpace.inner_single_left]
  have he : e₂ ≠ 0 := by simp [e₂]
  have h1 := split he univ
  simp only [univ_inter, ie] at h1
  have h2 := sph_neg {p : E3 | 0 < p 2}
  have h3 : {p : E3 | -p ∈ {p : E3 | 0 < p 2}} = {p : E3 | p 2 < 0} := by ext p; simp
  rw [h3] at h2
  have h4 : (8 : ℝ≥0∞) ≤ sph {p : E3 | 0 < p 2} := by
    rw [sph, Measure.restrict_apply' Metric.isClosed_sphere.measurableSet]
    refine SphericalFilling.eight_le_muH_stereo.trans (measure_mono ?_)
    rintro _ ⟨w, hw, rfl⟩
    have hw1 : ‖w‖ < 1 := by simpa using hw
    have hD : 0 < 1 + ‖w‖ ^ 2 := by positivity
    refine ⟨?_, ?_⟩
    · change 0 < (1 - ‖w‖ ^ 2) / (1 + ‖w‖ ^ 2)
      exact div_pos (by nlinarith [norm_nonneg w]) hD
    · rw [mem_sphere_zero_iff_norm]
      refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 ?_
      rw [norm_sq_E3]
      simp only [SphericalFilling.stereo, PiLp.toLp_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      field_simp
      linear_combination (-4) * SphericalFilling.norm_sq_re_im w
  have h5 := ENNReal.toReal_mono (measure_ne_top sph _) h4
  rw [h1, h2]
  have : (8 : ℝ≥0∞).toReal = 8 := by simp
  rw [this] at h5
  change 16 ≤ sph.real _ + sph.real _
  rw [Measure.real]
  linarith

/-! ### Surfaces glued from spherical triangles -/

variable {V : Type*} [DecidableEq V] {M : Type*} [MetricSpace M] [MeasurableSpace M]
  [BorelSpace M]

/-- The region `R` of `M` contains a copy of the open spherical triangle with corners `f` and
angles `ang`. The copy `φ` may not bring points closer than their straight distance in `ℝ³`; this
holds if it keeps the distances along the sphere. -/
def IsFace (ang : V → ℝ) (f : Finset V) (R : Set M) : Prop :=
  ∃ (a b c : V) (x y z : E3) (φ : E3 → M), a ≠ b ∧ b ≠ c ∧ c ≠ a ∧ f = {a, b, c} ∧
    ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ ‖z‖ = 1 ∧ 0 < inner ℝ x (cr y z) ∧
    ang a = corner x y z ∧ ang b = corner y z x ∧ ang c = corner z x y ∧
    (∀ p ∈ tri x y z, ∀ q ∈ tri x y z, dist p q ≤ dist (φ p) (φ q)) ∧ φ '' tri x y z ⊆ R

open Triangulated Triangulation in
theorem IsFace.excess_le {ang : Finset V → V → ℝ} {f : Finset V} {R : Set M}
    (h : IsFace (ang f) f R) :
    0 ≤ excess ang f ∧ ENNReal.ofReal (4 / π * excess ang f) ≤ μH[2] R := by
  obtain ⟨a, b, c, x, y, z, φ, hab, hbc, hca, hf, hx, hy, hz, hd, ha, hb, hc, hφ, hR⟩ := h
  have hπ := pi_pos
  have he : excess ang f = corner x y z + corner y z x + corner z x y - π := by
    have : ∑ v ∈ f, ang f v = ang f a + (ang f b + ang f c) := by
      conv_lhs => rw [hf]
      rw [Finset.sum_insert (by simp [hab, hca.symm]), Finset.sum_pair hbc, ← hf]
    rw [excess, this, ha, hb, hc]; ring
  have hg := girard hx hy hz hd
  rw [← he] at hg
  have h16 := sixteen_le_sph
  have h0 : 0 ≤ excess ang f := by
    have h1 : 0 ≤ sph.real univ / (4 * π) * excess ang f := hg ▸ measureReal_nonneg
    exact nonneg_of_mul_nonneg_right h1 (by positivity)
  refine ⟨h0, ?_⟩
  have hfin : μH[2] (tri x y z) ≠ ∞ := by
    have hsub : tri x y z ⊆ Metric.sphere 0 1 := fun p hp => mem_sphere_zero_iff_norm.2 hp.1
    refine ((measure_mono hsub).trans_lt ?_).ne
    have := measure_lt_top sph univ
    rwa [sph, Measure.restrict_apply_univ] at this
  have h1 : 4 / π * excess ang f ≤ (μH[2] : Measure E3).real (tri x y z) := by
    rw [hg]
    refine mul_le_mul_of_nonneg_right ?_ h0
    rw [div_le_div_iff₀ hπ (by positivity)]
    nlinarith
  calc ENNReal.ofReal (4 / π * excess ang f)
      ≤ μH[2] (tri x y z) := by
        rw [← ENNReal.ofReal_toReal hfin]; exact ENNReal.ofReal_le_ofReal h1
    _ ≤ μH[2] (φ '' tri x y z) := by
        have hanti : AntilipschitzWith 1 fun p : tri x y z => φ p := by
          refine AntilipschitzWith.of_le_mul_dist fun p q => ?_
          rw [NNReal.coe_one, one_mul]; exact hφ p p.2 q q.2
        have k1 := hanti.le_hausdorffMeasure_image (d := 2) (by norm_num) univ
        have k2 := (isometry_subtype_coe (s := tri x y z)).hausdorffMeasure_image (d := 2)
          (Or.inl (by norm_num)) univ
        rw [image_univ, Subtype.range_coe] at k2
        rw [k2]
        refine k1.trans ?_
        rw [ENNReal.coe_one, ENNReal.one_rpow, one_mul, image_univ, image_eq_range]
    _ ≤ μH[2] R := measure_mono hR

/-- A disk in `M` glued from spherical triangles. The condition `link` says that interior vertices
have total angle at least `2 π`, and boundary vertices at least `π`: the disk has curvature at most
`1`, and its boundary is nowhere convex. -/
structure SphericalDisk (M : Type*) [MetricSpace M] [MeasurableSpace M] [BorelSpace M]
    (V : Type*) [DecidableEq V] where
  /-- The triangulation. -/
  K : Triangulated.Triangulation V
  /-- The angles. -/
  ang : Finset V → V → ℝ
  /-- The place of each triangle in `M`. -/
  region : Finset V → Set M
  euler : K.euler = 1
  face : ∀ f ∈ K.faces, IsFace (ang f) f (region f)
  measurable : ∀ f ∈ K.faces, MeasurableSet (region f)
  disjoint : (K.faces : Set (Finset V)).PairwiseDisjoint region
  link : ∀ v ∈ K.verts, K.curv ang v ≤ 0

open Triangulated Triangulation in
/-- **A disk of spherical triangles with nonpositive vertex curvature has at least the area of the
hemisphere.** -/
theorem SphericalDisk.eight_le (D : SphericalDisk M V) : (8 : ℝ≥0∞) ≤ μH[2] (univ : Set M) := by
  have h1 := D.K.two_pi_euler_le D.ang D.link
  rw [D.euler] at h1
  have hπ := pi_pos
  calc (8 : ℝ≥0∞) = ENNReal.ofReal 8 := by simp
    _ ≤ ENNReal.ofReal (∑ f ∈ D.K.faces, 4 / π * excess D.ang f) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [← Finset.mul_sum]
        have := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 4 / π)
        have e : 4 / π * (2 * π * ((1 : ℤ) : ℝ)) = 8 := by push_cast; field_simp; norm_num
        rwa [e] at this
    _ = ∑ f ∈ D.K.faces, ENNReal.ofReal (4 / π * excess D.ang f) :=
        ENNReal.ofReal_sum_of_nonneg fun f hf =>
          mul_nonneg (by positivity) (D.face f hf).excess_le.1
    _ ≤ ∑ f ∈ D.K.faces, μH[2] (D.region f) :=
        Finset.sum_le_sum fun f hf => (D.face f hf).excess_le.2
    _ = μH[2] (⋃ f ∈ D.K.faces, D.region f) :=
        (measure_biUnion_finset D.disjoint D.measurable).symm
    _ ≤ μH[2] univ := measure_mono (subset_univ _)

open ShortLoop in
/-- **The theorem on short loops without the Gauss-Bonnet assumption.** Let `M` be a filling of any
genus with curvature at most `1` in the sense of small triangles. If every isometric circle shorter
than `2 π` can be contracted, and contractible ones bound a disk glued from spherical triangles as
in `SphericalDisk`, then `M` has at least the area of the hemisphere. -/
theorem eight_le_muH_of_triangulated [CompactSpace M] (F : IsometricFilling M)
    (geo : Geodesic M) (hloc : LocallyCatOne M)
    (hloop : ∀ ℓ ∈ Ioo 0 (2 * π), ∀ (e : AddCircle ℓ → M) (he : Isometry e),
      ContinuousMap.Nullhomotopic ⟨e, he.continuous⟩)
    (hdisk : ∀ ℓ ∈ Ioo 0 (2 * π), ∀ (e : AddCircle ℓ → M) (he : Isometry e),
      ContinuousMap.Nullhomotopic ⟨e, he.continuous⟩ →
        ∃ D : SphericalDisk M V, frontier (⋃ f ∈ D.K.faces, D.region f) ⊆ range e) :
    (8 : ℝ≥0∞) ≤ μH[2] (univ : Set M) := by
  rcases catOneAt_or_circle geo hloc with h | ⟨ℓ, hℓ, e, he⟩
  · exact CatOneFilling.eight_le_muH_of_catOne F (h _)
  · obtain ⟨D, -⟩ := hdisk ℓ hℓ e he (hloop ℓ hℓ e he)
    exact D.eight_le

/-! ### Example: the hemisphere as four right-angled triangles -/

/-- The pole `4` and the four points `0, 1, 2, 3` of the equator. -/
noncomputable def octPt : Fin 5 → E3 :=
  ![!₂[1, 0, 0], !₂[0, 1, 0], !₂[-1, 0, 0], !₂[0, -1, 0], !₂[0, 0, 1]]

/-- Four triangles around the pole. -/
def octK : Triangulated.Triangulation (Fin 5) where
  faces := {{4, 0, 1}, {4, 1, 2}, {4, 2, 3}, {4, 3, 0}}
  card_face := by decide
  card_edge := by decide
  card_bdry := by decide

theorem octK_euler : octK.euler = 1 := by decide

theorem corner_right {x y z : E3} (h : inner ℝ (dir x y) (dir x z) = 0) :
    corner x y z = π / 2 := inner_eq_zero_iff_angle_eq_pi_div_two _ _ |>.1 h

/-- A right-angled triangle with corners `4, i, j` is a face. -/
theorem octFace (i j : Fin 5) (hi : (4 : Fin 5) ≠ i) (hij : i ≠ j) (hj : j ≠ 4)
    (h1 : cr (octPt i) (octPt j) = octPt 4) (h2 : cr (octPt j) (octPt 4) = octPt i)
    (h3 : cr (octPt 4) (octPt i) = octPt j) (hn : ∀ k, ‖octPt k‖ = 1)
    (o1 : inner ℝ (octPt 4) (octPt i) = 0) (o2 : inner ℝ (octPt i) (octPt j) = 0)
    (o3 : inner ℝ (octPt j) (octPt 4) = 0) :
    IsFace (M := E3) (fun _ => π / 2) {4, i, j}
      {p | ‖p‖ = 1 ∧ ∀ v ∈ ({4, i, j} : Finset (Fin 5)), 0 < inner ℝ (octPt v) p} := by
  have o1' := (real_inner_comm (octPt 4) (octPt i)).trans o1
  have o2' := (real_inner_comm (octPt i) (octPt j)).trans o2
  have o3' := (real_inner_comm (octPt j) (octPt 4)).trans o3
  refine ⟨4, i, j, octPt 4, octPt i, octPt j, id, hi, hij, hj, rfl, hn _, hn _, hn _, ?_, ?_, ?_,
    ?_, fun p _ q _ => le_rfl, ?_⟩
  · rw [h1, real_inner_self_eq_norm_sq, hn]; norm_num
  · refine (corner_right ?_).symm
    simp [dir, o1, o3', o2]
  · refine (corner_right ?_).symm
    simp [dir, o1', o2, o3]
  · refine (corner_right ?_).symm
    simp [dir, o2', o3, o1]
  · rintro _ ⟨p, ⟨hp, k1, k2, k3⟩, rfl⟩
    rw [h1] at k1
    rw [h2] at k2
    rw [h3] at k3
    refine ⟨hp, fun v hv => ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · exact k1
    · exact k2
    · exact k3

/-- **The hemisphere is a disk of spherical triangles**, so `SphericalDisk` is not empty. -/
noncomputable def octDisk : SphericalDisk E3 (Fin 5) where
  K := octK
  ang := fun _ _ => π / 2
  region := fun f => {p | ‖p‖ = 1 ∧ ∀ v ∈ f, 0 < inner ℝ (octPt v) p}
  euler := octK_euler
  face := by
    have hn : ∀ k, ‖octPt k‖ = 1 := fun k => by
      refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 ?_
      rw [norm_sq_E3]
      fin_cases k <;> simp [octPt]
    have hc : ∀ i j k : Fin 5, (i, j, k) ∈ ({(0, 1, 4), (1, 4, 0), (4, 0, 1), (1, 2, 4), (2, 4, 1),
        (4, 1, 2), (2, 3, 4), (3, 4, 2), (4, 2, 3), (3, 0, 4), (0, 4, 3), (4, 3, 0)} :
        Finset (Fin 5 × Fin 5 × Fin 5)) →
        cr (octPt i) (octPt j) = octPt k ∧ inner ℝ (octPt i) (octPt j) = 0 := by
      intro i j k h
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      · refine ⟨?_, by simp [inner_E3, octPt]⟩
        ext l
        fin_cases l <;> simp [cr, octPt]
    have key : ∀ i j : Fin 5, (4 : Fin 5) ≠ i → i ≠ j → j ≠ 4 →
        (i, j) ∈ ({(0, 1), (1, 2), (2, 3), (3, 0)} : Finset (Fin 5 × Fin 5)) →
        IsFace (M := E3) (fun _ => π / 2) {4, i, j}
          {p | ‖p‖ = 1 ∧ ∀ v ∈ ({4, i, j} : Finset (Fin 5)), 0 < inner ℝ (octPt v) p} := by
      intro i j h1 h2 h3 h
      have a := And.intro (hc i j 4 (by revert i j; decide))
        (And.intro (hc j 4 i (by revert i j; decide)) (hc 4 i j (by revert i j; decide)))
      obtain ⟨a1, a2, a3⟩ := a
      exact octFace i j h1 h2 h3 a1.1 a2.1 a3.1 hn a3.2 a1.2 a2.2
    intro f hf
    simp only [octK, Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact key 0 1 (by decide) (by decide) (by decide) (by decide)
    · exact key 1 2 (by decide) (by decide) (by decide) (by decide)
    · exact key 2 3 (by decide) (by decide) (by decide) (by decide)
    · exact key 3 0 (by decide) (by decide) (by decide) (by decide)
  measurable := fun f _ => by
    have : {p : E3 | ‖p‖ = 1 ∧ ∀ v ∈ f, 0 < inner ℝ (octPt v) p} =
        Metric.sphere 0 1 ∩ ⋂ v ∈ f, {p | 0 < inner ℝ (octPt v) p} := by
      ext p; simp
    rw [this]
    exact Metric.isClosed_sphere.measurableSet.inter
      (f.measurableSet_biInter fun v _ => measurableSet_pos _)
  disjoint := by
    have opp : ∀ f ∈ octK.faces, ∀ g ∈ octK.faces, f ≠ g →
        (0 ∈ f ∧ 2 ∈ g) ∨ (2 ∈ f ∧ 0 ∈ g) ∨ (1 ∈ f ∧ 3 ∈ g) ∨ (3 ∈ f ∧ 1 ∈ g) := by decide
    intro f hf g hg hfg
    refine disjoint_left.2 fun p ⟨_, h1⟩ ⟨_, h2⟩ => ?_
    have e0 : inner ℝ (octPt 0) p = p 0 := by simp [inner_E3, octPt]
    have e1 : inner ℝ (octPt 1) p = p 1 := by simp [inner_E3, octPt]
    have e2 : inner ℝ (octPt 2) p = -p 0 := by simp [inner_E3, octPt]
    have e3 : inner ℝ (octPt 3) p = -p 1 := by simp [inner_E3, octPt]
    rcases opp f hf g hg hfg with ⟨k1, k2⟩ | ⟨k1, k2⟩ | ⟨k1, k2⟩ | ⟨k1, k2⟩ <;>
    · have l1 := h1 _ k1
      have l2 := h2 _ k2
      simp only [e0, e1, e2, e3] at l1 l2
      linarith
  link := by
    have hc : ∀ v ∈ octK.verts, (octK.faces.filter (v ∈ ·)).card =
        if v ∈ octK.bdryVerts then 2 else 4 := by decide
    intro v hv
    rw [Triangulated.Triangulation.curv, Triangulated.Triangulation.totalAngle, Finset.sum_const,
      hc v hv]
    split_ifs <;> simp only [nsmul_eq_mul] <;> push_cast <;> linarith

end GromovFillingArea.Girard
