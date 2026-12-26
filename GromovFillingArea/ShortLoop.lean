/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.SphericalGluing
public import GromovFillingArea.SpinScalarCurvature
public import Mathlib.Topology.Homotopy.Contractible

/-!
# Short loops: locally CAT(1) spaces are CAT(1) unless they contain a short closed geodesic

Let `X` be a compact geodesic space in which small triangles satisfy the CAT(1) condition
(`LocallyCatOne`). Then either the CAT(1) condition holds for all triangles of perimeter below
`2 π`, or `X` contains an isometric copy of a circle of length less than `2 π`
(`catOneAt_or_circle`).

Proof. If shortest paths between points at distance below `ρ` are unique, they depend
continuously on their endpoints (`Uniq.close`), so a triangle of perimeter below `2 ρ` can be
cut into thin ones and is good (`Uniq.good`). For `ρ = π` this is the CAT(1) condition.
Otherwise take a closest pair of points with two shortest paths between them; the two paths form
an isometric circle (`exists_circle`).

For fillings: if every isometric circle shorter than `2 π` can be contracted (the condition on
short loops), and contractible ones bound a disk to which Gauss-Bonnet applies, then the area is
at least that of the hemisphere (`eight_le_muH_of_locallyCatOne`).
-/

@[expose] public section

open Real Set Filter Topology MeasureTheory
open scoped ENNReal

namespace GromovFillingArea.ShortLoop

open CatOneFilling

variable {X : Type*} [MetricSpace X] {x y p : X} {a b c r ρ : ℝ} {σ τ f g h : ℝ → X}

/-! ### Uniform size of the small triangles -/

/-- Every point has a neighbourhood in which short triangles satisfy the CAT(1) condition. For a
Riemannian surface this says that the curvature is at most `1`, and the rim nowhere convex. -/
def LocallyCatOne (X : Type*) [MetricSpace X] : Prop :=
  ∀ q : X, ∃ r > 0, ∀ x ∈ Metric.ball q r, ∀ (γ η : ℝ → X) (a b : ℝ), IsGeod x γ a →
    IsGeod x η b → a ≤ r → b ≤ r → ∀ s ∈ Ioc 0 a, ∀ t ∈ Ioc 0 b,
      compCos γ η a b ≤ compCos γ η s t

theorem LocallyCatOne.exists_locCat [CompactSpace X] (h : LocallyCatOne X) :
    ∃ r > 0, r ≤ 1 ∧ LocCat X r := by
  classical
  choose R hR0 hR using h
  obtain ⟨T, hT⟩ := isCompact_univ.elim_finite_subcover (fun q : X => Metric.ball q (R q))
    (fun q => Metric.isOpen_ball) (fun q _ => mem_iUnion.2 ⟨q, Metric.mem_ball_self (hR0 q)⟩)
  obtain ⟨r, hr0, hr1, hr⟩ : ∃ r > 0, r ≤ 1 ∧ ∀ q ∈ T, r ≤ R q := by
    clear hT
    induction T using Finset.induction_on with
    | empty => exact ⟨1, one_pos, le_rfl, by simp⟩
    | insert q T _ ih =>
      obtain ⟨r, h0, h1, h2⟩ := ih
      refine ⟨min r (R q), lt_min h0 (hR0 q), (min_le_left _ _).trans h1, fun u hu => ?_⟩
      rcases Finset.mem_insert.1 hu with rfl | hu
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (h2 u hu)
  refine ⟨r, hr0, hr1, fun q γ η a b h1 h2 h3 h4 => ?_⟩
  obtain ⟨u, hu, hq⟩ := mem_iUnion₂.1 (hT (mem_univ q))
  exact hR u q hq γ η a b h1 h2 (h3.trans (hr u hu)) (h4.trans (hr u hu))

/-! ### Points between two points -/

/-- `z` lies on a shortest path from `x` to `y`. -/
def Btw (x z y : X) : Prop := dist x z + dist z y = dist x y

theorem Seg.btw (h : Seg σ x y a) {t : ℝ} (ht : t ∈ Icc 0 a) :
    Btw x (σ t) y ∧ dist x (σ t) = t := by
  have h1 := (h.left ht).length
  exact ⟨by rw [Btw, h1, (h.right ht).length, h.length]; ring, h1⟩

theorem Btw.symm {z : X} (h : Btw x z y) : Btw y z x := by
  unfold Btw at *; rw [dist_comm y z, dist_comm z x, dist_comm y x]; linarith

theorem Btw.exists_seg (geo : Geodesic X) {z : X} (h : Btw x z y) :
    ∃ σ, Seg σ x y (dist x y) ∧ σ (dist x z) = z := by
  obtain ⟨γ, h1⟩ := geo x z
  obtain ⟨η, h2⟩ := geo z y
  unfold Btw at h
  set A := dist x z with hA
  set B := dist z y with hB
  have hA0 : 0 ≤ A := h1.nonneg
  have hB0 : 0 ≤ B := h2.nonneg
  let σ : ℝ → X := fun t => if t ≤ A then γ t else η (t - A)
  have mixed : ∀ s ∈ Icc 0 A, ∀ t ∈ Icc 0 B, dist (γ s) (η t) = A + t - s := by
    intro s hs t ht
    have e1 := (h1.left hs).length
    have e2 := (h1.right hs).length
    have e3 := (h2.left ht).length
    have e4 := (h2.right ht).length
    have k1 := dist_triangle (γ s) z (η t)
    have k2 := dist_triangle x (γ s) y
    have k3 := dist_triangle (γ s) (η t) y
    linarith
  have hσ : σ A = z := by simp only [σ, le_refl, ite_true]; exact h1.stop
  refine ⟨σ, ⟨⟨by simp only [σ, hA0, ite_true]; exact h1.geod.start, ?_⟩, ?_, dist_nonneg⟩, hσ⟩
  · intro s hs t ht
    rw [← h] at hs ht
    simp only [σ]
    split_ifs with k1 k2 k2
    · exact h1.geod.dist_eq s ⟨hs.1, k1⟩ t ⟨ht.1, k2⟩
    · rw [not_le] at k2
      rw [mixed s ⟨hs.1, k1⟩ _ ⟨by linarith, by linarith [ht.2]⟩, abs_sub_comm,
        abs_of_nonneg (by linarith)]
      ring
    · rw [not_le] at k1
      rw [dist_comm, mixed t ⟨ht.1, k2⟩ _ ⟨by linarith, by linarith [hs.2]⟩,
        abs_of_nonneg (by linarith)]
      ring
    · rw [not_le] at k1 k2
      rw [h2.geod.dist_eq _ ⟨by linarith, by linarith [hs.2]⟩ _ ⟨by linarith, by linarith [ht.2]⟩]
      congr 1; ring
  · simp only [σ]
    split_ifs with k
    · have hB' : B = 0 := by linarith
      rw [show dist x y = A by linarith, h1.stop]
      exact dist_eq_zero.1 (hB ▸ hB')
    · rw [show dist x y - A = B by linarith]; exact h2.stop

/-! ### Unique shortest paths -/

/-- Points at distance less than `ρ` are joined by only one shortest path. -/
def Uniq (X : Type*) [MetricSpace X] (ρ : ℝ) : Prop :=
  ∀ x y z z' : X, dist x y < ρ → Btw x z y → Btw x z' y → dist x z = dist x z' → z = z'

theorem Uniq.eq (U : Uniq X ρ) (hσ : Seg σ x y a) (hτ : Seg τ x y a) (ha : a < ρ) {t : ℝ}
    (ht : t ∈ Icc 0 a) : σ t = τ t := by
  have h1 := hσ.btw ht
  have h2 := hτ.btw ht
  exact U x y _ _ (by rwa [hσ.length]) h1.1 h2.1 (h1.2.trans h2.2.symm)

theorem isClosed_and {Y : Type*} [TopologicalSpace Y] {P Q : Y → Prop} (hP : IsClosed {y | P y})
    (hQ : IsClosed {y | Q y}) : IsClosed {y | P y ∧ Q y} := hP.inter hQ

/-- Unique shortest paths depend continuously on their endpoint. -/
theorem Uniq.close [CompactSpace X] (U : Uniq X ρ) {R ε : ℝ} (hR : R < ρ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ p x x' z z' : X, dist p x ≤ R → dist x x' ≤ δ → Btw p z x → Btw p z' x' →
      dist p z = dist p z' → dist z z' ≤ ε := by
  let K : Set (X × X × X × X × X) := {q | dist q.1 q.2.1 ≤ R ∧
    dist q.1 q.2.2.2.1 + dist q.2.2.2.1 q.2.1 = dist q.1 q.2.1 ∧
    dist q.1 q.2.2.2.2 + dist q.2.2.2.2 q.2.2.1 = dist q.1 q.2.2.1 ∧
    dist q.1 q.2.2.2.1 = dist q.1 q.2.2.2.2 ∧ ε ≤ dist q.2.2.2.1 q.2.2.2.2}
  have hK : IsCompact K := by
    refine IsClosed.isCompact ?_
    refine isClosed_and (isClosed_le ?_ ?_) (isClosed_and (isClosed_eq ?_ ?_)
      (isClosed_and (isClosed_eq ?_ ?_) (isClosed_and (isClosed_eq ?_ ?_)
      (isClosed_le ?_ ?_)))) <;> fun_prop
  rcases K.eq_empty_or_nonempty with hE | hne
  · refine ⟨1, one_pos, fun p x x' z z' h1 _ h3 h4 h5 => ?_⟩
    by_contra hcon
    have : (p, x, x', z, z') ∈ K := ⟨h1, h3, h4, h5, (not_le.1 hcon).le⟩
    rw [hE] at this; exact this
  · obtain ⟨q, hq, hmin⟩ := hK.exists_isMinOn hne
      (f := fun q => dist q.2.1 q.2.2.1) (by fun_prop)
    have hpos : 0 < dist q.2.1 q.2.2.1 := by
      refine dist_nonneg.lt_of_ne' fun h0 => ?_
      obtain ⟨h1, h2, h3, h4, h5⟩ := hq
      rw [← dist_eq_zero.1 h0] at h3
      have := U _ _ _ _ (h1.trans_lt hR) h2 h3 h4
      rw [this, dist_self] at h5; linarith
    refine ⟨dist q.2.1 q.2.2.1 / 2, by positivity, fun p x x' z z' h1 h2 h3 h4 h5 => ?_⟩
    by_contra hcon
    have hmem : (p, x, x', z, z') ∈ K := ⟨h1, h3, h4, h5, (not_le.1 hcon).le⟩
    have := hmin hmem
    simp only [mem_ofPred_eq] at this
    linarith

/-- **Triangles of perimeter below `2 ρ` are good** if points at distance below `ρ ≤ π` are joined
by only one shortest path. -/
theorem Uniq.good [CompactSpace X] (U : Uniq X ρ) (hρ : ρ ≤ π) (hl : LocCat X r) (hr : 0 < r)
    (hr1 : r ≤ 1) (geo : Geodesic X) {z : X} (hf : Seg f p x a) (hg : Seg g p z b)
    (hh : Seg h x z c) (hper : a + b + c < 2 * ρ) : Good f g h a b c := by
  set R := (a + b + c) / 2 with hR
  set r' := min r (π - R) with hr'
  have hr'0 : 0 < r' := lt_min hr (by linarith)
  have hr'r : r' ≤ r := min_le_left _ _
  have hr'R : r' ≤ π - R := min_le_right _ _
  have hl' := hl.mono hr'r
  obtain ⟨δ₀, hδ₀, close⟩ := U.close (R := R) (ε := r' / 4) (by linarith) (by linarith)
  set δ := min δ₀ (r' / 4) with hδ
  have hδ0 : 0 < δ := lt_min hδ₀ (by linarith)
  have hδ1 : δ ≤ δ₀ := min_le_left _ _
  have hδ2 : δ ≤ r' / 4 := min_le_right _ _
  have dxz := hh.length
  have t1 : c ≤ a + b := by
    have := dist_triangle_left x z p
    rwa [hf.length, hg.length, dxz] at this
  -- the distance from `p` to the base
  have hdu : ∀ u ∈ Icc 0 c, dist p (h u) ≤ R ∧ dist p (h u) ≤ b + (c - u) := by
    intro u hu
    have e1 := (hh.left hu).length
    have e2 := (hh.right hu).length
    have k1 := dist_triangle p x (h u)
    have k2 := dist_triangle p z (h u)
    rw [hf.length, e1] at k1
    rw [hg.length, dist_comm z, e2] at k2
    exact ⟨by linarith, k2⟩
  -- thin triangles with apex `p`
  have hthin : ∀ u ∈ Icc 0 c, ∀ v ∈ Icc 0 c, |u - v| ≤ δ → ∀ σ τ : ℝ → X, ∀ a' b' : ℝ,
      Seg σ p (h u) a' → Seg τ p (h v) b' → AllGood σ τ a' b' := by
    intro u hu v hv huv σ τ a' b' h1 h2
    have huv' : dist (h u) (h v) ≤ δ := by rw [hh.geod.dist_eq u hu v hv]; exact huv
    have e1 := (hdu u hu).1
    have e2 := (hdu v hv).1
    rw [h1.length] at e1
    rw [h2.length] at e2
    refine thin hl' hr'0 (hr'r.trans hr1) geo h1.geod h2.geod (by linarith) (by linarith)
      (by linarith) (fun t ht0 hta htb => ?_) a' ⟨h1.nonneg, le_rfl⟩ b' ⟨h2.nonneg, le_rfl⟩ ?_
    · have k1 := h1.btw ⟨ht0, hta⟩
      have k2 := h2.btw ⟨ht0, htb⟩
      exact close p _ _ _ _ (hdu u hu).1 (huv'.trans hδ1) k1.1 k2.1 (k1.2.trans k2.2.symm)
    · have := abs_dist_sub_le (h u) (h v) p
      rw [dist_comm (h u) p, dist_comm (h v) p, h1.length, h2.length] at this
      linarith
  have hx : h 0 = x := hh.geod.start
  have key : ∀ n : ℕ, ∀ u ∈ Icc 0 c, u ≤ n * δ → ∀ (g' : ℝ → X) (b' : ℝ), Seg g' p (h u) b' →
      Good f g' h a b' u := by
    intro n
    induction n with
    | zero =>
      intro u hu hun g' b' hg'
      rw [Nat.cast_zero, zero_mul] at hun
      have hu0 : u = 0 := le_antisymm hun hu.1
      refine hthin 0 ⟨le_rfl, hh.nonneg⟩ u hu (by rw [hu0]; simpa using hδ0.le) f g' a b'
        (by rwa [hx]) hg' h u ?_
      rw [hf.stop, hg'.stop]; exact hh.left hu
    | succ n ih =>
      intro u hu hun g' b' hg'
      push_cast at hun
      rcases le_or_gt u δ with hsmall | hbig
      · refine hthin 0 ⟨le_rfl, hh.nonneg⟩ u hu
          (by rw [zero_sub, abs_neg, abs_of_nonneg hu.1]; exact hsmall) f g' a b'
          (by rwa [hx]) hg' h u ?_
        rw [hf.stop, hg'.stop]; exact hh.left hu
      have hu0 : u - δ ∈ Icc 0 c := ⟨by linarith, by linarith [hu.2]⟩
      obtain ⟨m, hm⟩ := geo p (h (u - δ))
      have G1 := ih (u - δ) hu0 (by linarith) m _ hm
      have hsub := (hh.left hu).right (s := u - δ) ⟨by linarith, by linarith⟩
      rw [sub_sub_cancel] at hsub
      have G2 := hthin (u - δ) hu0 u hu
        (by rw [sub_sub_cancel_left, abs_neg, abs_of_pos hδ0]) m g' _ b' hm hg'
        (shift h (u - δ)) δ (by rw [hm.stop, hg'.stop]; exact hsub)
      have hb' := (hdu u hu).2
      rw [hg'.length] at hb'
      have G := glue hl hr (a := u - δ) (a' := δ) (sub_add_cancel u δ) (hh.left hu)
        (by linarith) hδ0 (by linarith [hu.2]) hf.rev hg'.rev hm.rev (by linarith)
        G1.rot.swap G2.rot.swap
      have := G.swap.rot
      rwa [rev_rev, rev_rev] at this
  obtain ⟨n, hn⟩ := exists_nat_ge (c / δ)
  rw [div_le_iff₀ hδ0] at hn
  exact key n c ⟨hh.nonneg, le_rfl⟩ hn g b (by rwa [hh.stop])

/-- **Unique shortest paths below length `π` give the CAT(1) condition.** -/
theorem Uniq.catOneAt [CompactSpace X] (U : Uniq X π) (hl : LocCat X r) (hr : 0 < r)
    (hr1 : r ≤ 1) (geo : Geodesic X) (p : X) : CatOneAt p := by
  have mono1 : ∀ (γ η : ℝ → X) (a b : ℝ), IsGeod p γ a → IsGeod p η b → a < π → b < π →
      a + b + dist (γ a) (η b) < 2 * π → 0 < b → ∀ s ∈ Ioc 0 a,
      compCos γ η a b ≤ compCos γ η s b ∧ s + b + dist (γ s) (η b) < 2 * π := by
    intro γ η a b hγ hη ha hb hper hb0 s hs
    have hsI : s ∈ Icc 0 a := ⟨hs.1.le, hs.2⟩
    have Sγ : Seg γ p (γ a) a := ⟨hγ, rfl, hs.1.le.trans hs.2⟩
    have Sη : Seg η p (η b) b := ⟨hη, rfl, hb0.le⟩
    have t1 := dist_triangle (γ s) (γ a) (η b)
    have t2 := dist_triangle_left (γ s) (η b) p
    rw [(Sγ.right hsI).length] at t1
    rw [(Sγ.left hsI).length, Sη.length] at t2
    refine ⟨?_, by linarith⟩
    rcases hs.2.eq_or_lt with rfl | hsa
    · exact le_rfl
    obtain ⟨m, hm⟩ := geo (γ s) (η b)
    obtain ⟨k, hk⟩ := geo (γ a) (η b)
    have G1 := U.good le_rfl hl hr hr1 geo (Sγ.left hsI) Sη hm (by linarith)
    have G2 := U.good le_rfl hl hr hr1 geo (Sγ.right hsI) hm hk (by linarith)
    have St := stewart hl hr (a := s) (a' := a - s) (by rw [add_sub_cancel]; exact Sγ) hs.1
      (by linarith) (by linarith) hm (by linarith) G1.snd G2.fst
    rw [add_sub_cancel, Sη.length, sin_sub] at St
    have sb := sin_pos_of_pos_of_lt_pi hb0 hb
    have ss := sin_pos_of_pos_of_lt_pi hs.1 (by linarith)
    have sa := sin_pos_of_pos_of_lt_pi (hs.1.trans hsa) ha
    rw [compCos, compCos, div_le_div_iff₀ (mul_pos sa sb) (mul_pos ss sb)]
    linear_combination sin b * St
  refine ⟨fun x _ => ?_, fun γ η a b hγ hη ha hb hper s hs t ht => ?_⟩
  · obtain ⟨γ, h⟩ := geo p x
    exact ⟨γ, h.geod, h.stop⟩
  · have hb0 := ht.1.trans_le ht.2
    obtain ⟨h1, h2⟩ := mono1 γ η a b hγ hη ha hb hper hb0 s hs
    obtain ⟨h3, -⟩ := mono1 η γ b s hη (hγ.mono hs.2) hb (hs.2.trans_lt ha)
      (by rw [dist_comm]; linarith) hs.1 t ht
    rw [compCos_comm η γ b s, compCos_comm η γ t s] at h3
    exact h1.trans h3

/-! ### Two shortest paths between the same points -/

theorem digon_dist_le (hl : LocCat X r) (hr : 0 < r) {L s t : ℝ} (hσ : Seg σ x y L)
    (hτ : Seg τ x y L) (hL : L < π) (hs : s ∈ Ioo 0 L) (ht : t ∈ Ioo 0 L) {m : ℝ → X}
    (hm : Seg m (σ s) (τ t) c) (H₁ : Hinge (rev σ s) s m c)
    (H₂ : Hinge (shift σ s) (L - s) m c) : c ≤ |s - t| := by
  have hsI : s ∈ Icc 0 L := ⟨hs.1.le, hs.2.le⟩
  have htI : t ∈ Icc 0 L := ⟨ht.1.le, ht.2.le⟩
  have e1 := (hτ.left htI).length
  have e2 := (hτ.right htI).length
  have t1 := dist_triangle_left (σ s) (τ t) x
  have t2 := dist_triangle_right (σ s) (τ t) y
  rw [hm.length, (hσ.left hsI).length, e1] at t1
  rw [hm.length, (hσ.right hsI).length, e2] at t2
  have St := stewart hl hr (a := s) (a' := L - s) (by rw [add_sub_cancel]; exact hσ) hs.1
    (by linarith [hs.2]) (by linarith) hm (by linarith) H₁ H₂
  rw [add_sub_cancel, e1, dist_comm y, e2, sin_sub, cos_sub] at St
  have sL := sin_pos_of_pos_of_lt_pi (hs.1.trans hs.2) hL
  have h1 : cos (s - t) ≤ cos c := by
    refine le_of_mul_le_mul_left ?_ sL
    rw [cos_sub]; linarith
  by_contra hcon
  have := cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith : c ≤ π) (not_le.1 hcon)
  rw [cos_abs] at this
  linarith

/-- Two shortest paths with the same endpoints that stay close to each other coincide. -/
theorem digon_eq (hl : LocCat X r) (hr : 0 < r) (hr1 : r ≤ 1) (geo : Geodesic X) {L : ℝ}
    (hσ : Seg σ x y L) (hτ : Seg τ x y L) (hL : L < π) (hLr : 2 * L + r < 2 * π)
    (near : ∀ t ∈ Icc 0 L, dist (σ t) (τ t) ≤ r / 4) {t : ℝ} (ht : t ∈ Ioo 0 L) : σ t = τ t := by
  have htI : t ∈ Icc 0 L := ⟨ht.1.le, ht.2.le⟩
  have htI' : L - t ∈ Icc 0 L := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  obtain ⟨m, hm⟩ := geo (σ t) (τ t)
  have h0 : |t - t| ≤ r / 4 := by simpa using (by linarith : 0 ≤ r / 4)
  have h0' : |L - t - (L - t)| ≤ r / 4 := by simpa using (by linarith : 0 ≤ r / 4)
  have G1 := thin hl hr hr1 geo hσ.geod hτ.geod hL hL (by linarith)
    (fun u h1 h2 _ => near u ⟨h1, h2⟩) t htI t htI h0 m _ hm
  have G2 := thin hl hr hr1 geo hσ.rev.geod hτ.rev.geod hL hL (by linarith)
    (fun u h1 h2 _ => near (L - u) ⟨by linarith, by linarith⟩) (L - t) htI' (L - t) htI' h0' m
    (dist (σ t) (τ t)) (by simp only [rev, sub_sub_cancel]; exact hm)
  have H2 := G2.snd
  rw [rev_rev_sub] at H2
  have := digon_dist_le hl hr hσ hτ hL ht ht hm G1.snd H2
  rw [sub_self, abs_zero] at this
  exact dist_le_zero.1 this

/-! ### A closed curve made of two shortest paths -/

theorem circle_isometry (hρ : 0 < ρ) (hσ : Seg σ x y ρ) (hτ : Seg τ x y ρ)
    (hd : ∀ s ∈ Icc 0 ρ, ∀ t ∈ Icc 0 ρ,
      dist (σ s) (τ t) = min (s + t) (2 * ρ - (s + t))) :
    ∃ e : AddCircle (2 * ρ) → X, Isometry e := by
  have : Fact (0 < 2 * ρ) := ⟨by linarith⟩
  let w : ℝ → X := fun u => if 0 ≤ u then σ u else τ (-u)
  have hw : ∀ u ∈ Ioc (-ρ) ρ, ∀ v ∈ Ioc (-ρ) ρ,
      dist (w u) (w v) = min |u - v| (2 * ρ - |u - v|) := by
    intro u hu v hv
    simp only [w]
    split_ifs with h1 h2 h2
    · rw [hσ.geod.dist_eq u ⟨h1, hu.2⟩ v ⟨h2, hv.2⟩, min_eq_left]
      have : |u - v| ≤ ρ := abs_le.2 ⟨by linarith [hv.2], by linarith [hu.2]⟩
      linarith
    · rw [not_le] at h2
      rw [hd u ⟨h1, hu.2⟩ (-v) ⟨by linarith, by linarith [hv.1]⟩, abs_of_nonneg (by linarith),
        show u + -v = u - v by ring]
    · rw [not_le] at h1
      rw [dist_comm, hd v ⟨h2, hv.2⟩ (-u) ⟨by linarith, by linarith [hu.1]⟩, abs_sub_comm,
        abs_of_nonneg (by linarith), show v + -u = v - u by ring]
    · rw [not_le] at h1 h2
      rw [hτ.geod.dist_eq _ ⟨by linarith, by linarith [hu.1]⟩ _ ⟨by linarith, by linarith [hv.1]⟩,
        show |-u - -v| = |u - v| by rw [← abs_neg]; congr 1; ring, min_eq_left]
      have : |u - v| ≤ ρ := abs_le.2 ⟨by linarith [hu.1], by linarith [hv.1]⟩
      linarith
  have hc : ∀ u ∈ Ioc (-ρ) ρ, ∀ v ∈ Ioc (-ρ) ρ,
      dist (u : AddCircle (2 * ρ)) (v : AddCircle (2 * ρ)) =
        min |u - v| (2 * ρ - |u - v|) := by
    intro u hu v hv
    have h2ρ : |2 * ρ| / 2 = ρ := by rw [abs_of_pos (by linarith)]; ring
    have hne : 2 * ρ ≠ 0 := by linarith
    rw [dist_eq_norm, ← AddCircle.coe_sub]
    rcases le_or_gt |u - v| ρ with h | h
    · rw [(AddCircle.norm_coe_eq_abs_iff (2 * ρ) hne).2 (by rwa [h2ρ]), min_eq_left (by linarith)]
    · rw [min_eq_right (by linarith)]
      rcases le_total 0 (u - v) with k | k
      · rw [abs_of_nonneg k] at h ⊢
        have e : |u - v - 2 * ρ| = 2 * ρ - (u - v) := by
          rw [abs_of_nonpos (by linarith [hu.2, hv.1])]; ring
        rw [show ((u - v : ℝ) : AddCircle (2 * ρ)) = ((u - v - 2 * ρ : ℝ) : AddCircle (2 * ρ)) by
          rw [AddCircle.coe_sub _ (u - v) (2 * ρ), AddCircle.coe_period, sub_zero],
          (AddCircle.norm_coe_eq_abs_iff (2 * ρ) hne).2 (by rw [h2ρ, e]; linarith), e]
      · rw [abs_of_nonpos k] at h ⊢
        have e : |u - v + 2 * ρ| = 2 * ρ - -(u - v) := by
          rw [abs_of_nonneg (by linarith [hu.1, hv.2])]; ring
        rw [← AddCircle.coe_add_period (2 * ρ) (u - v),
          (AddCircle.norm_coe_eq_abs_iff (2 * ρ) hne).2 (by rw [h2ρ, e]; linarith), e]
  have hE : ∀ q : AddCircle (2 * ρ), ∃ u ∈ Ioc (-ρ) ρ, (u : AddCircle (2 * ρ)) = q := by
    intro q
    have h1 := (AddCircle.equivIoc (2 * ρ) (-ρ) q).2
    exact ⟨_, ⟨h1.1, by linarith [h1.2]⟩, (AddCircle.equivIoc (2 * ρ) (-ρ)).symm_apply_apply q⟩
  choose u hu hq using hE
  refine ⟨fun q => w (u q), Isometry.of_dist_eq fun q q' => ?_⟩
  rw [hw _ (hu q) _ (hu q'), ← hc _ (hu q) _ (hu q'), hq, hq]

/-- **A closed geodesic from non-unique shortest paths.** If two points at distance below `π` are
joined by two shortest paths, there is an isometric circle shorter than `2 π`. -/
theorem exists_circle [CompactSpace X] (hl : LocCat X r) (hr : 0 < r) (hr1 : r ≤ 1)
    (geo : Geodesic X) (hU : ¬ Uniq X π) :
    ∃ ℓ ∈ Ioo 0 (2 * π), ∃ e : AddCircle ℓ → X, Isometry e := by
  unfold Uniq at hU
  push Not at hU
  obtain ⟨x₀, y₀, z₀, z₀', hL₀, h1, h2, h3, hne⟩ := hU
  set L₀ := dist x₀ y₀ with hL₀def
  set r' := min r (π - L₀) with hr'
  have hr'0 : 0 < r' := lt_min hr (by linarith)
  have hr'r : r' ≤ r := min_le_left _ _
  have hr'L : r' ≤ π - L₀ := min_le_right _ _
  -- two different shortest paths are somewhere at least `r' / 4` apart
  have wide : ∀ x y z z' : X, dist x y ≤ L₀ → Btw x z y → Btw x z' y → dist x z = dist x z' →
      z ≠ z' → ∃ u u' : X, Btw x u y ∧ Btw x u' y ∧ dist x u = dist x u' ∧
        r' / 4 ≤ dist u u' := by
    intro x y z z' hL hz hz' hzz hne
    obtain ⟨σ, hσ, hσz⟩ := hz.exists_seg geo
    obtain ⟨τ, hτ, hτz⟩ := hz'.exists_seg geo
    by_contra hcon
    push Not at hcon
    have near : ∀ t ∈ Icc 0 (dist x y), dist (σ t) (τ t) ≤ r' / 4 := fun t ht => by
      have k1 := hσ.btw ht
      have k2 := hτ.btw ht
      exact (hcon _ _ k1.1 k2.1 (k1.2.trans k2.2.symm)).le
    refine hne ?_
    have hz0 : 0 ≤ dist x z := dist_nonneg
    rcases hz0.eq_or_lt with h0 | h0
    · exact (dist_eq_zero.1 h0.symm).symm.trans (dist_eq_zero.1 (hzz.symm.trans h0.symm))
    have hzy : 0 ≤ dist z y := dist_nonneg
    unfold Btw at hz hz'
    rcases hzy.eq_or_lt with h4 | h4
    · rw [dist_eq_zero.1 h4.symm, dist_eq_zero.1 (by linarith : dist z' y = 0)]
    have := digon_eq (hl.mono hr'r) hr'0 (hr'r.trans hr1) geo hσ hτ (by linarith) (by linarith)
      near (t := dist x z) ⟨h0, by linarith⟩
    rw [hσz, hzz, hτz] at this
    exact this
  -- take the closest pair
  let K : Set (X × X × X × X) := {q | dist q.1 q.2.2.1 + dist q.2.2.1 q.2.1 = dist q.1 q.2.1 ∧
    dist q.1 q.2.2.2 + dist q.2.2.2 q.2.1 = dist q.1 q.2.1 ∧
    dist q.1 q.2.2.1 = dist q.1 q.2.2.2 ∧ r' / 4 ≤ dist q.2.2.1 q.2.2.2}
  have hK : IsCompact K := by
    refine IsClosed.isCompact ?_
    refine isClosed_and (isClosed_eq ?_ ?_) (isClosed_and (isClosed_eq ?_ ?_)
      (isClosed_and (isClosed_eq ?_ ?_) (isClosed_le ?_ ?_))) <;> fun_prop
  obtain ⟨u₀, u₀', k1, k2, k3, k4⟩ := wide x₀ y₀ z₀ z₀' le_rfl h1 h2 h3 hne
  have hmem₀ : (x₀, y₀, u₀, u₀') ∈ K := ⟨k1, k2, k3, k4⟩
  obtain ⟨⟨x, y, z, z'⟩, ⟨m1, m2, m3, m4⟩, hmin⟩ := hK.exists_isMinOn ⟨_, hmem₀⟩
    (f := fun q => dist q.1 q.2.1) (by fun_prop)
  simp only at m1 m2 m3 m4
  have hle := hmin hmem₀
  simp only [mem_ofPred_eq] at hle
  set ρ := dist x y with hρ
  have U : Uniq X ρ := by
    intro x₁ y₁ w w' hlt hw hw' hww
    by_contra hne'
    obtain ⟨v, v', j1, j2, j3, j4⟩ := wide x₁ y₁ w w' (by linarith) hw hw' hww hne'
    have hmem₁ : (x₁, y₁, v, v') ∈ K := ⟨j1, j2, j3, j4⟩
    have := hmin hmem₁
    simp only [mem_ofPred_eq] at this
    linarith
  have hzne : z ≠ z' := fun h => by rw [h, dist_self] at m4; linarith
  obtain ⟨σ, hσ, hσz⟩ := Btw.exists_seg geo m1
  obtain ⟨τ, hτ, hτz⟩ := Btw.exists_seg geo m2
  have hρπ : ρ < π := by linarith
  have hρ0 : 0 < ρ := by
    refine dist_nonneg.lt_of_ne' fun h0 => hzne ?_
    have e1 : dist x z = 0 := le_antisymm (by linarith [dist_nonneg (x := z) (y := y)])
      dist_nonneg
    exact (dist_eq_zero.1 e1).symm.trans (dist_eq_zero.1 (m3.symm.trans e1))
  -- if the two paths meet in between, they coincide
  have meet : ∀ s ∈ Ioo 0 ρ, σ s ≠ τ s := by
    intro s hs hst
    have hsI : s ∈ Icc 0 ρ := ⟨hs.1.le, hs.2.le⟩
    have hzI : dist x z ∈ Icc 0 ρ :=
      ⟨dist_nonneg, by linarith [dist_nonneg (x := z) (y := y)]⟩
    refine hzne ?_
    rw [← hσz, ← hτz, ← m3]
    rcases le_total (dist x z) s with h | h
    · exact U.eq (hσ.left hsI) (by rw [hst]; exact hτ.left hsI) hs.2 ⟨hzI.1, h⟩
    · have k1 := hσ.right hsI
      have k2 := hτ.right hsI
      rw [← hst] at k2
      have := U.eq k1 k2 (by linarith [hs.1]) (t := dist x z - s)
        ⟨by linarith, by linarith [hzI.2]⟩
      simpa only [shift, add_sub_cancel] using this
  refine ⟨2 * ρ, ⟨by linarith, by linarith⟩, circle_isometry hρ0 hσ hτ fun s hs t ht => ?_⟩
  have e1 := (hσ.left hs).length
  have e2 := (hσ.right hs).length
  have e3 := (hτ.left ht).length
  have e4 := (hτ.right ht).length
  have t1 := dist_triangle_left (σ s) (τ t) x
  have t2 := dist_triangle_right (σ s) (τ t) y
  have t3 := dist_triangle x (σ s) (τ t)
  have t4 := dist_triangle_right x (σ s) (τ t)
  have t5 := dist_triangle (σ s) (τ t) y
  have t6 := dist_triangle_left (τ t) y (σ s)
  rw [e1, e3] at t1
  rw [e2, e4] at t2
  rw [e1, e3] at t3
  rw [e1, e3] at t4
  rw [e2, e4] at t5
  rw [e4, e2] at t6
  refine le_antisymm (le_min t1 (by linarith)) ?_
  by_contra hcon
  rw [not_le, lt_min_iff] at hcon
  obtain ⟨c1, c2⟩ := hcon
  have hsO : s ∈ Ioo 0 ρ := by
    constructor
    · rcases hs.1.eq_or_lt with h0 | h0
      · rw [← h0] at t3 c1; linarith
      · exact h0
    · rcases hs.2.eq_or_lt with h0 | h0
      · rw [h0] at t6 c2; linarith
      · exact h0
  have htO : t ∈ Ioo 0 ρ := by
    constructor
    · rcases ht.1.eq_or_lt with h0 | h0
      · rw [← h0] at t4 c1; linarith
      · exact h0
    · rcases ht.2.eq_or_lt with h0 | h0
      · rw [h0] at t5 c2; linarith
      · exact h0
  obtain ⟨m, hm⟩ := geo (σ s) (τ t)
  have G1 := U.good hρπ.le hl hr hr1 geo (hσ.left hs) (hτ.left ht) hm (by linarith)
  have G2 := U.good hρπ.le hl hr hr1 geo (hσ.right hs).rev (hτ.right ht).rev hm (by linarith)
  have H2 := G2.snd
  rw [rev_rev] at H2
  have hc := digon_dist_le hl hr hσ hτ hρπ hsO htO hm G1.snd H2
  -- then `σ` followed by the shortcut is a second shortest path to `τ t`
  rcases le_total s t with hst | hst
  · rw [abs_of_nonpos (by linarith)] at hc
    refine meet s hsO (U x (τ t) _ _ (by rw [e3]; exact htO.2) ?_
      ((hτ.left ht).btw ⟨hs.1, hst⟩).1 (e1.trans ((hτ.left ht).btw ⟨hs.1, hst⟩).2.symm))
    rw [Btw, e1, e3]; linarith
  · rw [abs_of_nonneg (by linarith)] at hc
    refine meet t htO (U x (σ s) _ _ (by rw [e1]; exact hsO.2)
      ((hσ.left hs).btw ⟨ht.1, hst⟩).1 ?_ (((hσ.left hs).btw ⟨ht.1, hst⟩).2.trans e3.symm))
    rw [Btw, e1, e3, dist_comm]; linarith

/-- **Local to global.** In a compact geodesic space that is locally CAT(1), either the CAT(1)
condition holds for all triangles of perimeter below `2 π`, or there is an isometric circle shorter
than `2 π`. -/
theorem catOneAt_or_circle [CompactSpace X] (geo : Geodesic X) (hloc : LocallyCatOne X) :
    (∀ p : X, CatOneAt p) ∨ ∃ ℓ ∈ Ioo 0 (2 * π), ∃ e : AddCircle ℓ → X, Isometry e := by
  obtain ⟨r, hr, hr1, hl⟩ := hloc.exists_locCat
  by_cases U : Uniq X π
  · exact Or.inl (U.catOneAt hl hr hr1 geo)
  · exact Or.inr (exists_circle hl hr hr1 geo U)

/-! ### Fillings -/

variable {M : Type*} [MetricSpace M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]

/-- The closed curve `e` bounds a region `D` to which Gauss-Bonnet applies: a curvature function at
most `1` has integral at least `2 π` over `D`. Area is `(π / 4) μH[2]`, as for Riemannian
surfaces. For a closed geodesic that can be contracted, `D` is a disk and the integral is `2 π`. -/
def BoundsGaussBonnet {ℓ : ℝ} (e : AddCircle ℓ → M) : Prop :=
  ∃ (D : Set M) (K : M → ℝ), MeasurableSet D ∧ frontier D ⊆ range e ∧
    IntegrableOn K D (ENNReal.ofReal (π / 4) • μH[2]) ∧
    (∀ᵐ x ∂((ENNReal.ofReal (π / 4) • μH[2]).restrict D), K x ≤ 1) ∧
    2 * π ≤ ∫ x in D, K x ∂(ENNReal.ofReal (π / 4) • μH[2])

omit [CompactSpace M] in
theorem BoundsGaussBonnet.eight_le {ℓ : ℝ} {e : AddCircle ℓ → M} (h : BoundsGaussBonnet e) :
    (8 : ℝ≥0∞) ≤ μH[2] (univ : Set M) := by
  obtain ⟨D, K, hD, -, hK, hK1, hGB⟩ := h
  by_contra hlt
  rw [not_le] at hlt
  have hfin : μH[2] D < 8 := (measure_mono (subset_univ D)).trans_lt hlt
  have hπ := pi_pos
  have : IsFiniteMeasure ((ENNReal.ofReal (π / 4) • (μH[2] : Measure M)).restrict D) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ, smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hfin.trans (by simp))
  have h1 := SpinScalarCurvature.two_pi_le_of_gaussBonnet_disk hK hGB hK1
  rw [measureReal_restrict_apply_univ, Measure.real, smul_apply, smul_eq_mul,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h1
  have h2 : (μH[2] D).toReal < 8 := by
    have := (ENNReal.toReal_lt_toReal hfin.ne_top (by simp)).2 hfin
    simpa using this
  nlinarith

/-- **Curvature at most `1` and no short loops, in metric form.** Let `M` be a filling of any genus
with shortest paths between all points and curvature at most `1` in the sense of small triangles.
Suppose that every isometric circle shorter than `2 π` in `M` can be contracted to a point, and
that contractible ones satisfy Gauss-Bonnet. Then `M` has at least the area of the hemisphere. -/
theorem eight_le_muH_of_locallyCatOne (F : IsometricFilling M) (geo : Geodesic M)
    (hloc : LocallyCatOne M)
    (hloop : ∀ ℓ ∈ Ioo 0 (2 * π), ∀ (e : AddCircle ℓ → M) (he : Isometry e),
      ContinuousMap.Nullhomotopic ⟨e, he.continuous⟩)
    (hGB : ∀ ℓ ∈ Ioo 0 (2 * π), ∀ (e : AddCircle ℓ → M) (he : Isometry e),
      ContinuousMap.Nullhomotopic ⟨e, he.continuous⟩ → BoundsGaussBonnet e) :
    (8 : ℝ≥0∞) ≤ μH[2] (univ : Set M) := by
  rcases catOneAt_or_circle geo hloc with h | ⟨ℓ, hℓ, e, he⟩
  · exact eight_le_muH_of_catOne F (h _)
  · exact (hGB ℓ hℓ e he (hloop ℓ hℓ e he)).eight_le

end GromovFillingArea.ShortLoop
