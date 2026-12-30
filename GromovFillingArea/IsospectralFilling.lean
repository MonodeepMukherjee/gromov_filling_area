/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.AntipodalRadius
public import GromovFillingArea.CapProfile
public import GromovFillingArea.SphericalFilling
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.MeasureTheory.Group.FundamentalDomain
public import Mathlib.RepresentationTheory.Character

/-!
# Isospectral fillings and Gromov's filling area conjecture

**Heat trace.** `area_eq_of_heatTrace`: if `t ∑ exp(-t λ_k) → A / 4π` for two surfaces with the
same Dirichlet (or Neumann) spectrum, the areas agree. The heat asymptotics (Weyl, Minakshisundaram
and Pleijel) are not in Mathlib and are an explicit hypothesis. So `8 ≤ μH[2]` is constant on
isospectral classes (`eight_le_muH_iff_of_isospectral`). This says nothing about a surface that is
isospectral only to surfaces for which the bound is unknown.

**Sunada's theorem, algebraic part.** Subgroups `H₁, H₂` of a finite group `G` are almost
conjugate if they meet every conjugacy class in equally many elements. Then every eigenspace of an
operator commuting with `G` has equally many `H₁`- and `H₂`-invariants (`sunada_multiplicity`), and
fundamental domains of `H₁` and `H₂` have equal measure (`measure_fundamentalDomain_eq`).

**Same shortcut factor.** `AlmostConjugate.shortcutFactor_eq`: in a combinatorial model of the two
covers (sheets, and base paths with holonomy and length) the least ratio of distance to boundary
arc is the same for both.

**The Fano plane.** `almostConjugate_of_intertwiner`: an invertible intertwiner of two permutation
actions (for example an incidence matrix) makes the stabilizers almost conjugate. For the
collineation group of the Fano plane, the stabilizers of a point and of a line are almost conjugate
and not conjugate. `exists_sunada_tuple`: in every genus `n` there are `n + 3` involutions whose
product is a `7`-cycle on points and on lines and whose two degree `7` covers are not equivalent.
Only the monodromy is formalized. The covers of the disk are not constructed as surfaces here.

**Steklov ceiling.** `steklov_ceiling`: conformal metrics on the unit disk with boundary length
element `dθ` all have the same Steklov min-max values, and their areas can be arbitrarily small. So
the Steklov spectrum alone gives no lower bound for the area. The flat disk (area `π`) and the
round hemisphere (area `2π`) are such a pair. The flat disk has shortcuts, by the factor `2 / π`.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal

@[expose] public section

noncomputable section

namespace IsospectralFilling

/-! ### Heat trace -/

section HeatTrace

/-- The heat trace `∑ exp(-t λ_k)` of a list of eigenvalues. -/
def heatTrace (l : ℕ → ℝ) (t : ℝ) : ℝ := ∑' k, Real.exp (-t * l k)

theorem heatTrace_perm (l : ℕ → ℝ) (σ : Equiv.Perm ℕ) : heatTrace (l ∘ σ) = heatTrace l := by
  funext t
  exact σ.tsum_eq fun k => Real.exp (-t * l k)

/-- Two lists of eigenvalues with the same finite multiplicities agree up to a permutation. -/
theorem exists_perm_of_multiplicity {l₁ l₂ : ℕ → ℝ} (h₁ : ∀ x, Finite {k // l₁ k = x})
    (h₂ : ∀ x, Finite {k // l₂ k = x})
    (h : ∀ x, Nat.card {k // l₁ k = x} = Nat.card {k // l₂ k = x}) :
    ∃ σ : Equiv.Perm ℕ, l₂ ∘ σ = l₁ :=
  ⟨Equiv.ofFiberEquiv fun x => (Finite.card_eq.1 (h x)).some,
    funext fun k => Equiv.ofFiberEquiv_map _ k⟩

/-- **The spectrum determines the area.** If `t ∑ exp(-t λ_k) → A / 4π` as `t → 0+` for both
spectra, and the spectra agree up to order, then the areas agree. -/
theorem area_eq_of_heatTrace {l₁ l₂ : ℕ → ℝ} {A₁ A₂ : ℝ} (σ : Equiv.Perm ℕ) (h : l₂ ∘ σ = l₁)
    (h₁ : Tendsto (fun t => t * heatTrace l₁ t) (𝓝[>] 0) (𝓝 (A₁ / (4 * Real.pi))))
    (h₂ : Tendsto (fun t => t * heatTrace l₂ t) (𝓝[>] 0) (𝓝 (A₂ / (4 * Real.pi)))) :
    A₁ = A₂ := by
  rw [← h, heatTrace_perm] at h₁
  have := tendsto_nhds_unique h₁ h₂
  have hπ : (4 * Real.pi) ≠ 0 := by positivity
  exact (div_left_inj₀ hπ).1 this

/-- **Isospectral surfaces have equal `μH[2]`.** The spectra `l₁, l₂` agree up to order and satisfy
the heat asymptotics for the Riemannian areas `(π / 4) μH[2]`, which are finite. For the formula of
the area see `RiemannianArea.riemannianArea_eq`. -/
theorem muH_eq_of_isospectral {M₁ M₂ : Type*} [MetricSpace M₁] [MeasurableSpace M₁] [BorelSpace M₁]
    [MetricSpace M₂] [MeasurableSpace M₂] [BorelSpace M₂] {l₁ l₂ : ℕ → ℝ} (σ : Equiv.Perm ℕ)
    (h : l₂ ∘ σ = l₁) (hf₁ : μH[2] (univ : Set M₁) ≠ ∞) (hf₂ : μH[2] (univ : Set M₂) ≠ ∞)
    (h₁ : Tendsto (fun t => t * heatTrace l₁ t) (𝓝[>] 0)
      (𝓝 (Real.pi / 4 * (μH[2] (univ : Set M₁)).toReal / (4 * Real.pi))))
    (h₂ : Tendsto (fun t => t * heatTrace l₂ t) (𝓝[>] 0)
      (𝓝 (Real.pi / 4 * (μH[2] (univ : Set M₂)).toReal / (4 * Real.pi)))) :
    μH[2] (univ : Set M₁) = μH[2] (univ : Set M₂) := by
  have hπ : Real.pi / 4 ≠ 0 := by positivity
  exact (ENNReal.toReal_eq_toReal_iff' hf₁ hf₂).1
    (mul_left_cancel₀ hπ (area_eq_of_heatTrace σ h h₁ h₂))

/-- **Gromov's bound is constant on isospectral classes.** -/
theorem eight_le_muH_iff_of_isospectral {M₁ M₂ : Type*} [MetricSpace M₁] [MeasurableSpace M₁]
    [BorelSpace M₁] [MetricSpace M₂] [MeasurableSpace M₂] [BorelSpace M₂] {l₁ l₂ : ℕ → ℝ}
    (σ : Equiv.Perm ℕ) (h : l₂ ∘ σ = l₁) (hf₁ : μH[2] (univ : Set M₁) ≠ ∞)
    (hf₂ : μH[2] (univ : Set M₂) ≠ ∞)
    (h₁ : Tendsto (fun t => t * heatTrace l₁ t) (𝓝[>] 0)
      (𝓝 (Real.pi / 4 * (μH[2] (univ : Set M₁)).toReal / (4 * Real.pi))))
    (h₂ : Tendsto (fun t => t * heatTrace l₂ t) (𝓝[>] 0)
      (𝓝 (Real.pi / 4 * (μH[2] (univ : Set M₂)).toReal / (4 * Real.pi)))) :
    8 ≤ μH[2] (univ : Set M₁) ↔ 8 ≤ μH[2] (univ : Set M₂) := by
  rw [muH_eq_of_isospectral σ h hf₁ hf₂ h₁ h₂]

/-- If Gromov's conjecture holds, its bound also holds for every surface `M₂` isospectral to an
isometric filling `M₁`, even if the boundary of `M₂` has shortcuts. -/
theorem eight_le_muH_of_isospectral_to_filling (hG : GromovFillingAreaConjecture) {M₁ M₂ : Type}
    [MetricSpace M₁] [CompactSpace M₁] [MeasurableSpace M₁] [BorelSpace M₁] [MetricSpace M₂]
    [MeasurableSpace M₂] [BorelSpace M₂] (F : IsometricFilling M₁) {l₁ l₂ : ℕ → ℝ}
    (σ : Equiv.Perm ℕ) (h : l₂ ∘ σ = l₁) (hf₁ : μH[2] (univ : Set M₁) ≠ ∞)
    (hf₂ : μH[2] (univ : Set M₂) ≠ ∞)
    (h₁ : Tendsto (fun t => t * heatTrace l₁ t) (𝓝[>] 0)
      (𝓝 (Real.pi / 4 * (μH[2] (univ : Set M₁)).toReal / (4 * Real.pi))))
    (h₂ : Tendsto (fun t => t * heatTrace l₂ t) (𝓝[>] 0)
      (𝓝 (Real.pi / 4 * (μH[2] (univ : Set M₂)).toReal / (4 * Real.pi)))) :
    8 ≤ μH[2] (univ : Set M₂) :=
  (eight_le_muH_iff_of_isospectral σ h hf₁ hf₂ h₁ h₂).1 (hG M₁ ⟨F⟩)

end HeatTrace

/-! ### Almost conjugate subgroups -/

section Sunada

variable {G : Type*} [Group G]

/-- `H₁` and `H₂` are almost conjugate: they contain equally many conjugates of every `g`. -/
def AlmostConjugate (H₁ H₂ : Subgroup G) : Prop :=
  ∀ g : G, Nat.card {h : H₁ // IsConj g h} = Nat.card {h : H₂ // IsConj g h}

/-- Almost conjugate subgroups are matched by a bijection that preserves conjugacy classes. -/
theorem AlmostConjugate.exists_equiv [Finite G] {H₁ H₂ : Subgroup G}
    (h : AlmostConjugate H₁ H₂) : ∃ e : H₁ ≃ H₂, ∀ x : H₁, IsConj (x : G) (e x) := by
  have key : ∀ (H : Subgroup G) (g : G), Nat.card {h : H // ConjClasses.mk (h : G) = .mk g} =
      Nat.card {h : H // IsConj g h} := fun H g => Nat.card_congr <|
    Equiv.subtypeEquivRight fun x => by rw [ConjClasses.mk_eq_mk_iff_isConj, isConj_comm]
  have hc : ∀ c : ConjClasses G, Nat.card {h : H₁ // ConjClasses.mk (h : G) = c} =
      Nat.card {h : H₂ // ConjClasses.mk (h : G) = c} := by
    intro c
    induction c using Quotient.inductionOn with
    | h g => exact (key H₁ g).trans ((h g).trans (key H₂ g).symm)
  refine ⟨Equiv.ofFiberEquiv fun c => (Finite.card_eq.1 (hc c)).some, fun x => ?_⟩
  rw [← ConjClasses.mk_eq_mk_iff_isConj]
  exact (Equiv.ofFiberEquiv_map (f := fun h : H₁ => ConjClasses.mk (h : G))
    (g := fun h : H₂ => ConjClasses.mk (h : G)) _ x).symm

theorem AlmostConjugate.card_eq [Finite G] {H₁ H₂ : Subgroup G} (h : AlmostConjugate H₁ H₂) :
    Nat.card H₁ = Nat.card H₂ :=
  let ⟨e, _⟩ := h.exists_equiv
  Nat.card_congr e

variable {k V : Type*} [Field k] [CharZero k] [AddCommGroup V] [Module k V]

/-- **Almost conjugate subgroups have equally many invariants** in every finite-dimensional
representation over a field of characteristic `0`. -/
theorem AlmostConjugate.finrank_invariants_eq [Finite G] [FiniteDimensional k V]
    {H₁ H₂ : Subgroup G} (h : AlmostConjugate H₁ H₂) (ρ : Representation k G V) :
    Module.finrank k (Representation.invariants (ρ.comp H₁.subtype)) =
      Module.finrank k (Representation.invariants (ρ.comp H₂.subtype)) := by
  classical
  obtain ⟨e, he⟩ := h.exists_equiv
  have := Fintype.ofFinite G
  have i₁ : Invertible (Nat.card H₁ : k) := invertibleOfNonzero (by simp)
  have i₂ : Invertible (Nat.card H₂ : k) := invertibleOfNonzero (by simp)
  have hs : ∑ x : H₁, Representation.character (ρ.comp H₁.subtype) x =
      ∑ x : H₂, Representation.character (ρ.comp H₂.subtype) x := by
    refine Fintype.sum_equiv e _ _ fun x => ?_
    obtain ⟨c, hc⟩ := isConj_iff.1 (he x)
    change ρ.character (x : G) = ρ.character (e x : G)
    rw [← hc, Representation.char_conj]
  have h1 := Representation.card_inv_mul_sum_char_eq_finrank (ρ.comp H₁.subtype)
  have h2 := Representation.card_inv_mul_sum_char_eq_finrank (ρ.comp H₂.subtype)
  rw [hs, h.card_eq, h2] at h1
  exact_mod_cast h1.symm

/-- **Sunada's theorem, algebraic part.** Let `G` act on `V` (functions on a `G`-cover `M`) and let
`T` commute with `G` (the Laplacian). Then the `μ`-eigenvectors of `T` invariant under `H₁` and
those invariant under `H₂` (the eigenfunctions on `M / H₁` and `M / H₂`) have equal dimension. -/
theorem sunada_multiplicity [Finite G] {H₁ H₂ : Subgroup G} (h : AlmostConjugate H₁ H₂)
    (ρ : Representation k G V) (T : Module.End k V) (hT : ∀ g v, T (ρ g v) = ρ g (T v)) (μ : k)
    [FiniteDimensional k (T.eigenspace μ)] :
    Module.finrank k ↥(T.eigenspace μ ⊓ Representation.invariants (ρ.comp H₁.subtype)) =
      Module.finrank k ↥(T.eigenspace μ ⊓ Representation.invariants (ρ.comp H₂.subtype)) := by
  have hle : ∀ g, T.eigenspace μ ≤ (T.eigenspace μ).comap (ρ g) := by
    intro g v hv
    rw [Submodule.mem_comap, Module.End.mem_eigenspace_iff, hT,
      Module.End.mem_eigenspace_iff.1 hv, map_smul]
  have key : ∀ H : Subgroup G,
      Module.finrank k ↥(T.eigenspace μ ⊓ Representation.invariants (ρ.comp H.subtype)) =
      Module.finrank k (Representation.invariants
        ((ρ.subrepresentation (T.eigenspace μ) hle).comp H.subtype)) := by
    intro H
    have hm : (Representation.invariants
        ((ρ.subrepresentation (T.eigenspace μ) hle).comp H.subtype)).map
          (T.eigenspace μ).subtype =
        T.eigenspace μ ⊓ Representation.invariants (ρ.comp H.subtype) := by
      ext v
      constructor
      · rintro ⟨w, hw, rfl⟩
        exact ⟨w.2, fun g => congrArg Subtype.val (hw g)⟩
      · rintro ⟨hv, hi⟩
        exact ⟨⟨v, hv⟩, fun g => Subtype.ext (hi g), rfl⟩
    rw [← hm]
    exact Submodule.finrank_map_subtype_eq _ _
  rw [key, key]
  exact h.finrank_invariants_eq _

/-- Fundamental domains of almost conjugate subgroups have equal measure: `M / H₁` and `M / H₂`
have equal area. -/
theorem AlmostConjugate.measure_fundamentalDomain_eq [Finite G] {M : Type*} [MeasurableSpace M]
    [MulAction G M] [MeasurableConstSMul G M] {μ : Measure M} [SMulInvariantMeasure G M μ]
    {H₁ H₂ : Subgroup G} (h : AlmostConjugate H₁ H₂) {D₁ D₂ : Set M}
    (h₁ : IsFundamentalDomain H₁ D₁ μ) (h₂ : IsFundamentalDomain H₂ D₂ μ) : μ D₁ = μ D₂ := by
  have e₁ := h₁.measure_eq_card_smul_of_smul_ae_eq_self univ fun g => by rw [smul_set_univ]
  have e₂ := h₂.measure_eq_card_smul_of_smul_ae_eq_self univ fun g => by rw [smul_set_univ]
  rw [univ_inter, nsmul_eq_mul] at e₁ e₂
  rw [e₁, h.card_eq] at e₂
  exact (ENNReal.mul_right_inj (Nat.cast_ne_zero.2 Nat.card_pos.ne') (by simp)).1 e₂

end Sunada

/-! ### Fixed points and the shortcut factor -/

section FixedPoints

open MulAction

variable {G X Y : Type*} [Group G] [Finite G] [Finite X] [Finite Y] [MulAction G X] [MulAction G Y]

theorem natCard_subtype {Z : Type*} [Fintype Z] (p : Z → Prop) [DecidablePred p] :
    Nat.card {z // p z} = (Finset.univ.filter p).card :=
  Nat.subtype_card _ fun z => by simp

/-- For a transitive action with stabilizer `H`, the number of fixed points of `g` times `|H|` is
the order of the centralizer of `g` times the number of conjugates of `g` in `H`. -/
theorem card_fixedPoints_mul [IsPretransitive G X] (x : X) (g : G) :
    Nat.card {a : X // g • a = a} * Nat.card (stabilizer G x) =
      Nat.card {c : G // c⁻¹ * g * c = g} * Nat.card {h : stabilizer G x // IsConj g h} := by
  classical
  have := Fintype.ofFinite G
  have := Fintype.ofFinite X
  set S : Finset G := Finset.univ.filter fun c => g • c • x = c • x with hS
  have h1 : S.card = Nat.card {a : X // g • a = a} * Nat.card (stabilizer G x) := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun c => c • x) (t := Finset.univ)
      fun _ _ => Finset.mem_univ _]
    have hf : ∀ a : X, (S.filter fun c => c • x = a).card =
        if g • a = a then Nat.card (stabilizer G x) else 0 := by
      intro a
      split_ifs with ha
      · obtain ⟨c₀, rfl⟩ := exists_smul_eq G x a
        rw [← Nat.subtype_card (p := fun c => c • x = c₀ • x) _ fun c => ?_]
        · refine Nat.card_congr ((Equiv.mulLeft c₀⁻¹).subtypeEquiv fun c => ?_)
          rw [mem_stabilizer_iff, Equiv.coe_mulLeft, mul_smul, inv_smul_eq_iff]
        · rw [Finset.mem_filter, hS, Finset.mem_filter]
          refine ⟨fun h => h.2, fun h => ⟨⟨Finset.mem_univ _, ?_⟩, h⟩⟩
          rw [h, ha]
      · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        rintro c hc rfl
        exact ha (Finset.mem_filter.1 hc).2
    rw [Finset.sum_congr rfl fun a _ => hf a, ← Finset.sum_filter, Finset.sum_const,
      smul_eq_mul, natCard_subtype fun a : X => g • a = a]
  have h2 : S.card = Nat.card {c : G // c⁻¹ * g * c = g} *
      Nat.card {h : stabilizer G x // IsConj g h} := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun c => c⁻¹ * g * c) (t := Finset.univ)
      fun _ _ => Finset.mem_univ _]
    have hf : ∀ h : G, (S.filter fun c => c⁻¹ * g * c = h).card =
        if h ∈ stabilizer G x ∧ IsConj g h then Nat.card {c : G // c⁻¹ * g * c = g} else 0 := by
      intro h
      split_ifs with hh
      · obtain ⟨hx, hc⟩ := hh
        obtain ⟨c₀, hc₀⟩ := isConj_iff.1 hc
        rw [← Nat.subtype_card (p := fun c => c⁻¹ * g * c = h) _ fun c => ?_]
        · refine Nat.card_congr ((Equiv.mulRight c₀).subtypeEquiv fun c => ?_)
          rw [Equiv.coe_mulRight, ← hc₀]
          constructor
          · intro e
            rw [show (c * c₀)⁻¹ * g * (c * c₀) = c₀⁻¹ * (c⁻¹ * g * c) * c₀ by group, e]
            group
          · intro e
            rw [show c⁻¹ * g * c = c₀ * ((c * c₀)⁻¹ * g * (c * c₀)) * c₀⁻¹ by group, e]
        · rw [Finset.mem_filter, hS, Finset.mem_filter]
          refine ⟨fun h => h.2, fun e => ⟨⟨Finset.mem_univ _, ?_⟩, e⟩⟩
          rw [← e, mem_stabilizer_iff, mul_smul, mul_smul, inv_smul_eq_iff] at hx
          exact hx
      · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        rintro c hc rfl
        refine hh ⟨?_, isConj_iff.2 ⟨c⁻¹, by group⟩⟩
        rw [mem_stabilizer_iff, mul_smul, mul_smul, inv_smul_eq_iff]
        exact (Finset.mem_filter.1 hc).2
    rw [Finset.sum_congr rfl fun a _ => hf a, ← Finset.sum_filter, Finset.sum_const,
      smul_eq_mul, mul_comm]
    congr 1
    rw [← natCard_subtype fun h => h ∈ stabilizer G x ∧ IsConj g h]
    exact (Nat.card_congr
      (Equiv.subtypeSubtypeEquivSubtypeInter (· ∈ stabilizer G x) (IsConj g))).symm
  rw [← h1, h2]

/-- Transitive actions with equal numbers of fixed points have almost conjugate stabilizers. -/
theorem almostConjugate_of_card_fixedPoints [IsPretransitive G X] [IsPretransitive G Y]
    (h : ∀ g : G, Nat.card {a : X // g • a = a} = Nat.card {b : Y // g • b = b}) (x : X) (y : Y) :
    AlmostConjugate (stabilizer G x) (stabilizer G y) := by
  have hXY : Nat.card X = Nat.card Y := by
    have := h 1
    simpa using this
  have hX : 0 < Nat.card X := Nat.card_pos_iff.2 ⟨⟨x⟩, inferInstance⟩
  have hs : Nat.card (stabilizer G x) = Nat.card (stabilizer G y) := by
    have h1 := (stabilizer G x).card_mul_index
    have h2 := (stabilizer G y).card_mul_index
    rw [index_stabilizer_of_transitive] at h1 h2
    rw [← h2, ← hXY] at h1
    exact Nat.eq_of_mul_eq_mul_right hX h1
  intro g
  have h1 := card_fixedPoints_mul x g
  rw [h, hs, card_fixedPoints_mul y g] at h1
  have hc : 0 < Nat.card {c : G // c⁻¹ * g * c = g} :=
    Nat.card_pos_iff.2 ⟨⟨1, by simp⟩, inferInstance⟩
  exact (Nat.eq_of_mul_eq_mul_left hc h1).symm

/-- Conversely, every `g` has equally many fixed points on `G ⧸ H₁` and on `G ⧸ H₂`. -/
theorem AlmostConjugate.card_fixedPoints_eq {H₁ H₂ : Subgroup G} (h : AlmostConjugate H₁ H₂)
    (g : G) : Nat.card {a : G ⧸ H₁ // g • a = a} = Nat.card {b : G ⧸ H₂ // g • b = b} := by
  have h1 := card_fixedPoints_mul ((1 : G) : G ⧸ H₁) g
  have h2 := card_fixedPoints_mul ((1 : G) : G ⧸ H₂) g
  rw [stabilizer_quotient] at h1 h2
  rw [h g, ← h2, h.card_eq] at h1
  exact Nat.eq_of_mul_eq_mul_right Nat.card_pos h1

omit [Finite G] in
theorem exists_smul_eq_iff_card_pos (s g : G) (j : ℤ) : (∃ x : X, g • x = s ^ j • x) ↔
    0 < Nat.card {x : X // ((s ^ j)⁻¹ * g) • x = x} := by
  have hf : Finite {x : X // ((s ^ j)⁻¹ * g) • x = x} := inferInstance
  rw [Nat.card_pos_iff, nonempty_subtype, and_iff_left hf]
  exact exists_congr fun z => by rw [mul_smul, inv_smul_eq_iff]

omit [Finite G] in
/-- **Displacements.** Let `s` be the boundary monodromy. A base path with holonomy `g` has a lift
to the cover with sheets `X` that moves `j` steps along the boundary iff it has one to the cover
with sheets `Y`. -/
theorem exists_smul_eq_iff
    (h : ∀ g : G, Nat.card {a : X // g • a = a} = Nat.card {b : Y // g • b = b}) (s g : G)
    (j : ℤ) : (∃ x : X, g • x = s ^ j • x) ↔ ∃ y : Y, g • y = s ^ j • y := by
  rw [exists_smul_eq_iff_card_pos, exists_smul_eq_iff_card_pos, h]

end FixedPoints

section Shortcut

variable {G B : Type*} [Group G]

/-- The distance between lifts in the combinatorial model of a cover with sheets `X`. A base path
is recorded by its holonomy and its length, and `P` is the set of base paths from `p` to `q`. The
value is the infimum of the lengths of those paths in `P` whose lift from sheet `x` ends in
sheet `y`. -/
def liftDist {X : Type*} [MulAction G X] (P : Set (G × ℝ≥0∞)) (x y : X) : ℝ≥0∞ :=
  ⨅ c ∈ P, ⨅ _ : c.1 • x = y, c.2

/-- The shortcut factor in the combinatorial model: `B` is the boundary of the base, `P p q` the
base paths from `p` to `q`, `s` the boundary monodromy, and `d p q j` the length of the boundary
arc from the lift of `p` in sheet `x` to the lift of `q` in sheet `s ^ j • x`. -/
def shortcutFactor (X : Type*) [MulAction G X] (P : B → B → Set (G × ℝ≥0∞)) (s : G)
    (d : B → B → ℤ → ℝ≥0∞) : ℝ≥0∞ :=
  ⨅ (p) (q) (j : ℤ), (⨅ x : X, liftDist (P p q) x (s ^ j • x)) / d p q j

theorem iInf_liftDist {X : Type*} [MulAction G X] (P : Set (G × ℝ≥0∞)) (s : G) (j : ℤ) :
    ⨅ x : X, liftDist P x (s ^ j • x) =
      ⨅ c ∈ P, ⨅ _ : ∃ x : X, c.1 • x = s ^ j • x, c.2 := by
  unfold liftDist
  rw [iInf_comm]
  refine iInf_congr fun c => ?_
  rw [iInf_comm]
  exact iInf_congr fun _ => (iInf_exists (f := fun _ => c.2)).symm

/-- The least distance between lifts with displacement `j` is the same for both covers. -/
theorem iInf_liftDist_eq {X Y : Type*} [Finite X] [Finite Y] [MulAction G X]
    [MulAction G Y] (h : ∀ g : G, Nat.card {a : X // g • a = a} = Nat.card {b : Y // g • b = b})
    (P : Set (G × ℝ≥0∞)) (s : G) (j : ℤ) :
    ⨅ x : X, liftDist P x (s ^ j • x) = ⨅ y : Y, liftDist P y (s ^ j • y) := by
  rw [iInf_liftDist, iInf_liftDist]
  simp_rw [exists_smul_eq_iff h]

/-- Equal numbers of fixed points give equal shortcut factors in the combinatorial model. -/
theorem shortcutFactor_eq_of_card_fixedPoints {X Y : Type*} [Finite X] [Finite Y] [MulAction G X]
    [MulAction G Y] (h : ∀ g : G, Nat.card {a : X // g • a = a} = Nat.card {b : Y // g • b = b})
    (P : B → B → Set (G × ℝ≥0∞)) (s : G) (d : B → B → ℤ → ℝ≥0∞) :
    shortcutFactor X P s d = shortcutFactor Y P s d := by
  unfold shortcutFactor
  simp_rw [iInf_liftDist_eq h]

/-- **Sunada pairs have the same shortcut factor**, in the combinatorial model of the covers: for
all base paths, lengths, holonomies and boundary data. The model is not derived here from a metric
space, and individual distances may differ between the two covers. -/
theorem AlmostConjugate.shortcutFactor_eq [Finite G] {H₁ H₂ : Subgroup G}
    (h : AlmostConjugate H₁ H₂) (P : B → B → Set (G × ℝ≥0∞)) (s : G) (d : B → B → ℤ → ℝ≥0∞) :
    shortcutFactor (G ⧸ H₁) P s d = shortcutFactor (G ⧸ H₂) P s d :=
  shortcutFactor_eq_of_card_fixedPoints h.card_fixedPoints_eq P s d

end Shortcut

/-! ### Intertwiners and the Fano plane -/

section Intertwiner

open MulAction

variable {G X Y : Type*} [Group G] [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [MulAction G X] [MulAction G Y]

/-- **An invertible intertwiner gives equal numbers of fixed points.** `A` is an integer matrix
invariant under `G`, and `B / c` is its inverse. -/
theorem card_fixedPoints_eq_of_intertwiner {A : X → Y → ℤ} {B : Y → X → ℤ} {c : ℤ} (hc : c ≠ 0)
    (hA : ∀ (g : G) x y, A (g • x) (g • y) = A x y)
    (hAB : ∀ x x', ∑ y, A x y * B y x' = if x = x' then c else 0)
    (hBA : ∀ y y', ∑ x, B y x * A x y' = if y = y' then c else 0) (g : G) :
    Nat.card {a : X // g • a = a} = Nat.card {b : Y // g • b = b} := by
  have h1 : ∑ x, ∑ y, A (g • x) y * B y x = c * Nat.card {a : X // g • a = a} := by
    simp_rw [hAB]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm,
      natCard_subtype fun a : X => g • a = a]
  have h2 : ∑ x, ∑ y, A (g • x) y * B y x = c * Nat.card {b : Y // g • b = b} := by
    have e : ∀ x y, A (g • x) y * B y x = B y x * A x (g⁻¹ • y) := by
      intro x y
      rw [mul_comm, ← hA g x, smul_inv_smul]
    simp_rw [e]
    rw [Finset.sum_comm]
    simp_rw [hBA, eq_inv_smul_iff]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm,
      natCard_subtype fun b : Y => g • b = b]
  have h3 := h1.symm.trans h2
  exact_mod_cast mul_left_cancel₀ hc h3

/-- **An invertible intertwiner makes the stabilizers almost conjugate.** -/
theorem almostConjugate_of_intertwiner [Finite G] [IsPretransitive G X] [IsPretransitive G Y]
    {A : X → Y → ℤ} {B : Y → X → ℤ} {c : ℤ} (hc : c ≠ 0)
    (hA : ∀ (g : G) x y, A (g • x) (g • y) = A x y)
    (hAB : ∀ x x', ∑ y, A x y * B y x' = if x = x' then c else 0)
    (hBA : ∀ y y', ∑ x, B y x * A x y' = if y = y' then c else 0) (x : X) (y : Y) :
    AlmostConjugate (stabilizer G x) (stabilizer G y) :=
  almostConjugate_of_card_fixedPoints (card_fixedPoints_eq_of_intertwiner hc hA hAB hBA) x y

end Intertwiner

namespace Fano

open Equiv

/-- The points of the Fano plane. -/
abbrev Point := Fin 7

/-- The lines of the Fano plane: line `j` has the points `j, j + 1, j + 3` modulo `7`. -/
def Line : Type := Fin 7

instance : DecidableEq Line := inferInstanceAs (DecidableEq (Fin 7))

instance : Fintype Line := inferInstanceAs (Fintype (Fin 7))

/-- The incidence matrix of the Fano plane. -/
def inc (i j : Fin 7) : ℤ :=
  match (i.val + 7 - j.val) % 7 with
  | 0 => 1
  | 1 => 1
  | 3 => 1
  | _ => 0

/-- The collineation group of the Fano plane: pairs of permutations of the points and of the lines
that preserve incidence. -/
def Collineation : Subgroup (Perm (Fin 7) × Perm (Fin 7)) where
  carrier := {g | ∀ i j, inc (g.1 i) (g.2 j) = inc i j}
  one_mem' _ _ := rfl
  mul_mem' {a b} ha hb i j := (ha (b.1 i) (b.2 j)).trans (hb i j)
  inv_mem' {a} ha i j := by
    have := ha (a.1⁻¹ i) (a.2⁻¹ j)
    simpa using this.symm

/-- Collineations act on points. -/
def onPoints : Collineation →* Perm (Fin 7) := (MonoidHom.fst _ _).comp Collineation.subtype

/-- Collineations act on lines. -/
def onLines : Collineation →* Perm (Fin 7) := (MonoidHom.snd _ _).comp Collineation.subtype

instance : MulAction Collineation Point := MulAction.compHom (Fin 7) onPoints

instance : MulAction Collineation Line := MulAction.compHom (Fin 7) onLines

theorem smul_point (g : Collineation) (p : Point) : g • p = g.1.1 p := rfl

theorem smul_line (g : Collineation) (l : Line) : g • l = g.1.2 l := rfl

theorem inc_add : ∀ c i j : Fin 7, inc (i + c) (j + c) = inc i j := by
  decide +kernel

/-- The collineation `i ↦ i + c`. -/
def rot (c : Fin 7) : Collineation :=
  ⟨(⟨(· + c), (· - c), fun x => add_sub_cancel_right x c, fun x => sub_add_cancel x c⟩,
    ⟨(· + c), (· - c), fun x => add_sub_cancel_right x c, fun x => sub_add_cancel x c⟩),
    inc_add c⟩

instance : MulAction.IsPretransitive Collineation Point :=
  ⟨fun x y => ⟨rot (y - x), add_sub_cancel x y⟩⟩

instance : MulAction.IsPretransitive Collineation Line :=
  ⟨fun x y => ⟨rot (Fin.sub y x), add_sub_cancel (G := Fin 7) x y⟩⟩

/-- `6` times the inverse of the incidence matrix. -/
def incInv (j i : Fin 7) : ℤ := 3 * inc i j - 1

theorem inc_mul_incInv : ∀ x x' : Fin 7,
    ∑ y : Fin 7, inc x y * incInv y x' = if x = x' then 6 else 0 := by
  decide +kernel

theorem incInv_mul_inc : ∀ y y' : Fin 7,
    ∑ x : Fin 7, incInv y x * inc x y' = if y = y' then 6 else 0 := by
  decide +kernel

theorem card_fixedPoints_eq (g : Collineation) :
    Nat.card {p : Point // g • p = p} = Nat.card {l : Line // g • l = l} :=
  card_fixedPoints_eq_of_intertwiner (A := fun (x : Point) (y : Line) => inc x y)
    (B := fun (y : Line) (x : Point) => incInv y x) (c := 6) (by norm_num)
    (fun g x y => g.2 x y) inc_mul_incInv incInv_mul_inc g

/-- The covers with sheets the points and the lines have the same shortcut factor, in the
combinatorial model. -/
theorem shortcutFactor_eq {B : Type*} (P : B → B → Set (Collineation × ℝ≥0∞)) (s : Collineation)
    (d : B → B → ℤ → ℝ≥0∞) : shortcutFactor Point P s d = shortcutFactor Line P s d :=
  shortcutFactor_eq_of_card_fixedPoints card_fixedPoints_eq P s d

/-- **The stabilizers of a point and of a line are almost conjugate.** -/
theorem almostConjugate (p : Point) (l : Line) : AlmostConjugate
    (MulAction.stabilizer Collineation p) (MulAction.stabilizer Collineation l) :=
  almostConjugate_of_card_fixedPoints card_fixedPoints_eq p l

/-- An involutive collineation from its tables on points and lines. -/
def mkInv (f g : Fin 7 → Fin 7) (hf : ∀ x, f (f x) = x) (hg : ∀ x, g (g x) = x)
    (h : ∀ i j, inc (f i) (g j) = inc i j) : Collineation :=
  ⟨(⟨f, f, hf, hf⟩, ⟨g, g, hg, hg⟩), h⟩

/-- An involution. -/
def a₁ : Collineation := mkInv ![0, 1, 4, 3, 2, 6, 5] ![0, 1, 3, 2, 6, 5, 4]
  (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- An involution. -/
def a₂ : Collineation := mkInv ![0, 6, 3, 2, 4, 5, 1] ![6, 3, 2, 1, 4, 5, 0]
  (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- An involution. -/
def a₃ : Collineation := mkInv ![6, 4, 2, 3, 1, 5, 0] ![3, 1, 2, 0, 5, 4, 6]
  (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- An involution. -/
def a₄ : Collineation := mkInv ![0, 4, 2, 5, 1, 3, 6] ![4, 1, 2, 5, 0, 3, 6]
  (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- An involution. -/
def a₅ : Collineation := mkInv ![6, 1, 2, 5, 4, 3, 0] ![5, 1, 2, 4, 3, 0, 6]
  (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- An involution that fixes line `0`. -/
def b₂ : Collineation := mkInv ![0, 3, 2, 1, 5, 4, 6] ![0, 2, 1, 5, 4, 3, 6]
  (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- An involution that fixes line `0`. -/
def b₃ : Collineation := mkInv ![1, 0, 2, 3, 6, 5, 4] ![0, 6, 2, 3, 5, 4, 1]
  (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- No point is fixed by the whole stabilizer of line `0`. -/
theorem exists_moves (p : Point) :
    ∃ g ∈ MulAction.stabilizer Collineation (show Line from (0 : Fin 7)), g • p ≠ p := by
  have h : ∀ p : Fin 7, a₁.1.1 p ≠ p ∨ b₂.1.1 p ≠ p ∨ b₃.1.1 p ≠ p := by decide +kernel
  rcases h p with h | h | h
  · exact ⟨a₁, rfl, h⟩
  · exact ⟨b₂, rfl, h⟩
  · exact ⟨b₃, rfl, h⟩

/-- **The stabilizers of a point and of a line are not conjugate.** -/
theorem not_conjugate (p : Point) (l : Line) (c : Collineation) :
    MulAction.stabilizer Collineation l ≠
      (MulAction.stabilizer Collineation p).map (MulAut.conj c).toMonoidHom := by
  intro h
  obtain ⟨k, hk⟩ := MulAction.exists_smul_eq Collineation l (show Line from (0 : Fin 7))
  obtain ⟨g, hg, hgp⟩ := exists_moves (k • c • p)
  rw [← hk, MulAction.stabilizer_smul_eq_stabilizer_map_conj, h,
    ← MulAction.stabilizer_smul_eq_stabilizer_map_conj,
    ← MulAction.stabilizer_smul_eq_stabilizer_map_conj] at hg
  exact hgp hg

/-- The number of cycles of a permutation, fixed points included. -/
def numCycles (σ : Perm (Fin 7)) : ℕ := Nat.card (Quotient (Perm.SameCycle.setoid σ))

theorem sameCycle_of_involutive {σ : Perm (Fin 7)} (h : σ * σ = 1) {x y : Fin 7}
    (hxy : σ.SameCycle x y) : y = x ∨ y = σ x := by
  obtain ⟨i, rfl⟩ := hxy
  obtain ⟨k, rfl | rfl⟩ := Int.even_or_odd' i
  · left
    rw [zpow_mul, zpow_two, h, one_zpow, Perm.one_apply]
  · right
    rw [zpow_add, zpow_mul, zpow_two, h, one_zpow, one_mul, zpow_one]

theorem numCycles_of_involutive {σ : Perm (Fin 7)} (h : σ * σ = 1) {m : ℕ} (f : Fin 7 → Fin m)
    (hs : ∀ i, ∃ x, f x = i) (hf : ∀ x, f (σ x) = f x)
    (hi : ∀ x y, f x = f y → y = x ∨ y = σ x) : numCycles σ = m := by
  let F : Quotient (Perm.SameCycle.setoid σ) → Fin m := Quotient.lift f fun x y hxy => by
    rcases sameCycle_of_involutive h hxy with rfl | rfl
    · rfl
    · exact (hf x).symm
  have hF : Function.Bijective F := by
    constructor
    · intro x y
      induction x using Quotient.inductionOn
      induction y using Quotient.inductionOn
      intro hxy
      refine Quotient.sound ?_
      rcases hi _ _ hxy with h | h
      · exact ⟨0, h.symm⟩
      · exact ⟨1, h.symm⟩
    · intro i
      obtain ⟨x, hx⟩ := hs i
      exact ⟨Quotient.mk _ x, hx⟩
  rw [numCycles, Nat.card_eq_of_bijective F hF, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- `s` is an involution that acts with `5` cycles (type `1³ 2²`) on points and on lines. -/
def Good (s : Collineation) : Prop :=
  s * s = 1 ∧ s ≠ 1 ∧ numCycles (onPoints s) = 5 ∧ numCycles (onLines s) = 5

theorem good_of_tables {s : Collineation} (f g : Fin 7 → Fin 5)
    (h1 : ∀ x : Fin 7, s.1.1 (s.1.1 x) = x) (h2 : ∀ x : Fin 7, s.1.2 (s.1.2 x) = x)
    (h3 : ∃ x : Fin 7, s.1.1 x ≠ x)
    (h4 : (∀ i, ∃ x, f x = i) ∧ (∀ x, f (s.1.1 x) = f x) ∧ ∀ x y, f x = f y → y = x ∨ y = s.1.1 x)
    (h5 : (∀ i, ∃ x, g x = i) ∧ (∀ x, g (s.1.2 x) = g x) ∧
      ∀ x y, g x = g y → y = x ∨ y = s.1.2 x) : Good s := by
  refine ⟨Subtype.ext (Prod.ext (Equiv.ext h1) (Equiv.ext h2)), ?_, ?_, ?_⟩
  · rintro rfl
    obtain ⟨x, hx⟩ := h3
    exact hx rfl
  · exact numCycles_of_involutive (Equiv.ext h1) f h4.1 h4.2.1 h4.2.2
  · exact numCycles_of_involutive (Equiv.ext h2) g h5.1 h5.2.1 h5.2.2

theorem good_a₁ : Good a₁ := good_of_tables ![0, 1, 2, 3, 2, 4, 4] ![0, 1, 2, 2, 3, 4, 3]
  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  (by decide +kernel)

theorem good_a₂ : Good a₂ := good_of_tables ![0, 1, 2, 2, 3, 4, 1] ![0, 1, 2, 1, 3, 4, 0]
  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  (by decide +kernel)

theorem good_a₃ : Good a₃ := good_of_tables ![0, 1, 2, 3, 1, 4, 0] ![0, 1, 2, 0, 3, 3, 4]
  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  (by decide +kernel)

theorem good_a₄ : Good a₄ := good_of_tables ![0, 1, 2, 3, 1, 3, 4] ![0, 1, 2, 3, 0, 3, 4]
  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  (by decide +kernel)

theorem good_a₅ : Good a₅ := good_of_tables ![0, 1, 2, 3, 4, 3, 0] ![0, 1, 2, 3, 3, 0, 4]
  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  (by decide +kernel)

theorem numCycles_rot : numCycles (onPoints (rot 1)) = 1 ∧ numCycles (onLines (rot 1)) = 1 := by
  have hs : ∀ x : Fin 7, (onPoints (rot 1)).SameCycle 0 x := by
    refine fun x => Fin.induction (Perm.SameCycle.refl _ _) (fun i hi => hi.trans ⟨1, ?_⟩) x
    exact Fin.coeSucc_eq_succ
  have h1 : numCycles (onPoints (rot 1)) = 1 := by
    rw [numCycles, Nat.card_eq_one_iff_unique]
    refine ⟨⟨fun x y => ?_⟩, ⟨Quotient.mk _ 0⟩⟩
    induction x using Quotient.inductionOn with | h x => ?_
    induction y using Quotient.inductionOn with | h y => ?_
    exact Quotient.sound ((hs x).symm.trans (hs y))
  exact ⟨h1, h1⟩

/-- The Euler characteristic of a degree `7` cover of the disk branched over `L.length` points with
monodromies `L`, by the Riemann-Hurwitz count: `7` copies of the disk without the branch points,
and one point for each cycle over each branch point. -/
def coverEuler (L : List (Perm (Fin 7))) : ℤ := 7 * (1 - L.length) + (L.map numCycles).sum

theorem coverEuler_eq {L : List (Perm (Fin 7))} (h : ∀ σ ∈ L, numCycles σ = 5) :
    coverEuler L = 7 - 2 * L.length := by
  have : (L.map numCycles).sum = 5 * L.length := by
    rw [List.map_congr_left h, List.map_const', List.sum_replicate, smul_eq_mul, mul_comm]
  rw [coverEuler, this]
  push_cast
  ring

/-- The two covers with monodromies `T` on points and on lines are equivalent over the base. -/
def Equivalent (T : List Collineation) : Prop :=
  ∃ e : Perm (Fin 7), ∀ s ∈ T, ∀ x, e (onPoints s x) = onLines s (e x)

theorem comm_prod {e : Perm (Fin 7)} {T : List Collineation}
    (h : ∀ s ∈ T, ∀ x, e (onPoints s x) = onLines s (e x)) (x : Fin 7) :
    e (onPoints T.prod x) = onLines T.prod (e x) := by
  induction T with
  | nil => simp
  | cons s T ih =>
    rw [List.prod_cons, map_mul, map_mul, Perm.mul_apply, Perm.mul_apply,
      h s List.mem_cons_self, ih fun t ht => h t (List.mem_cons_of_mem _ ht)]

/-- If the product is `i ↦ i + 1`, an equivalence is a translation. -/
theorem translation_of_comm {e : Perm (Fin 7)}
    (h : ∀ x, e (onPoints (rot 1) x) = onLines (rot 1) (e x)) (x : Fin 7) : e x = x + e 0 := by
  have h' : ∀ x : Fin 7, e (x + 1) = e x + 1 := h
  refine Fin.induction (zero_add _).symm (fun i hi => ?_) x
  rw [← Fin.coeSucc_eq_succ, h', hi, add_right_comm]

theorem not_equivalent_of {T : List Collineation} (hT : T.prod = rot 1)
    (h : ∀ c : Fin 7, ∃ s ∈ T, ∃ x : Fin 7, s.1.1 x + c ≠ s.1.2 (x + c)) : ¬ Equivalent T := by
  rintro ⟨e, he⟩
  have ht := translation_of_comm fun x => hT ▸ comm_prod he x
  obtain ⟨s, hs, x, hx⟩ := h (e 0)
  refine hx ?_
  have := he s hs x
  rw [ht, ht x] at this
  exact this

theorem prod₃ : [a₁, a₂, a₃].prod = rot 1 :=
  Subtype.ext (Prod.ext (Equiv.ext (by decide +kernel)) (Equiv.ext (by decide +kernel)))

theorem prod₄ : [a₁, a₂, a₄, a₅].prod = rot 1 :=
  Subtype.ext (Prod.ext (Equiv.ext (by decide +kernel)) (Equiv.ext (by decide +kernel)))

theorem not_equivalent₃ : ¬ Equivalent [a₁, a₂, a₃] := by
  refine not_equivalent_of prod₃ fun c => ?_
  have h : ∀ c : Fin 7, (∃ x : Fin 7, a₁.1.1 x + c ≠ a₁.1.2 (x + c)) ∨
      (∃ x : Fin 7, a₂.1.1 x + c ≠ a₂.1.2 (x + c)) ∨
      ∃ x : Fin 7, a₃.1.1 x + c ≠ a₃.1.2 (x + c) := by decide +kernel
  rcases h c with h | h | h
  · exact ⟨a₁, by simp, h⟩
  · exact ⟨a₂, by simp, h⟩
  · exact ⟨a₃, by simp, h⟩

theorem not_equivalent₄ : ¬ Equivalent [a₁, a₂, a₄, a₅] := by
  refine not_equivalent_of prod₄ fun c => ?_
  have h : ∀ c : Fin 7, (∃ x : Fin 7, a₁.1.1 x + c ≠ a₁.1.2 (x + c)) ∨
      (∃ x : Fin 7, a₂.1.1 x + c ≠ a₂.1.2 (x + c)) ∨
      (∃ x : Fin 7, a₄.1.1 x + c ≠ a₄.1.2 (x + c)) ∨
      ∃ x : Fin 7, a₅.1.1 x + c ≠ a₅.1.2 (x + c) := by decide +kernel
  rcases h c with h | h | h | h
  · exact ⟨a₁, by simp, h⟩
  · exact ⟨a₂, by simp, h⟩
  · exact ⟨a₄, by simp, h⟩
  · exact ⟨a₅, by simp, h⟩

theorem exists_good_list (n : ℕ) : ∃ T : List Collineation, T.length = n + 3 ∧ (∀ s ∈ T, Good s) ∧
    T.prod = rot 1 ∧ ¬ Equivalent T := by
  induction n using Nat.twoStepInduction with
  | zero =>
    exact ⟨_, rfl, by simp [good_a₁, good_a₂, good_a₃], prod₃, not_equivalent₃⟩
  | one =>
    exact ⟨_, rfl, by simp [good_a₁, good_a₂, good_a₄, good_a₅], prod₄, not_equivalent₄⟩
  | more n ih _ =>
    obtain ⟨T, hl, hg, hp, hne⟩ := ih
    refine ⟨a₁ :: a₁ :: T, by simp [hl], ?_, ?_, ?_⟩
    · intro s hs
      rcases List.mem_cons.1 hs with rfl | hs
      · exact good_a₁
      · rcases List.mem_cons.1 hs with rfl | hs
        · exact good_a₁
        · exact hg s hs
    · rw [List.prod_cons, List.prod_cons, ← mul_assoc, good_a₁.1, one_mul, hp]
    · rintro ⟨e, he⟩
      exact hne ⟨e, fun s hs => he s (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hs))⟩

/-- **Sunada monodromy with one boundary circle in every genus.** For every `n` there are `n + 3`
involutive collineations of the Fano plane whose product acts as one `7`-cycle on the points and on
the lines (so each cover of the disk is connected with one boundary circle), such that both covers
have the Riemann-Hurwitz Euler characteristic `1 - 2 n` of genus `n`, and the two covers are not
equivalent. This is a statement about permutations; no surface or metric is constructed. -/
theorem exists_sunada_tuple (n : ℕ) : ∃ T : List Collineation, T.length = n + 3 ∧
    (∀ s ∈ T, s * s = 1 ∧ s ≠ 1) ∧
    numCycles (onPoints T.prod) = 1 ∧ numCycles (onLines T.prod) = 1 ∧
    coverEuler (T.map onPoints) = 1 - 2 * n ∧ coverEuler (T.map onLines) = 1 - 2 * n ∧
    ¬ Equivalent T := by
  obtain ⟨T, hl, hg, hp, hne⟩ := exists_good_list n
  refine ⟨T, hl, fun s hs => ⟨(hg s hs).1, (hg s hs).2.1⟩, by rw [hp, numCycles_rot.1],
    by rw [hp, numCycles_rot.2], ?_, ?_, hne⟩
  · rw [coverEuler_eq, List.length_map, hl]
    · push_cast
      ring
    · simp only [List.mem_map, forall_exists_index, and_imp]
      rintro _ s hs rfl
      exact (hg s hs).2.2.1
  · rw [coverEuler_eq, List.length_map, hl]
    · push_cast
      ring
    · simp only [List.mem_map, forall_exists_index, and_imp]
      rintro _ s hs rfl
      exact (hg s hs).2.2.2

end Fano

/-! ### The Steklov ceiling -/

section Steklov

open Metric Complex

/-- `|∇u|²` at `z`, for the Euclidean metric of the plane. -/
def gradSq (u : ℂ → ℝ) (z : ℂ) : ℝ := fderiv ℝ u z 1 ^ 2 + fderiv ℝ u z I ^ 2

/-- The area of the unit disk for the metric `w |dz|²`. -/
def discArea (w : ℂ → ℝ) : ℝ := ∫ z in ball (0 : ℂ) 1, w z

/-- The Dirichlet energy of `u` for the metric `w |dz|²`: the squared gradient is `|∇u|² / w` and
the area element is `w dz`. -/
def discEnergy (w u : ℂ → ℝ) : ℝ := ∫ z in ball (0 : ℂ) 1, gradSq u z / w z * w z

/-- `∫ u²` over the unit circle for the length element `√w dθ`. -/
def rimMass (w u : ℂ → ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..2 * Real.pi, u (exp (θ * I)) ^ 2 * √(w (exp (θ * I)))

/-- The `k`-th Steklov min-max value of the disk with the metric `w |dz|²`: the infimum, over
`(k + 1)`-dimensional spaces of `C¹` functions that are nonzero on the rim, of the largest quotient
of Dirichlet energy and boundary mass. -/
def steklovMinMax (w : ℂ → ℝ) (k : ℕ) : ℝ≥0∞ :=
  ⨅ (E : Submodule ℝ (ℂ → ℝ)) (_ : Module.finrank ℝ E = k + 1) (_ : ∀ u ∈ E, ContDiff ℝ 1 u)
    (_ : ∀ u ∈ E, u ≠ 0 → 0 < rimMass w u),
    ⨆ u ∈ E, ⨆ _ : u ≠ 0, ENNReal.ofReal (discEnergy w u / rimMass w u)

/-- **Conformal invariance of the Dirichlet energy** in dimension two. -/
theorem discEnergy_eq {w : ℂ → ℝ} (hw : ∀ z ∈ ball (0 : ℂ) 1, w z ≠ 0) (u : ℂ → ℝ) :
    discEnergy w u = ∫ z in ball (0 : ℂ) 1, gradSq u z :=
  setIntegral_congr_fun measurableSet_ball fun z hz => div_mul_cancel₀ _ (hw z hz)

/-- **Conformal metrics with the same boundary length element have the same Steklov min-max
values.** -/
theorem steklovMinMax_eq {w₁ w₂ : ℂ → ℝ} (h₁ : ∀ z ∈ ball (0 : ℂ) 1, w₁ z ≠ 0)
    (h₂ : ∀ z ∈ ball (0 : ℂ) 1, w₂ z ≠ 0) (h : ∀ z, ‖z‖ = 1 → w₁ z = w₂ z) (k : ℕ) :
    steklovMinMax w₁ k = steklovMinMax w₂ k := by
  have he : discEnergy w₁ = discEnergy w₂ :=
    funext fun u => (discEnergy_eq h₁ u).trans (discEnergy_eq h₂ u).symm
  have hr : rimMass w₁ = rimMass w₂ := by
    funext u
    unfold rimMass
    simp_rw [h _ (norm_exp_ofReal_mul_I _)]
  unfold steklovMinMax
  rw [he, hr]

/-- The flat unit disk has area `π`. -/
theorem discArea_flat : discArea (fun _ => 1) = Real.pi := by
  simp [discArea, Measure.real, Complex.volume_ball]

/-- The round hemisphere, in stereographic coordinates, has area `2π`. -/
theorem discArea_hemisphere : discArea (fun z => SphericalFilling.factor z ^ 2) = 2 * Real.pi :=
  SphericalFilling.integral_factor_sq

/-- **The flat disk (area `π`) and the round hemisphere (area `2π`) have the same Steklov min-max
values.** -/
theorem steklovMinMax_flat_eq_hemisphere (k : ℕ) :
    steklovMinMax (fun _ => 1) k = steklovMinMax (fun z => SphericalFilling.factor z ^ 2) k := by
  refine steklovMinMax_eq (fun _ _ => one_ne_zero)
    (fun z _ => (pow_pos (SphericalFilling.factor_pos z) 2).ne') (fun z hz => ?_) k
  rw [SphericalFilling.factor, hz]
  norm_num

theorem integral_ball_norm_pow (n : ℕ) :
    ∫ z in ball (0 : ℂ) 1, (‖z‖ ^ 2) ^ n = Real.pi / (n + 1) := by
  have h := integral_fun_norm_addHaar (volume : Measure ℂ)
    (fun r : ℝ => (Iio (1 : ℝ)).indicator (fun r => (r ^ 2) ^ n) r)
  have hl : ∫ z in ball (0 : ℂ) 1, (‖z‖ ^ 2) ^ n =
      ∫ z : ℂ, (Iio (1 : ℝ)).indicator (fun r => (r ^ 2) ^ n) ‖z‖ := by
    rw [← integral_indicator measurableSet_ball]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    simp [indicator]
  have hr : ∫ y in Ioi (0 : ℝ), y ^ (Module.finrank ℝ ℂ - 1) •
      (Iio (1 : ℝ)).indicator (fun r => (r ^ 2) ^ n) y = 1 / (2 * n + 2) := by
    have h1 : ∀ y : ℝ, y ^ (Module.finrank ℝ ℂ - 1) •
        (Iio (1 : ℝ)).indicator (fun r => (r ^ 2) ^ n) y =
        (Iio (1 : ℝ)).indicator (fun r => r ^ (2 * n + 1)) y := by
      intro y
      by_cases hy : y ∈ Iio (1 : ℝ)
      · rw [indicator_of_mem hy, indicator_of_mem hy, Complex.finrank_real_complex, smul_eq_mul,
          ← pow_mul, show 2 - 1 = 1 from rfl, pow_one, pow_succ']
      · rw [indicator_of_notMem hy, indicator_of_notMem hy, smul_zero]
    simp_rw [h1]
    rw [setIntegral_indicator measurableSet_Iio, Ioi_inter_Iio, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one, integral_pow]
    push_cast
    norm_num
    ring
  rw [hl, h, hr, Complex.finrank_real_complex]
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  simp [Measure.real, Complex.volume_ball]
  field_simp

/-- The conformal factors `((n + 1) |z|²ⁿ + 1) / (n + 2)`. -/
def dimple (n : ℕ) (z : ℂ) : ℝ := ((n + 1) * (‖z‖ ^ 2) ^ n + 1) / (n + 2)

theorem dimple_pos (n : ℕ) (z : ℂ) : 0 < dimple n z := by
  unfold dimple
  positivity

theorem dimple_rim (n : ℕ) {z : ℂ} (hz : ‖z‖ = 1) : dimple n z = 1 := by
  have hn : (n : ℝ) + 2 ≠ 0 := by positivity
  rw [dimple, hz, one_pow, one_pow, div_eq_one_iff_eq hn]
  ring

theorem contDiff_dimple (n : ℕ) : ContDiff ℝ ⊤ (dimple n) := by
  unfold dimple
  have h : ContDiff ℝ ⊤ fun z : ℂ => ‖z‖ ^ 2 := contDiff_norm_sq ℝ
  exact ((contDiff_const.mul (h.pow n)).add contDiff_const).div_const _

theorem discArea_dimple (n : ℕ) : discArea (dimple n) = 2 * Real.pi / (n + 2) := by
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  have hi : IntegrableOn (fun z : ℂ => ((n : ℝ) + 1) * (‖z‖ ^ 2) ^ n) (ball 0 1) :=
    (Continuous.continuousOn (by fun_prop)).integrableOn_compact
      (isCompact_closedBall (0 : ℂ) 1) |>.mono_set ball_subset_closedBall
  have h1 : ∫ _z in ball (0 : ℂ) 1, (1 : ℝ) = Real.pi := discArea_flat
  unfold discArea dimple
  rw [integral_div, integral_add hi (integrableOn_const (by simp [Complex.volume_ball])),
    integral_const_mul, integral_ball_norm_pow, h1]
  field_simp
  ring

/-- **The Steklov spectrum alone gives no lower bound for the area.** For every `ε > 0` the unit
disk has a smooth conformal metric `w |dz|²` with the boundary length element `dθ` of the round
hemisphere, the same Steklov min-max values as the round hemisphere, and area below `ε`. -/
theorem steklov_ceiling {ε : ℝ} (hε : 0 < ε) : ∃ w : ℂ → ℝ, ContDiff ℝ ⊤ w ∧ (∀ z, 0 < w z) ∧
    (∀ z, ‖z‖ = 1 → w z = 1) ∧
    (∀ k, steklovMinMax w k = steklovMinMax (fun z => SphericalFilling.factor z ^ 2) k) ∧
    discArea w < ε := by
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * Real.pi / ε)
  refine ⟨dimple n, contDiff_dimple n, dimple_pos n, fun z => dimple_rim n, fun k => ?_, ?_⟩
  · rw [← steklovMinMax_flat_eq_hemisphere]
    exact steklovMinMax_eq (fun z _ => (dimple_pos n z).ne') (fun _ _ => one_ne_zero)
      (fun z => dimple_rim n) k
  · rw [discArea_dimple, div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ hε] at hn
    nlinarith

/-- The chord between two points of the unit circle. -/
theorem norm_toCircle_sub (a b : Circle2Pi) :
    ‖(AddCircle.toCircle a : ℂ) - AddCircle.toCircle b‖ = 2 * Real.sin (dist a b / 2) := by
  induction a using QuotientAddGroup.induction_on with | H a => ?_
  induction b using QuotientAddGroup.induction_on with | H b => ?_
  have h := CapFilling.sin_half_dist a b
  refine Eq.trans ?_ (congrArg (2 * ·) h).symm
  rw [Hemisphere.toCircle_coe, Hemisphere.toCircle_coe,
    show exp (a * I) - exp (b * I) = exp (b * I) * (exp (I * (a - b : ℝ)) - 1) by
      rw [mul_sub, ← Complex.exp_add, mul_one]
      push_cast
      ring_nf, norm_mul, norm_exp_ofReal_mul_I, one_mul, norm_exp_I_mul_ofReal_sub_one,
    Real.norm_eq_abs, abs_mul, abs_two]

/-- **The flat unit disk has shortcuts by the factor `2 / π`:** chords are at least `2 / π` times
the arcs, with equality for antipodal points. -/
theorem flat_disk_shortcut (a b : Circle2Pi) :
    2 / Real.pi * dist a b ≤ ‖(AddCircle.toCircle a : ℂ) - AddCircle.toCircle b‖ ∧
    ‖(AddCircle.toCircle a : ℂ) - AddCircle.toCircle (a + (Real.pi : Circle2Pi))‖ =
      2 / Real.pi * dist a (a + (Real.pi : Circle2Pi)) := by
  have hπ := Real.pi_pos
  have hle : dist a b ≤ Real.pi := by
    rw [dist_eq_norm]
    refine (AddCircle.norm_le_half_period _ (by positivity)).trans_eq ?_
    rw [abs_of_pos (by positivity)]
    ring
  refine ⟨?_, ?_⟩
  · have := Real.mul_le_sin (x := dist a b / 2) (by positivity) (by linarith)
    rw [norm_toCircle_sub]
    linarith
  · rw [norm_toCircle_sub, circle2Pi_dist_add_pi, Real.sin_pi_div_two]
    field_simp

end Steklov

end IsospectralFilling

end

end
