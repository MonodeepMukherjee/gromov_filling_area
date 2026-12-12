/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.OrientedN13Certificate

/-!
# Polygon boundary flux equals the circle circulation

The anchor coordinates `x(p) = dist(p, ι α)` restricted to the boundary circle are the tent
profiles `prof (t - α)`, affine between consecutive kinks `α + lπ`. The edge flux of
`OrientedPLFilling` is the trapezoid rule, which is exact for a product `f · g'` of affine
functions. So if the boundary polygon runs once around the circle and no edge has a kink of
either profile strictly inside it, the polygon flux equals the exact circulation:

* `prof_affine_on`: `prof` is affine on every `[mπ, (m + 1)π]`.
* `prof_affine_of_noKink`: `t ↦ prof (t - θ)` is affine on `[a, b]` if no `θ + lπ` lies in
  `(a, b)` (`NoKink θ a b`).
* `trapezoid_piece`: on such a piece the circulation integral equals the trapezoid edge flux.
* `polygon_trapezoid_eq_circulation`: summing over a lift `t₀ ≤ t₁ ≤ … ≤ t_N = t₀ + 2π`.
* `OrientedPLFilling.boundaryFlux_eq_circulation`: the same for the boundary polygon of an
  oriented PL filling whose vertices `bdry k` lift to such a `t`.
* `noKink_of_noMultiple`: for anchors `2πi/n` it suffices that no multiple of `π/n` lies
  strictly inside an edge (`NoMultiple n`).

This discharges the hypothesis `hbdry` of `OrientedN7.area_gt_of_comass` and
`OrientedN13.area_gt_of_comass` (`OrientedN7.area_gt_of_comass_polygon`,
`OrientedN13.area_gt_of_comass_polygon`). Their only remaining hypothesis is the comass bound.
-/

open MeasureTheory Set BoundaryCirculation

@[expose] public section

noncomputable section

namespace BoundaryCirculation

/-! ### Affine pieces of the tent profile -/

/-- `prof` is affine on `[mπ, (m + 1)π]` (slope `1` for even `m`, `-1` for odd `m`). -/
theorem prof_affine_on (m : ℤ) :
    ∃ p q : ℝ, ∀ u ∈ Icc ((m : ℝ) * Real.pi) (((m : ℝ) + 1) * Real.pi), prof u = p + q * u := by
  have hπ := Real.pi_pos
  obtain ⟨l, rfl | rfl⟩ := Int.even_or_odd' m
  · refine ⟨-(2 * l * Real.pi), 1, fun u ⟨hu1, hu2⟩ => ?_⟩
    push_cast at hu1 hu2
    rw [← prof_periodic.sub_int_mul_eq l,
      prof_of_nonneg (by linarith) (by linarith)]
    ring
  · refine ⟨2 * Real.pi + 2 * l * Real.pi, -1, fun u ⟨hu1, hu2⟩ => ?_⟩
    push_cast at hu1 hu2
    rw [← prof_periodic.sub_int_mul_eq l,
      prof_of_ge_pi (by linarith) (by linarith)]
    ring

/-- No kink `θ + lπ` of `t ↦ prof (t - θ)` lies strictly between `a` and `b`. -/
def NoKink (θ a b : ℝ) : Prop :=
  ∀ l : ℤ, ¬ (a < θ + l * Real.pi ∧ θ + l * Real.pi < b)

theorem prof_affine_of_noKink {θ a b : ℝ} (h : NoKink θ a b) :
    ∃ p q : ℝ, ∀ t ∈ Icc a b, prof (t - θ) = p + q * t := by
  have hπ := Real.pi_pos
  set m := ⌊(a - θ) / Real.pi⌋ with hm
  have h1 : (m : ℝ) * Real.pi ≤ a - θ := by
    have := Int.floor_le ((a - θ) / Real.pi)
    rwa [le_div_iff₀ hπ] at this
  have h2 : a - θ < ((m : ℝ) + 1) * Real.pi := by
    have := Int.lt_floor_add_one ((a - θ) / Real.pi)
    rwa [div_lt_iff₀ hπ] at this
  have h3 : b - θ ≤ ((m : ℝ) + 1) * Real.pi := by
    by_contra hc
    replace hc := not_le.mp hc
    exact h (m + 1) ⟨by push_cast; linarith, by push_cast; linarith⟩
  obtain ⟨p, q, hpq⟩ := prof_affine_on m
  refine ⟨p - q * θ, q, fun t ht => ?_⟩
  rw [hpq (t - θ) ⟨by linarith [ht.1], by linarith [ht.2]⟩]
  ring

/-! ### The trapezoid rule is exact on affine pieces -/

/-- The circulation integrand `prof (t - α) · (d/dt) prof (t - β)`. -/
def integrand (α β : ℝ) (t : ℝ) : ℝ := prof (t - α) * deriv (fun s => prof (s - β)) t

theorem integrand_periodic (α β : ℝ) : Function.Periodic (integrand α β) (2 * Real.pi) :=
  fun u => by
    rw [integrand, integrand, show u + 2 * Real.pi - α = u - α + 2 * Real.pi by ring,
      prof_periodic, deriv_prof_sub_periodic]

theorem trapezoid_piece {α β a b : ℝ} (hab : a ≤ b)
    (hα : ∃ p q : ℝ, ∀ t ∈ Icc a b, prof (t - α) = p + q * t)
    (hβ : ∃ r w : ℝ, ∀ t ∈ Icc a b, prof (t - β) = r + w * t) :
    IntervalIntegrable (integrand α β) volume a b ∧
      ∫ t in a..b, integrand α β t =
        (prof (a - α) + prof (b - α)) / 2 * (prof (b - β) - prof (a - β)) := by
  obtain ⟨p, q, hf⟩ := hα
  obtain ⟨r, w, hg⟩ := hβ
  obtain ⟨hi, he⟩ := piece (f := integrand α β) (g := fun t => p * w + (q * w) * t) hab
    (continuous_affine _ _) (fun t ht => by
      rw [integrand, hf t (Ioo_subset_Icc_self ht),
        deriv_prof_sub isOpen_Ioo (fun u hu => hg u (Ioo_subset_Icc_self hu)) ht]
      ring)
  refine ⟨hi, ?_⟩
  rw [he, integral_affine, hf a ⟨le_rfl, hab⟩, hf b ⟨hab, le_rfl⟩, hg a ⟨le_rfl, hab⟩,
    hg b ⟨hab, le_rfl⟩]
  ring

/-- **Exact trapezoid sum.** For a lift `t₀ ≤ … ≤ t_N = t₀ + 2π` of the boundary polygon with
no kink of either profile strictly inside an edge, the trapezoid fluxes sum to the
circulation. -/
theorem polygon_trapezoid_eq_circulation {α β : ℝ} {N : ℕ} (t : ℕ → ℝ)
    (hmono : ∀ k < N, t k ≤ t (k + 1)) (hper : t N = t 0 + 2 * Real.pi)
    (hα : ∀ k < N, NoKink α (t k) (t (k + 1))) (hβ : ∀ k < N, NoKink β (t k) (t (k + 1))) :
    ∑ k ∈ Finset.range N, (prof (t k - α) + prof (t (k + 1) - α)) / 2 *
      (prof (t (k + 1) - β) - prof (t k - β)) = circulation α β := by
  have hp := fun k (hk : k < N) => trapezoid_piece (hmono k hk)
    (prof_affine_of_noKink (hα k hk)) (prof_affine_of_noKink (hβ k hk))
  calc _ = ∑ k ∈ Finset.range N, ∫ u in t k..t (k + 1), integrand α β u :=
        Finset.sum_congr rfl fun k hk => (hp k (Finset.mem_range.1 hk)).2.symm
    _ = ∫ u in t 0..t N, integrand α β u :=
        intervalIntegral.sum_integral_adjacent_intervals fun k hk => (hp k hk).1
    _ = circulation α β := by
        rw [hper, (integrand_periodic α β).intervalIntegral_add_eq (t 0) 0, zero_add]
        rfl

/-! ### Anchors at multiples of `2π/n` -/

/-- No multiple of `π/n` lies strictly between `a` and `b`. -/
def NoMultiple (n : ℕ) (a b : ℝ) : Prop :=
  ∀ m : ℤ, ¬ (a < m * Real.pi / n ∧ m * Real.pi / n < b)

theorem noKink_of_noMultiple {n : ℕ} (hn : 0 < n) (i : ℕ) {a b : ℝ} (h : NoMultiple n a b) :
    NoKink (2 * Real.pi * i / n) a b := by
  intro l hl
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have e : 2 * Real.pi * i / n + l * Real.pi =
      ((2 * (i : ℤ) + l * (n : ℤ) : ℤ) : ℝ) * Real.pi / n := by
    push_cast
    field_simp
  rw [e] at hl
  exact h _ hl

end BoundaryCirculation

/-! ### The boundary polygon of an oriented PL filling -/

theorem IsometricFilling.dist_ι_coe {M : Type*} [MetricSpace M] [CompactSpace M]
    [MeasurableSpace M] [BorelSpace M] (F : IsometricFilling M) (t θ : ℝ) :
    dist (F.ι (t : Circle2Pi)) (F.ι (θ : Circle2Pi)) = prof (t - θ) := by
  rw [F.isometry_ι.dist_eq, dist_eq_norm, ← AddCircle.coe_sub]
  rfl

/-- Sums over `ZMod N` are sums over `range N`. -/
theorem zmod_sum_eq_sum_range {N : ℕ} [NeZero N] (g : ZMod N → ℝ) :
    ∑ k, g k = ∑ k ∈ Finset.range N, g k := by
  have hinj : Function.Injective (fun i : Fin N => ((i : ℕ) : ZMod N)) := by
    intro a b hab
    have := congrArg ZMod.val hab
    simp only [ZMod.val_natCast, Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt] at this
    exact Fin.ext this
  have hbij := (Fintype.bijective_iff_injective_and_card _).2 ⟨hinj, by simp [ZMod.card]⟩
  rw [← Fin.sum_univ_eq_sum_range (fun k => g k)]
  exact (Fintype.sum_bijective _ hbij _ _ fun _ => rfl).symm

namespace OrientedPLFilling

variable {M : Type*} [MetricSpace M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]

/-- **Polygon flux = circulation.** If the boundary vertices `bdry k` lift to reals
`t₀ ≤ t₁ ≤ … ≤ t_N = t₀ + 2π` (the polygon runs once around the circle) and no kink of either
anchor profile lies strictly inside an edge, the boundary flux of the anchor coordinates
`dist(·, ι α)`, `dist(·, ι β)` is the exact circulation. -/
theorem boundaryFlux_eq_circulation (F : OrientedPLFilling M) (t : ℕ → ℝ)
    (hbdry : ∀ k < F.N, F.bdry (k : ZMod F.N) = (t k : Circle2Pi))
    (hmono : ∀ k < F.N, t k ≤ t (k + 1)) (hper : t F.N = t 0 + 2 * Real.pi)
    {α β : ℝ} (hα : ∀ k < F.N, NoKink α (t k) (t (k + 1)))
    (hβ : ∀ k < F.N, NoKink β (t k) (t (k + 1))) :
    F.boundaryFlux (fun x => dist x (F.ι (α : Circle2Pi)))
      (fun x => dist x (F.ι (β : Circle2Pi))) = circulation α β := by
  have hb : ∀ k ≤ F.N, F.bdry (k : ZMod F.N) = (t k : Circle2Pi) := by
    intro k hk
    rcases hk.lt_or_eq with hk | rfl
    · exact hbdry k hk
    · rw [ZMod.natCast_self, ← Nat.cast_zero, hbdry 0 (NeZero.pos _), hper,
        AddCircle.coe_add_period]
  rw [boundaryFlux, zmod_sum_eq_sum_range,
    ← polygon_trapezoid_eq_circulation t hmono hper hα hβ]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk := Finset.mem_range.1 hk
  rw [← Nat.cast_succ (R := ZMod F.N) k, hb k hk.le, hb (k + 1) hk, edgeFlux]
  simp only [F.toIsometricFilling.dist_ι_coe]

end OrientedPLFilling

/-! ### Discharging `hbdry` for the `n = 7` and `n = 13` certificates -/

namespace OrientedN7

variable {M : Type*} [MetricSpace M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]

/-- **Conditional `n = 7` bound, polygon form.** For an oriented PL filling whose boundary
polygon runs once around the circle (lift `t₀ ≤ … ≤ t_N = t₀ + 2π`) with no multiple of `π/7`
strictly inside an edge, the (uncertified) comass bound `rho` alone gives `∑ A f > 2π²/3`. -/
theorem area_gt_of_comass_polygon (F : OrientedPLFilling M) (A : F.Face → ℝ)
    (hcomass : ∀ f, F.sign f * ∑ i, ∑ j, weight i j * F.faceArea (anchor F i) (anchor F j) f ≤
      rho * A f)
    (t : ℕ → ℝ) (hbdry : ∀ k < F.N, F.bdry (k : ZMod F.N) = (t k : Circle2Pi))
    (hmono : ∀ k < F.N, t k ≤ t (k + 1)) (hper : t F.N = t 0 + 2 * Real.pi)
    (hkink : ∀ k < F.N, NoMultiple 7 (t k) (t (k + 1))) :
    2 * Real.pi ^ 2 / 3 < ∑ f, A f := by
  have e : ∀ i : Fin 7, angle i = 2 * Real.pi * (i.val : ℝ) / ((7 : ℕ) : ℝ) := fun i => by
    rw [angle, Nat.cast_ofNat]
  have hk : ∀ i : Fin 7, ∀ k < F.N, NoKink (angle i) (t k) (t (k + 1)) := fun i k hk' => by
    rw [e]
    exact noKink_of_noMultiple (by norm_num) i.val (hkink k hk')
  exact area_gt_of_comass F A hcomass fun i j =>
    F.boundaryFlux_eq_circulation t hbdry hmono hper (hk i) (hk j)

end OrientedN7

namespace OrientedN13

variable {M : Type*} [MetricSpace M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]

/-- **Conditional `n = 13` bound, polygon form.** As `OrientedN7.area_gt_of_comass_polygon`,
with no multiple of `π/13` strictly inside a boundary edge. -/
theorem area_gt_of_comass_polygon (F : OrientedPLFilling M) (A : F.Face → ℝ)
    (hcomass : ∀ f, F.sign f * ∑ i, ∑ j, weight i j * F.faceArea (anchor F i) (anchor F j) f ≤
      rho * A f)
    (t : ℕ → ℝ) (hbdry : ∀ k < F.N, F.bdry (k : ZMod F.N) = (t k : Circle2Pi))
    (hmono : ∀ k < F.N, t k ≤ t (k + 1)) (hper : t F.N = t 0 + 2 * Real.pi)
    (hkink : ∀ k < F.N, NoMultiple 13 (t k) (t (k + 1))) :
    2 * Real.pi ^ 2 / 3 < ∑ f, A f := by
  have e : ∀ i : Fin 13, angle i = 2 * Real.pi * (i.val : ℝ) / ((13 : ℕ) : ℝ) := fun i => by
    rw [angle, Nat.cast_ofNat]
  have hk : ∀ i : Fin 13, ∀ k < F.N, NoKink (angle i) (t k) (t (k + 1)) := fun i k hk' => by
    rw [e]
    exact noKink_of_noMultiple (by norm_num) i.val (hkink k hk')
  exact area_gt_of_comass F A hcomass fun i j =>
    F.boundaryFlux_eq_circulation t hbdry hmono hper (hk i) (hk j)

end OrientedN13

end

end
