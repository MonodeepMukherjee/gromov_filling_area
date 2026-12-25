/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.IvanovPolarDisk
public import GromovFillingArea.PlanarDirOrder

/-!
# Cyclic families from distance functions (route F, items (ii) and (iv))

`IvanovPolarDisk.CyclicFamily` asks, at a.e. point of the polar box, for frame covectors
`d fᵢ = ⟪wᵢ, A ·⟫` whose unit vectors `wᵢ` are in cyclic order, encoded by angles `θ₀ + αᵢ`
with `α` monotone in `[0, 2π]`. This file derives that encoding from geometric data:

* `DistanceChart n ρ`: at a.e. `x`, a frame `A` with `det A = ρ x`, and disjoint injective
  arcs `γᵢ` (the shortest paths from `x` to the boundary points `pᵢ`, read in a chart centred
  at `x` that sends the disk to the unit disk) ending at boundary angles in increasing order,
  with initial directions `e^{iψᵢ}`; the covector of `fᵢ` is the frame covector of the unit
  vector at angle `ψᵢ + β` (one common rotation `β`, e.g. `β = π` for `d(pᵢ, ·)`, whose
  gradient points away from `pᵢ`).
* `exists_alpha`: sorted angles within one turn give `θ₀, α` in the form `CyclicFamily` needs.
* `DistanceChart.toCyclicFamily` and `two_pi_le_area_of_distanceChart`.

`DistanceChart` is the remaining hypothesis (M5 in `plans/ivanov_disk_route.md`): building it
for a Riemannian disk needs the Lipschitz polar chart, the a.e. unit gradient of `d(pᵢ, ·)`
(`IvanovDistanceGradient`) and the centred chart at each `x`. Its order part is discharged
here by `PlanarDirOrder.dir_order` (Ivanov Lemma 2.3, no Jordan curve theorem).
-/

open Real Set MeasureTheory Filter Topology Complex
open GreenBox IvanovPolar IvanovPeriodic IvanovPolygon IvanovPolarDisk

@[expose] public section

noncomputable section

namespace IvanovCyclicFromDistance

/-- Equal unit complex numbers give equal (rotated) polar unit vectors. -/
theorem polar_congr {a b : ℝ} (β : ℝ) (h : Complex.exp (a * I) = Complex.exp (b * I)) :
    polar 1 (a + β) = polar 1 (b + β) := by
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  have him := congrArg Complex.im hk
  simp at him
  have ha : a + β = b + β + k * (2 * π) := by linarith
  simp only [polar, one_mul, ha, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

/-- Sorted angles within one turn, rewritten as `θ₀ + αᵢ` with `α` as in `CyclicFamily`. -/
theorem exists_alpha {n : ℕ} (ψ : ℕ → ℝ) (hs : ∀ i j, i < j → j < n → ψ i ≤ ψ j)
    (hw : ∀ i < n, ψ i ≤ ψ 0 + 2 * π) :
    ∃ α : ℕ → ℝ, (∀ i, 0 ≤ α i) ∧ (∀ i, α i ≤ 2 * π) ∧ α 0 = 0 ∧ α n = 0 ∧
      (∀ j k, j < k → k < n → α j ≠ 0 → α k ≠ 0 → α j ≤ α k) ∧
      ∀ i < n, ψ 0 + α i = ψ i := by
  refine ⟨fun i => if i < n then ψ i - ψ 0 else 0, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    dsimp only
    split_ifs with hi
    · rcases Nat.eq_zero_or_pos i with rfl | hp
      · simp
      · linarith [hs 0 i hp hi]
    · exact le_rfl
  · intro i
    dsimp only
    split_ifs with hi
    · linarith [hw i hi]
    · positivity
  · dsimp only
    split_ifs <;> simp
  · simp
  · intro j k hjk hk _ _
    simp only [hk, hjk.trans hk, ite_true]
    linarith [hs j k hjk hk]
  · intro i hi
    simp only [hi, ite_true]
    ring

/-- The pointwise data at `x`: a frame of density `ρ x` and the shortest-path arcs of a chart
centred at `x`, with the covectors of `fᵢ` given by their initial directions. -/
def PointData (n : ℕ) (ρ : ℝ × ℝ → ℝ) (f : ℕ → ℝ × ℝ → ℝ) (x : ℝ × ℝ) : Prop :=
  ∃ a b c d β : ℝ, ∃ γ : ℕ → ℝ → ℂ, ∃ θ ψ : ℕ → ℝ,
    ρ x = a * d - b * c ∧ 0 ≤ a * d - b * c ∧
    (∀ i < n, ContinuousOn (γ i) (Ioc 0 1)) ∧
    (∀ i < n, ∀ t ∈ Ioc (0 : ℝ) 1, γ i t ≠ 0) ∧
    (∀ i < n,
      Tendsto (fun t => γ i t / (‖γ i t‖ : ℂ)) (𝓝[>] 0) (𝓝 (Complex.exp (ψ i * I)))) ∧
    (∀ i < n, Tendsto (γ i) (𝓝[>] 0) (𝓝 0)) ∧
    (∀ i < n, ∀ t ∈ Ioo (0 : ℝ) 1, ‖γ i t‖ < 1) ∧
    (∀ i < n, γ i 1 = Complex.exp (θ i * I)) ∧
    (∀ i < n, ∀ j < n, ∀ s ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Ioc (0 : ℝ) 1,
      γ i s = γ j t → i = j ∧ s = t) ∧
    (∀ i j, i < j → j < n → θ i < θ j) ∧ (∀ i < n, θ i < θ 0 + 2 * π) ∧
    (∀ i < n, IsFrameCovector (fderiv ℝ (f i) x) (polar 1 (ψ i + β)) a b c d) ∧
    IsFrameCovector (fderiv ℝ (f n) x) (polar 1 (ψ 0 + β)) a b c d

/-- Route F data with the order condition stated geometrically (M5 hypothesis). -/
structure DistanceChart (n : ℕ) (ρ : ℝ × ℝ → ℝ) where
  K : NNReal
  f : ℕ → ℝ × ℝ → ℝ
  lipschitz : ∀ i ≤ n, LipschitzWith K (f i)
  boundary : ∀ i ≤ n, ∀ θ ∈ Icc 0 (2 * π), f i (θ, 0) = cdist (θ - i * (2 * π / n))
  periodic : ∀ i ≤ n, ∀ r ∈ Icc (0 : ℝ) 1, f i (2 * π, r) = f i (0, r)
  centre : ∀ i ≤ n, ∀ θ ∈ Icc 0 (2 * π), f i (θ, 1) = f i (0, 1)
  point : ∀ᵐ x ∂(volume.restrict box), PointData n ρ f x

/-- The pointwise step: `PointData` gives the `cyclic` field of `CyclicFamily`. -/
theorem cyclic_of_pointData {n : ℕ} (hn : 1 ≤ n) {ρ : ℝ × ℝ → ℝ} {f : ℕ → ℝ × ℝ → ℝ}
    {x : ℝ × ℝ} (h : PointData n ρ f x) :
    ∃ a b c d θ₀ : ℝ, ∃ α : ℕ → ℝ,
      ρ x = a * d - b * c ∧ 0 ≤ a * d - b * c ∧ (∀ i, 0 ≤ α i) ∧ (∀ i, α i ≤ 2 * π) ∧
      α 0 = 0 ∧ α n = 0 ∧ (∀ j k, j < k → k < n → α j ≠ 0 → α k ≠ 0 → α j ≤ α k) ∧
      ∀ i ≤ n, IsFrameCovector (fderiv ℝ (f i) x) (polar 1 (θ₀ + α i)) a b c d := by
  obtain ⟨a, b, c, d, β, γ, θ, ψ, hρ, hdet, hc, h0, hdir, hγ0, hin, hend, hinj, hθ, hθw,
    hf, hfn⟩ := h
  obtain ⟨ψ', hψe, hs, hw⟩ :=
    PlanarDirOrder.dir_order γ θ ψ hc h0 hdir hγ0 hin hend
      (fun i hi j hj hij s hs t ht h => hij (by rw [(hinj i hi j hj s hs t ht h).1])) hθ hθw
  obtain ⟨α, h0α, h2π, hα0, hαn, hord, hsum⟩ := exists_alpha ψ' hs hw
  refine ⟨a, b, c, d, ψ' 0 + β, α, hρ, hdet, h0α, h2π, hα0, hαn, hord, fun i hi => ?_⟩
  rcases hi.lt_or_eq with hi | rfl
  · have hp : polar 1 (ψ' 0 + β + α i) = polar 1 (ψ i + β) := by
      rw [show ψ' 0 + β + α i = ψ' i + β by linarith [hsum i hi]]
      exact polar_congr β (hψe i hi)
    rw [hp]
    exact hf i hi
  · have hp : polar 1 (ψ' 0 + β + α i) = polar 1 (ψ 0 + β) := by
      rw [hαn, add_zero]
      exact polar_congr β (hψe 0 hn)
    rw [hp]
    exact hfn

/-- **(ii)+(iv) of route F.** A `DistanceChart` is a `CyclicFamily`. -/
def DistanceChart.toCyclicFamily {n : ℕ} (hn : 1 ≤ n) {ρ : ℝ × ℝ → ℝ}
    (D : DistanceChart n ρ) : CyclicFamily n ρ where
  K := D.K
  f := D.f
  lipschitz := D.lipschitz
  boundary := D.boundary
  periodic := D.periodic
  centre := D.centre
  cyclic := D.point.mono fun _ hx => cyclic_of_pointData hn hx

/-- **Route F, with only the chart (M5) assumed.** -/
theorem two_pi_le_area_of_distanceChart {ρ : ℝ × ℝ → ℝ} (hρ : IntegrableOn ρ box)
    (D : ∀ n : ℕ, 2 ≤ n → DistanceChart n ρ) : 2 * π ≤ ∫ x in box, ρ x :=
  two_pi_le_area hρ fun n hn => (D n hn).toCyclicFamily (by omega)

end IvanovCyclicFromDistance

end
