/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.IvanovPolarAssembly
public import GromovFillingArea.IvanovPolygonBound

/-!
# Ivanov route: `2π ≤ Area` for a disk carrying cyclic distance families

Ivanov §4 (arXiv:0910.2257) in polar coordinates, with the pointwise step discharged.

At a point `x` of the polar box let `A = [[a, b], [c, d]]` be a frame of the metric
(`g = AᵀA`, so the area density is `ρ = det A = ad - bc ≥ 0`). A covector of `g`-norm one is
`ξ(v) = ⟪w, A v⟫` with `w` a Euclidean unit vector. If `d fᵢ` are such covectors with `wᵢ`
in cyclic order (Ivanov, Def. 3.1), then by Cauchy–Binet `det(dfᵢ, dfᵢ₊₁) = det A · det(wᵢ, wᵢ₊₁)`
and the inscribed-polygon bound (`IvanovPolygon.sum_det_cyclic_unit_le_two_pi`) gives
`Σᵢ det D(fᵢ, fᵢ₊₁) ≤ 2πρ`: exactly the pointwise hypothesis of
`IvanovPolar.ivanov_polar_bound`.

* `jac_frame`: Cauchy–Binet for the frame.
* `sum_jac_le_of_frame`: Ivanov's Prop. 3.7 pointwise, `Σ det D(fᵢ, fᵢ₊₁) ≤ 2πρ`.
* `CyclicFamily`: the data of Ivanov §4 for `n` boundary points.
* `CyclicFamily.area_bound`: `2π(1 - 2/n) ≤ ∫ ρ`.
* `two_pi_le_area`: **if cyclic families exist for every `n ≥ 2`, then `2π ≤ ∫ ρ`.**

What is *not* proved here: `CyclicFamily` is a hypothesis in this file, and it fails for
arbitrary `ρ`. For a disk with a continuous Riemannian metric in a global Lipschitz chart, with
shortest paths assumed to exist (`IvanovDisk.RiemannianDisk`), the family is constructed
downstream in `IvanovRiemannianDisk`, which imports this file.
-/

@[expose] public section

namespace IvanovPolarDisk

open Real Set MeasureTheory Filter Topology GreenBox IvanovPolar IvanovPeriodic IvanovPolygon

/-- Covector `v ↦ ⟪w, A v⟫` read on the basis vectors, `A = [[a, b], [c, d]]`. -/
def IsFrameCovector (L : ℝ × ℝ →L[ℝ] ℝ) (w : ℝ × ℝ) (a b c d : ℝ) : Prop :=
  L (1, 0) = w.1 * a + w.2 * c ∧ L (0, 1) = w.1 * b + w.2 * d

/-- **Cauchy–Binet** for frame covectors. -/
theorem jac_frame {F₁ F₂ : ℝ × ℝ → ℝ} {x : ℝ × ℝ} {w₁ w₂ : ℝ × ℝ} {a b c d : ℝ}
    (h₁ : IsFrameCovector (fderiv ℝ F₁ x) w₁ a b c d)
    (h₂ : IsFrameCovector (fderiv ℝ F₂ x) w₂ a b c d) :
    jac F₁ F₂ x = (a * d - b * c) * det2 w₁ w₂ := by
  simp only [jac, h₁.1, h₁.2, h₂.1, h₂.2, det2]
  ring

/-- **Ivanov's Prop. 3.7, pointwise.** Frame covectors with unit vectors `wᵢ` in cyclic order
satisfy `Σᵢ det D(fᵢ, fᵢ₊₁) ≤ 2π · det A`. -/
theorem sum_jac_le_of_frame {n : ℕ} (f : ℕ → ℝ × ℝ → ℝ) (x : ℝ × ℝ) {a b c d : ℝ}
    (hdet : 0 ≤ a * d - b * c) (θ₀ : ℝ) (α : ℕ → ℝ) (h0 : ∀ i, 0 ≤ α i)
    (h2π : ∀ i, α i ≤ 2 * π) (hα0 : α 0 = 0) (hαn : α n = 0)
    (hord : ∀ j k, j < k → k < n → α j ≠ 0 → α k ≠ 0 → α j ≤ α k)
    (hf : ∀ i ≤ n, IsFrameCovector (fderiv ℝ (f i) x) (polar 1 (θ₀ + α i)) a b c d) :
    ∑ i ∈ Finset.range n, jac (f i) (f (i + 1)) x ≤ 2 * π * (a * d - b * c) := by
  have hrw : ∑ i ∈ Finset.range n, jac (f i) (f (i + 1)) x =
      (a * d - b * c) *
        ∑ i ∈ Finset.range n, det2 (polar 1 (θ₀ + α i)) (polar 1 (θ₀ + α (i + 1))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.1 hi
    exact jac_frame (hf i hi'.le) (hf (i + 1) hi')
  rw [hrw, mul_comm (2 * π)]
  exact mul_le_mul_of_nonneg_left
    (sum_det_cyclic_unit_le_two_pi n θ₀ α h0 h2π hα0 hαn hord) hdet

/-- Ivanov §4 data for `n` equally spaced boundary points on the polar box: Lipschitz functions
with circle-distance boundary values, periodic in `θ`, constant at the centre, whose
differentials are a.e. unit covectors (for a frame of area density `ρ`) in cyclic order. -/
structure CyclicFamily (n : ℕ) (ρ : ℝ × ℝ → ℝ) where
  K : NNReal
  f : ℕ → ℝ × ℝ → ℝ
  lipschitz : ∀ i ≤ n, LipschitzWith K (f i)
  boundary : ∀ i ≤ n, ∀ θ ∈ Icc 0 (2 * π), f i (θ, 0) = cdist (θ - i * (2 * π / n))
  periodic : ∀ i ≤ n, ∀ r ∈ Icc (0 : ℝ) 1, f i (2 * π, r) = f i (0, r)
  centre : ∀ i ≤ n, ∀ θ ∈ Icc 0 (2 * π), f i (θ, 1) = f i (0, 1)
  cyclic : ∀ᵐ x ∂(volume.restrict box), ∃ a b c d θ₀ : ℝ, ∃ α : ℕ → ℝ,
    ρ x = a * d - b * c ∧ 0 ≤ a * d - b * c ∧ (∀ i, 0 ≤ α i) ∧ (∀ i, α i ≤ 2 * π) ∧
    α 0 = 0 ∧ α n = 0 ∧ (∀ j k, j < k → k < n → α j ≠ 0 → α k ≠ 0 → α j ≤ α k) ∧
    ∀ i ≤ n, IsFrameCovector (fderiv ℝ (f i) x) (polar 1 (θ₀ + α i)) a b c d

/-- **Ivanov's bound for one `n`.** -/
theorem CyclicFamily.area_bound {n : ℕ} (hn : 2 ≤ n) {ρ : ℝ × ℝ → ℝ}
    (hρ : IntegrableOn ρ box) (D : CyclicFamily n ρ) :
    2 * π * (1 - 2 / n) ≤ ∫ x in box, ρ x := by
  refine ivanov_polar_bound hn D.f D.lipschitz D.boundary D.periodic D.centre hρ ?_
  filter_upwards [D.cyclic] with x ⟨a, b, c, d, θ₀, α, hρx, hdet, h0, h2π, hα0, hαn, hord, hf⟩
  rw [hρx]
  exact sum_jac_le_of_frame D.f x hdet θ₀ α h0 h2π hα0 hαn hord hf

/-- `2π(1 - 2/n) → 2π`. -/
theorem le_of_forall_two_pi_sub {I : ℝ} (h : ∀ n : ℕ, 2 ≤ n → 2 * π * (1 - 2 / n) ≤ I) :
    2 * π ≤ I := by
  have ht : Tendsto (fun n : ℕ => 2 * π * (1 - 2 / (n : ℝ))) atTop (𝓝 (2 * π * (1 - 0))) :=
    ((tendsto_const_div_atTop_nhds_zero_nat 2).const_sub 1).const_mul (2 * π)
  rw [sub_zero, mul_one] at ht
  exact le_of_tendsto ht ((eventually_ge_atTop 2).mono fun n hn => h n hn)

/-- **Route F, conditional form.** A polar-parametrized disk with area density `ρ` that carries
Ivanov's cyclic distance families for every `n ≥ 2` has area at least `2π`. -/
theorem two_pi_le_area {ρ : ℝ × ℝ → ℝ} (hρ : IntegrableOn ρ box)
    (D : ∀ n : ℕ, 2 ≤ n → CyclicFamily n ρ) : 2 * π ≤ ∫ x in box, ρ x :=
  le_of_forall_two_pi_sub fun n hn => (D n hn).area_bound hn hρ

end IvanovPolarDisk

end
