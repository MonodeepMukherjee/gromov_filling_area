/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.IvanovPolarCoords
public import GromovFillingArea.IvanovCyclicInequalities
public import GromovFillingArea.IvanovCyclicHelpers

/-!
# Ivanov's sharp bound for Riemannian disks: assembly

* `cyclicFamily`: for `n ≥ 2` the distance functions to `n` equally spaced boundary points of a
  `RiemannianDisk` form an `IvanovPolarDisk.CyclicFamily`.
* `two_pi_le_area`: hence `2π ≤ ∫_{‖z‖ < 1} det A(z)`, with no cyclic-family hypothesis.

Scope: disks with a continuous Riemannian metric in a global Lipschitz chart, with shortest paths
assumed to exist (`RiemannianDisk.geodesic`). The area is the chart integral `∫ det A`; its
equality with the Hausdorff area of `M` is not proved here.
-/

open Set Filter Topology Complex Real MeasureTheory Metric IvanovFrameOrder IvanovPolarDisk
  IvanovPolarChart IvanovCyclicAssembly

@[expose] public section

noncomputable section

namespace IvanovDisk

namespace RiemannianDisk

theorem norm_chart_lt_one {x : ℝ × ℝ} (hr : x.2 ∈ Ioo (0 : ℝ) 1) : ‖chart x‖ < 1 := by
  rw [chart, clamp01_of_mem ⟨hr.1.le, hr.2.le⟩, norm_mul, norm_exp_ofReal_mul_I, mul_one,
    norm_real, Real.norm_eq_abs, abs_of_pos (by linarith [hr.2])]
  linarith [hr.1]

variable {M : Type*} [MetricSpace M] (D : RiemannianDisk M)

/-- An interior point is not a boundary point. -/
theorem bpt_ne {z : ℂ} (hz : ‖z‖ < 1) (θ : ℝ) : D.bpt θ ≠ D.Φ z := by
  intro h
  have he : ‖exp (θ * I)‖ = 1 := norm_exp_ofReal_mul_I θ
  have := D.inj (by simp [he]) (by simpa using hz.le) h
  rw [← this, he] at hz
  exact lt_irrefl _ hz

/-- **The cyclic family of a Riemannian disk.** -/
theorem cyclicFamily {n : ℕ} (hn : 2 ≤ n) :
    Nonempty (CyclicFamily n (fun x => detC (D.A (chart x)) * (1 - x.2))) := by
  obtain ⟨K', hK⟩ := D.exists_lipschitz
  refine ⟨CyclicFamily.ofChart (K := K') (D.fam n) (fun i _ => hK _)
    (fun i _ θ _ => D.fam_boundary n i θ) ?_⟩
  have hdiff : ∀ᵐ x ∂(volume.restrict IvanovPolar.box),
      ∀ i : ℕ, DifferentiableAt ℝ (D.fam n i) (chart x) :=
    ae_all_iff.2 fun i => IvanovCyclicAE.ae_differentiableAt_chart (hK _)
  filter_upwards [hdiff, IvanovCyclicAE.ae_box_r_mem] with x hd hr
  have hz := norm_chart_lt_one hr
  choose v hv using fun i : ℕ => D.exists_hasDir (z := chart x) (by simpa using hz)
    (D.bpt_ne hz (i * (2 * π / n))) (hd i)
  exact D.cyclic_data hn hr v (fun i _ => hv i) (fun i _ => hd i)

/-- **Ivanov's sharp bound for Riemannian disks:** `2π ≤ ∫ det A`. -/
theorem two_pi_le_area : 2 * π ≤ ∫ z in ball (0 : ℂ) 1, detC (D.A z) := by
  rw [← IvanovCyclicHelpers.integral_box_eq fun z => detC (D.A z)]
  exact IvanovPolarDisk.two_pi_le_area D.integrable_det fun n hn => (D.cyclicFamily hn).some

end RiemannianDisk

end IvanovDisk
