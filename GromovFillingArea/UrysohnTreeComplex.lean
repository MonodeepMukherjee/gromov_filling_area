/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.UrysohnTreePod
public import GromovFillingArea.UrysohnHemisphereComplex

/-!
# Tree width over geometric complexes, and its sharp value on the hemisphere

`treeWidth k X` is the Urysohn width restricted to finite geometric complexes of dimension
`≤ k` whose underlying space is connected-Helly (tree complexes). So
`urysohnWidth k X ≤ treeWidth k X`.

* `connectedHelly_of_injective`: the Helly property pulls back along continuous injections.
* `connectedHelly_starK`: the star complex `starK ⊂ ℝ⁴` is connected-Helly. It injects into
  `Pod 3` through its last three coordinates.
* `two_pi_div_three_le_treeWidth`: `2π/3 ≤ treeWidth k M` for every isometric filling `M`.
* `treeWidth_one_hemi`: **`treeWidth 1 Hemi = 2π/3`**.
-/

open Set Metric UrysohnWidth UrysohnStarPod UrysohnTree UrysohnTreePod UrysohnHemisphere
  UrysohnHemisphereComplex Hemisphere Geometry
open scoped ENNReal

@[expose] public section

noncomputable section

namespace UrysohnTreeComplex

/-- **The Helly property pulls back along continuous injections.** -/
theorem connectedHelly_of_injective {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    {h : Y → Z} (hc : Continuous h) (hi : Function.Injective h) (hZ : ConnectedHelly Z) :
    ConnectedHelly Y := by
  intro A B C hA hB hC hAB hBC hCA
  obtain ⟨z, ⟨⟨a, ha, rfl⟩, ⟨b, hb, hba⟩⟩, ⟨c, hc', hca⟩⟩ :=
    hZ _ _ _ (hA.image h hc.continuousOn) (hB.image h hc.continuousOn)
      (hC.image h hc.continuousOn) ((hAB.image h).mono (image_inter_subset h A B))
      ((hBC.image h).mono (image_inter_subset h B C))
      ((hCA.image h).mono (image_inter_subset h C A))
  exact ⟨a, ⟨ha, hi hba ▸ hb⟩, hi hca ▸ hc'⟩

/-! ### Width over tree complexes -/

/-- Urysohn width over finite geometric complexes of dimension `≤ k` whose space is
connected-Helly. -/
def treeWidth (k : ℕ) (X : Type*) [PseudoEMetricSpace X] : ℝ≥0∞ :=
  ⨅ (N : ℕ) (K : SimplicialComplex ℝ (Amb N)) (_ : IsComplexOfDim k K)
    (_ : ConnectedHelly K.space), widthInto X K.space

theorem treeWidth_le {X : Type*} [PseudoEMetricSpace X] {k N : ℕ}
    {K : SimplicialComplex ℝ (Amb N)} (hK : IsComplexOfDim k K) (hH : ConnectedHelly K.space)
    (f : C(X, K.space)) : treeWidth k X ≤ fibreWidth f :=
  (iInf_le _ N).trans <| (iInf_le _ K).trans <| (iInf_le _ hK).trans <|
    (iInf_le _ hH).trans (widthInto_le f)

theorem urysohnWidth_le_treeWidth {X : Type*} [PseudoEMetricSpace X] (k : ℕ) :
    urysohnWidth k X ≤ treeWidth k X :=
  le_iInf fun _ => le_iInf fun _ => le_iInf fun hK => le_iInf fun _ =>
    le_widthInto fun f => urysohnWidth_le hK f

variable {M : Type*} [MetricSpace M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]

/-- **Every filling has tree width `≥ 2π/3`.** -/
theorem two_pi_div_three_le_treeWidth (F : IsometricFilling M) (k : ℕ) :
    ENNReal.ofReal (2 * Real.pi / 3) ≤ treeWidth k M :=
  le_iInf fun _ => le_iInf fun _ => le_iInf fun _ => le_iInf fun hH =>
    two_pi_div_three_le_widthInto_of_connectedHelly F hH

/-! ### The star complex is a tree -/

/-- Every point of `starK` is `ctr + t (tip i - ctr)` with `t ∈ [0, 1]`. -/
theorem exists_rep {v : Amb 4} (hv : v ∈ starK.space) :
    ∃ i : Fin 3, ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ v = ctr + t • (tip i - ctr) := by
  obtain ⟨s, hs, hvs⟩ := SimplicialComplex.mem_space_iff.1 hv
  obtain ⟨-, i, hi⟩ := mem_starK_faces.1 hs
  have hv' : v ∈ convexHull ℝ ({ctr, tip i} : Set (Amb 4)) := by
    refine convexHull_mono ?_ hvs
    intro x hx
    have := hi (Finset.mem_coe.1 hx)
    simpa using this
  rw [convexHull_pair] at hv'
  obtain ⟨p, t, hp, ht, hpt, rfl⟩ := hv'
  refine ⟨i, t, ht, by linarith, ?_⟩
  rw [show p = 1 - t by linarith]
  simp only [smul_sub, sub_smul, one_smul]
  abel

theorem rep_coord_succ (i j : Fin 3) (t : ℝ) :
    (ctr + t • (tip i - ctr)) j.succ = if j = i then t else 0 := by
  by_cases h : j = i
  · subst h; simp [ctr, tip, bv]
  · simp [ctr, tip, bv, h]

theorem rep_coord_zero (i : Fin 3) (t : ℝ) : (ctr + t • (tip i - ctr)) 0 = 1 - t := by
  simp [ctr, tip, bv]
  ring

/-- The centre coordinate is `1 -` the sum of the tip coordinates. -/
theorem coord_zero_eq {v : Amb 4} (hv : v ∈ starK.space) :
    v 0 = 1 - ∑ j : Fin 3, v j.succ := by
  obtain ⟨i, t, -, -, rfl⟩ := exists_rep hv
  simp only [rep_coord_succ, rep_coord_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The last three coordinates of a point of `starK`. -/
def toPodVec (v : starK.space) : Fin 3 → ℝ := fun j => (v : Amb 4) j.succ

theorem toPodVec_mem (v : starK.space) : toPodVec v ∈ Pod 3 := by
  obtain ⟨i, t, ht0, -, hv⟩ := exists_rep v.2
  refine ⟨fun j => ?_, fun j j' hj hj' => ?_⟩
  · simp only [toPodVec, hv, rep_coord_succ]
    split_ifs <;> linarith
  · simp only [toPodVec, hv, rep_coord_succ] at hj hj'
    split_ifs at hj hj' with h1 h2 <;> simp_all

/-- `starK → Pod 3`. -/
def toPod (v : starK.space) : Pod 3 := ⟨toPodVec v, toPodVec_mem v⟩

theorem continuous_toPod : Continuous toPod := by
  refine Continuous.subtype_mk (continuous_pi fun j => ?_) _
  exact (EuclideanSpace.proj (j.succ : Fin 4)).continuous.comp continuous_subtype_val

theorem toPod_injective : Function.Injective toPod := by
  intro v w h
  have hc : ∀ j : Fin 3, (v : Amb 4) j.succ = (w : Amb 4) j.succ := fun j =>
    congrFun (congrArg Subtype.val h) j
  refine Subtype.ext (PiLp.ext fun k => ?_)
  refine Fin.cases ?_ (fun j => hc j) k
  rw [coord_zero_eq v.2, coord_zero_eq w.2]
  simp only [hc]

/-- **The star complex is connected-Helly.** -/
theorem connectedHelly_starK : ConnectedHelly starK.space :=
  connectedHelly_of_injective continuous_toPod toPod_injective connectedHelly_pod

/-- **`treeWidth 1 Hemi = 2π/3`.** -/
theorem treeWidth_one_hemi : treeWidth 1 Hemi = ENNReal.ofReal (2 * Real.pi / 3) :=
  le_antisymm ((treeWidth_le isComplexOfDim_starK connectedHelly_starK ψK).trans
    fibreWidth_ψK_le) (two_pi_div_three_le_treeWidth hemiIsometricFilling 1)

end UrysohnTreeComplex

end

end
