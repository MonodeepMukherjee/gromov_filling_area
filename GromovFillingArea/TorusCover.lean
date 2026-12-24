/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.TorusData0
public import GromovFillingArea.TorusData1
public import GromovFillingArea.TorusData2
public import GromovFillingArea.TorusData3
public import GromovFillingArea.TorusData4
public import GromovFillingArea.TorusData5
public import GromovFillingArea.TorusData6
public import GromovFillingArea.TorusData7
public import GromovFillingArea.TorusData8
public import GromovFillingArea.TorusData9
public import GromovFillingArea.TorusData10
public import GromovFillingArea.TorusData11
public import GromovFillingArea.TorusData12
public import GromovFillingArea.TorusData13
public import GromovFillingArea.TorusData14
public import GromovFillingArea.TorusData15

/-!
# The torus calibration inequality for all admissible boxes

`GromovFillingArea.TorusWalk` reduces the inequality `Bound l` for an admissible box `l` to the
canonical boxes below the nodes of a search tree of depth `3` from each top `h ∈ {6, …, 11}`.
The nodes and their certificates are in the modules `TorusData0`, …, `TorusData15`. This file
checks that the nodes cover the trees (`front_ok`, by the kernel) and that each node passes its
walk (`allData_ok`), and concludes `bound_of_adm`: every admissible box satisfies `Bound`.
-/

@[expose] public section

namespace TorusCalibration

/-- All nodes with their certificates. -/
def allData : List (List ℕ × List ℕ) :=
  data0 ++ data1 ++ data2 ++ data3 ++ data4 ++ data5 ++ data6 ++ data7 ++ data8 ++
    data9 ++ data10 ++ data11 ++ data12 ++ data13 ++ data14 ++ data15

theorem allData_ok : allData.all checkNode = true := by
  simp only [allData, List.all_append, data0_ok, data1_ok, data2_ok, data3_ok, data4_ok,
    data5_ok, data6_ok, data7_ok, data8_ok, data9_ok, data10_ok, data11_ok, data12_ok,
    data13_ok, data14_ok, data15_ok, Bool.and_self]

/-- The search trees from the tops `6, …, 11` are covered by the nodes. -/
theorem front_ok :
    front 6 (allData.map Prod.fst) 3 11 6 [] = true ∧
    front 7 (allData.map Prod.fst) 3 11 7 [] = true ∧
    front 8 (allData.map Prod.fst) 3 11 8 [] = true ∧
    front 9 (allData.map Prod.fst) 3 11 9 [] = true ∧
    front 10 (allData.map Prod.fst) 3 11 10 [] = true ∧
    front 11 (allData.map Prod.fst) 3 11 11 [] = true := by
  decide +kernel

/-- Every node satisfies its walk. -/
theorem cover_nodes : ∀ l ∈ allData.map Prod.fst, Cov (12 - l.length) l := by
  intro l hl
  obtain ⟨d, hd, hdl⟩ := List.mem_map.1 hl
  have hc := List.all_eq_true.1 allData_ok d hd
  obtain ⟨l', cs⟩ := d
  simp only at hdl
  subst hdl
  refine checkNode_sound ?_ hc
  rintro rfl
  simp [checkNode] at hc

/-- **Every admissible box satisfies the torus inequality.** -/
theorem bound_of_adm {l : List ℕ} (hA : Adm l) : Bound l := by
  obtain ⟨f6, f7, f8, f9, f10, f11⟩ := front_ok
  refine bound_of_front cover_nodes 3 (fun h hh1 hh2 => ?_) hA
  interval_cases h <;> assumption

end TorusCalibration
