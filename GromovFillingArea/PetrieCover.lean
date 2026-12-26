/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.PetrieData0
public import GromovFillingArea.PetrieData1
public import GromovFillingArea.PetrieData2
public import GromovFillingArea.PetrieData3
public import GromovFillingArea.PetrieData4
public import GromovFillingArea.PetrieData5
public import GromovFillingArea.PetrieData6
public import GromovFillingArea.PetrieData7
public import GromovFillingArea.PetrieData8
public import GromovFillingArea.PetrieData9
public import GromovFillingArea.PetrieData10
public import GromovFillingArea.PetrieData11
public import GromovFillingArea.PetrieData12
public import GromovFillingArea.PetrieData13
public import GromovFillingArea.PetrieData14
public import GromovFillingArea.PetrieData15
public import GromovFillingArea.PetrieData16
public import GromovFillingArea.PetrieData17
public import GromovFillingArea.PetrieData18
public import GromovFillingArea.PetrieData19
public import GromovFillingArea.PetrieData20
public import GromovFillingArea.PetrieData21
public import GromovFillingArea.PetrieData22
public import GromovFillingArea.PetrieData23
public import GromovFillingArea.PetrieData24
public import GromovFillingArea.PetrieData25
public import GromovFillingArea.PetrieData26
public import GromovFillingArea.PetrieData27
public import GromovFillingArea.PetrieData28
public import GromovFillingArea.PetrieData29
public import GromovFillingArea.PetrieData30
public import GromovFillingArea.PetrieData31
public import GromovFillingArea.PetrieData32
public import GromovFillingArea.PetrieData33
public import GromovFillingArea.PetrieData34
public import GromovFillingArea.PetrieData35
public import GromovFillingArea.PetrieData36
public import GromovFillingArea.PetrieData37
public import GromovFillingArea.PetrieData38
public import GromovFillingArea.PetrieData39
public import GromovFillingArea.PetrieData40
public import GromovFillingArea.PetrieData41
public import GromovFillingArea.PetrieData42
public import GromovFillingArea.PetrieData43
public import GromovFillingArea.PetrieData44
public import GromovFillingArea.PetrieData45
public import GromovFillingArea.PetrieData46
public import GromovFillingArea.PetrieData47
public import GromovFillingArea.PetrieData48
public import GromovFillingArea.PetrieData49
public import GromovFillingArea.PetrieData50
public import GromovFillingArea.PetrieData51
public import GromovFillingArea.PetrieData52
public import GromovFillingArea.PetrieData53
public import GromovFillingArea.PetrieData54
public import GromovFillingArea.PetrieData55
public import GromovFillingArea.PetrieData56
public import GromovFillingArea.PetrieData57
public import GromovFillingArea.PetrieData58
public import GromovFillingArea.PetrieData59
public import GromovFillingArea.PetrieData60
public import GromovFillingArea.PetrieData61
public import GromovFillingArea.PetrieData62
public import GromovFillingArea.PetrieData63
public import GromovFillingArea.PetrieData64
public import GromovFillingArea.PetrieData65
public import GromovFillingArea.PetrieData66
public import GromovFillingArea.PetrieData67
public import GromovFillingArea.PetrieData68

/-!
# The Petrie-cube calibration inequality for all admissible lists of cells

The modules `PetrieData0`, …, `PetrieData68` hold the nodes of the eight search trees of
`GromovFillingArea.PetrieWalk` with their certificates. The kernel checks that the nodes cover the
trees (`forest_ok`) and that each node passes its walk (`allData_ok`). Hence every admissible list
of cells satisfies `Bound` (`bound_of_adm`).
-/

@[expose] public section

namespace PetrieCalibration

/-- All nodes with their certificates. -/
def allData : List (List ℕ × List ℕ) :=
  data0 ++ data1 ++ data2 ++ data3 ++ data4 ++ data5 ++ data6 ++ data7 ++ data8 ++ data9 ++
    data10 ++ data11 ++ data12 ++ data13 ++ data14 ++ data15 ++ data16 ++ data17 ++
    data18 ++ data19 ++ data20 ++ data21 ++ data22 ++ data23 ++ data24 ++ data25 ++
    data26 ++ data27 ++ data28 ++ data29 ++ data30 ++ data31 ++ data32 ++ data33 ++
    data34 ++ data35 ++ data36 ++ data37 ++ data38 ++ data39 ++ data40 ++ data41 ++
    data42 ++ data43 ++ data44 ++ data45 ++ data46 ++ data47 ++ data48 ++ data49 ++
    data50 ++ data51 ++ data52 ++ data53 ++ data54 ++ data55 ++ data56 ++ data57 ++
    data58 ++ data59 ++ data60 ++ data61 ++ data62 ++ data63 ++ data64 ++ data65 ++
    data66 ++ data67 ++ data68

theorem allData_ok : allData.all checkNode = true := by
  simp only [allData, List.all_append, data0_ok, data1_ok, data2_ok, data3_ok, data4_ok,
    data5_ok, data6_ok, data7_ok, data8_ok, data9_ok, data10_ok, data11_ok, data12_ok,
    data13_ok, data14_ok, data15_ok, data16_ok, data17_ok, data18_ok, data19_ok, data20_ok,
    data21_ok, data22_ok, data23_ok, data24_ok, data25_ok, data26_ok, data27_ok, data28_ok,
    data29_ok, data30_ok, data31_ok, data32_ok, data33_ok, data34_ok, data35_ok, data36_ok,
    data37_ok, data38_ok, data39_ok, data40_ok, data41_ok, data42_ok, data43_ok, data44_ok,
    data45_ok, data46_ok, data47_ok, data48_ok, data49_ok, data50_ok, data51_ok, data52_ok,
    data53_ok, data54_ok, data55_ok, data56_ok, data57_ok, data58_ok, data59_ok, data60_ok,
    data61_ok, data62_ok, data63_ok, data64_ok, data65_ok, data66_ok, data67_ok, data68_ok,
    Bool.and_self]

/-- The search trees from the last letters `7, …, 14` are covered by the nodes. -/
theorem forest_ok : forest [7, 8, 9, 10, 11, 12, 13, 14] (allData.map Prod.fst) = true := by
  decide +kernel

/-- Every node satisfies its walk. -/
theorem allCov : AllCov (allData.map Prod.fst) := by
  intro l hl
  obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hl
  exact checkNode_sound (List.all_eq_true.1 allData_ok d hd)

/-- **Every admissible list of cells satisfies the calibration inequality.** -/
theorem bound_of_adm {F : List ℕ} (hA : Adm F) : Bound (F.map mrg) :=
  bound_of_forest allCov forest_ok hA

end PetrieCalibration
