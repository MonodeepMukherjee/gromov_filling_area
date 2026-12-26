/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.Petrie21Walk

/-!
# Certificates of the Petrie-cube calibration, part 70

Each entry is a node of the search tree of `GromovFillingArea.Petrie21Walk`: the letters of the
merged word from the first one to the last one, which is the top of the tree. It comes with the
packed diagonals of the canonical words below it, in depth-first order; see
`Petrie21Psd.diag` for the format. -/

set_option Elab.async false

@[expose] public section

namespace Petrie21Calibration

/-- Nodes of part 70, piece 0, with their certificates. -/
def data70_0 : List (List ℕ × List ℕ) := [
  ([8, 8, 9, 8, 9, 10, 10, 9, 10], []),
  ([9, 8, 9, 8, 9, 10, 10, 9, 10], []),
  ([9, 9, 8, 9, 10, 10, 9, 10], [])]

theorem data70_0_ok : data70_0.all checkNode = true := by decide +kernel

/-- Nodes of part 70, piece 1, with their certificates. -/
def data70_1 : List (List ℕ × List ℕ) := [
  ([10, 9, 8, 9, 10, 10, 9, 10], []),
  ([7, 8, 8, 8, 8, 8, 8, 9, 9, 10, 10, 9, 10], [])]

theorem data70_1_ok : data70_1.all checkNode = true := by decide +kernel

/-- Nodes of part 70, piece 2, with their certificates. -/
def data70_2 : List (List ℕ × List ℕ) := [
  ([8, 8, 8, 8, 8, 8, 8, 9, 9, 10, 10, 9, 10], []),
  ([9, 8, 8, 8, 8, 8, 8, 9, 9, 10, 10, 9, 10], []),
  ([9, 8, 8, 8, 8, 8, 9, 9, 10, 10, 9, 10], []),
  ([9, 8, 8, 8, 8, 9, 9, 10, 10, 9, 10], []),
  ([9, 8, 8, 8, 9, 9, 10, 10, 9, 10], []),
  ([9, 8, 8, 9, 9, 10, 10, 9, 10], []),
  ([9, 8, 9, 9, 10, 10, 9, 10], [])]

theorem data70_2_ok : data70_2.all checkNode = true := by decide +kernel

/-- Nodes of part 70, piece 3, with their certificates. -/
def data70_3 : List (List ℕ × List ℕ) := [
  ([8, 8, 9, 9, 9, 10, 10, 9, 10], []),
  ([9, 8, 9, 9, 9, 10, 10, 9, 10], []),
  ([9, 9, 9, 9, 10, 10, 9, 10], [])]

theorem data70_3_ok : data70_3.all checkNode = true := by decide +kernel

/-- Nodes of part 70, piece 4, with their certificates. -/
def data70_4 : List (List ℕ × List ℕ) := [
  ([10, 9, 9, 9, 10, 10, 9, 10], []),
  ([9, 10, 9, 9, 10, 10, 9, 10], [])]

theorem data70_4_ok : data70_4.all checkNode = true := by decide +kernel

/-- Nodes of part 70, piece 5, with their certificates. -/
def data70_5 : List (List ℕ × List ℕ) := [
  ([10, 10, 9, 9, 10, 10, 9, 10], []),
  ([8, 8, 9, 10, 9, 10, 10, 9, 10], []),
  ([9, 8, 9, 10, 9, 10, 10, 9, 10], [])]

theorem data70_5_ok : data70_5.all checkNode = true := by decide +kernel

/-- Nodes of part 70, piece 6, with their certificates. -/
def data70_6 : List (List ℕ × List ℕ) := [
  ([9, 9, 10, 9, 10, 10, 9, 10], []),
  ([10, 9, 10, 9, 10, 10, 9, 10], [])]

theorem data70_6_ok : data70_6.all checkNode = true := by decide +kernel

/-- Nodes of part 70, piece 7, with their certificates. -/
def data70_7 : List (List ℕ × List ℕ) := [
  ([9, 10, 10, 9, 10, 10, 9, 10], []),
  ([10, 10, 10, 9, 10, 10, 9, 10], [])]

theorem data70_7_ok : data70_7.all checkNode = true := by decide +kernel

/-- Nodes of part 70, piece 8, with their certificates. -/
def data70_8 : List (List ℕ × List ℕ) := [
  ([7, 8, 8, 8, 8, 8, 8, 9, 10, 10, 10, 9, 10], []),
  ([8, 8, 8, 8, 8, 8, 8, 9, 10, 10, 10, 9, 10], [])]

theorem data70_8_ok : data70_8.all checkNode = true := by decide +kernel

/-- Nodes of part 70, piece 9, with their certificates. -/
def data70_9 : List (List ℕ × List ℕ) := [
  ([9, 8, 8, 8, 8, 8, 8, 9, 10, 10, 10, 9, 10], []),
  ([9, 8, 8, 8, 8, 8, 9, 10, 10, 10, 9, 10], []),
  ([9, 8, 8, 8, 8, 9, 10, 10, 10, 9, 10], []),
  ([9, 8, 8, 8, 9, 10, 10, 10, 9, 10], []),
  ([9, 8, 8, 9, 10, 10, 10, 9, 10], []),
  ([9, 8, 9, 10, 10, 10, 9, 10], [])]

theorem data70_9_ok : data70_9.all checkNode = true := by decide +kernel

/-- Nodes of part 70 with their certificates. -/
def data70 : List (List ℕ × List ℕ) :=
  data70_0 ++ data70_1 ++ data70_2 ++ data70_3 ++ data70_4 ++ data70_5 ++ data70_6 ++
    data70_7 ++ data70_8 ++ data70_9

/-- Every node of part 70 passes its walk. -/
theorem data70_ok : data70.all checkNode = true := by
  simp only [data70, List.all_append, data70_0_ok, data70_1_ok, data70_2_ok, data70_3_ok,
    data70_4_ok, data70_5_ok, data70_6_ok, data70_7_ok, data70_8_ok, data70_9_ok,
    Bool.and_self]

end Petrie21Calibration
