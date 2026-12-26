/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.Petrie21Walk

/-!
# Certificates of the Petrie-cube calibration, part 57

Each entry is a node of the search tree of `GromovFillingArea.Petrie21Walk`: the letters of the
merged word from the first one to the last one, which is the top of the tree. It comes with the
packed diagonals of the canonical words below it, in depth-first order; see
`Petrie21Psd.diag` for the format. -/

set_option Elab.async false

@[expose] public section

namespace Petrie21Calibration

/-- Nodes of part 57, piece 0, with their certificates. -/
def data57_0 : List (List ℕ × List ℕ) := [
  ([10, 9, 10, 9, 9, 10, 9, 9, 10], []),
  ([10, 10, 9, 9, 10, 9, 9, 10], []),
  ([8, 8, 9, 10, 9, 10, 9, 9, 10], [])]

theorem data57_0_ok : data57_0.all checkNode = true := by decide +kernel

/-- Nodes of part 57, piece 1, with their certificates. -/
def data57_1 : List (List ℕ × List ℕ) := [
  ([9, 8, 9, 10, 9, 10, 9, 9, 10], []),
  ([9, 9, 10, 9, 10, 9, 9, 10], []),
  ([10, 9, 10, 9, 10, 9, 9, 10], [])]

theorem data57_1_ok : data57_1.all checkNode = true := by decide +kernel

/-- Nodes of part 57, piece 2, with their certificates. -/
def data57_2 : List (List ℕ × List ℕ) := [
  ([9, 10, 10, 9, 10, 9, 9, 10], []),
  ([10, 10, 10, 9, 10, 9, 9, 10], [])]

theorem data57_2_ok : data57_2.all checkNode = true := by decide +kernel

/-- Nodes of part 57, piece 3, with their certificates. -/
def data57_3 : List (List ℕ × List ℕ) := [
  ([7, 8, 8, 8, 8, 8, 8, 9, 10, 10, 9, 9, 10], []),
  ([8, 8, 8, 8, 8, 8, 8, 9, 10, 10, 9, 9, 10], [])]

theorem data57_3_ok : data57_3.all checkNode = true := by decide +kernel

/-- Nodes of part 57, piece 4, with their certificates. -/
def data57_4 : List (List ℕ × List ℕ) := [
  ([9, 8, 8, 8, 8, 8, 8, 9, 10, 10, 9, 9, 10], []),
  ([9, 8, 8, 8, 8, 8, 9, 10, 10, 9, 9, 10], []),
  ([9, 8, 8, 8, 8, 9, 10, 10, 9, 9, 10], []),
  ([9, 8, 8, 8, 9, 10, 10, 9, 9, 10], []),
  ([9, 8, 8, 9, 10, 10, 9, 9, 10], []),
  ([9, 8, 9, 10, 10, 9, 9, 10], [])]

theorem data57_4_ok : data57_4.all checkNode = true := by decide +kernel

/-- Nodes of part 57, piece 5, with their certificates. -/
def data57_5 : List (List ℕ × List ℕ) := [
  ([8, 8, 9, 9, 10, 10, 9, 9, 10], []),
  ([9, 8, 9, 9, 10, 10, 9, 9, 10], []),
  ([9, 9, 9, 10, 10, 9, 9, 10], [])]

theorem data57_5_ok : data57_5.all checkNode = true := by decide +kernel

/-- Nodes of part 57, piece 6, with their certificates. -/
def data57_6 : List (List ℕ × List ℕ) := [
  ([10, 9, 9, 10, 10, 9, 9, 10], []),
  ([9, 10, 9, 10, 10, 9, 9, 10], [])]

theorem data57_6_ok : data57_6.all checkNode = true := by decide +kernel

/-- Nodes of part 57, piece 7, with their certificates. -/
def data57_7 : List (List ℕ × List ℕ) := [
  ([10, 10, 9, 10, 10, 9, 9, 10], []),
  ([8, 8, 9, 10, 10, 10, 9, 9, 10], []),
  ([9, 8, 9, 10, 10, 10, 9, 9, 10], [])]

theorem data57_7_ok : data57_7.all checkNode = true := by decide +kernel

/-- Nodes of part 57, piece 8, with their certificates. -/
def data57_8 : List (List ℕ × List ℕ) := [
  ([9, 9, 10, 10, 10, 9, 9, 10], []),
  ([10, 9, 10, 10, 10, 9, 9, 10], [])]

theorem data57_8_ok : data57_8.all checkNode = true := by decide +kernel

/-- Nodes of part 57, piece 9, with their certificates. -/
def data57_9 : List (List ℕ × List ℕ) := [
  ([9, 10, 10, 10, 10, 9, 9, 10], []),
  ([10, 10, 10, 10, 10, 9, 9, 10], [])]

theorem data57_9_ok : data57_9.all checkNode = true := by decide +kernel

/-- Nodes of part 57, piece 10, with their certificates. -/
def data57_10 : List (List ℕ × List ℕ) := [
  ([6, 6, 7, 8, 8, 8, 8, 8, 8, 9, 10, 9, 10], [])]

theorem data57_10_ok : data57_10.all checkNode = true := by decide +kernel

/-- Nodes of part 57 with their certificates. -/
def data57 : List (List ℕ × List ℕ) :=
  data57_0 ++ data57_1 ++ data57_2 ++ data57_3 ++ data57_4 ++ data57_5 ++ data57_6 ++
    data57_7 ++ data57_8 ++ data57_9 ++ data57_10

/-- Every node of part 57 passes its walk. -/
theorem data57_ok : data57.all checkNode = true := by
  simp only [data57, List.all_append, data57_0_ok, data57_1_ok, data57_2_ok, data57_3_ok,
    data57_4_ok, data57_5_ok, data57_6_ok, data57_7_ok, data57_8_ok, data57_9_ok,
    data57_10_ok,
    Bool.and_self]

end Petrie21Calibration
