/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.Petrie21Walk

/-!
# Certificates of the Petrie-cube calibration, part 71

Each entry is a node of the search tree of `GromovFillingArea.Petrie21Walk`: the letters of the
merged word from the first one to the last one, which is the top of the tree. It comes with the
packed diagonals of the canonical words below it, in depth-first order; see
`Petrie21Psd.diag` for the format. -/

set_option Elab.async false

@[expose] public section

namespace Petrie21Calibration

/-- Nodes of part 71, piece 0, with their certificates. -/
def data71_0 : List (List ℕ × List ℕ) := [
  ([8, 8, 9, 9, 10, 10, 10, 9, 10], []),
  ([9, 8, 9, 9, 10, 10, 10, 9, 10], []),
  ([9, 9, 9, 10, 10, 10, 9, 10], [])]

theorem data71_0_ok : data71_0.all checkNode = true := by decide +kernel

/-- Nodes of part 71, piece 1, with their certificates. -/
def data71_1 : List (List ℕ × List ℕ) := [
  ([10, 9, 9, 10, 10, 10, 9, 10], []),
  ([9, 10, 9, 10, 10, 10, 9, 10], [])]

theorem data71_1_ok : data71_1.all checkNode = true := by decide +kernel

/-- Nodes of part 71, piece 2, with their certificates. -/
def data71_2 : List (List ℕ × List ℕ) := [
  ([10, 10, 9, 10, 10, 10, 9, 10], []),
  ([8, 8, 9, 10, 10, 10, 10, 9, 10], []),
  ([9, 8, 9, 10, 10, 10, 10, 9, 10], [])]

theorem data71_2_ok : data71_2.all checkNode = true := by decide +kernel

/-- Nodes of part 71, piece 3, with their certificates. -/
def data71_3 : List (List ℕ × List ℕ) := [
  ([9, 9, 10, 10, 10, 10, 9, 10], []),
  ([10, 9, 10, 10, 10, 10, 9, 10], [])]

theorem data71_3_ok : data71_3.all checkNode = true := by decide +kernel

/-- Nodes of part 71, piece 4, with their certificates. -/
def data71_4 : List (List ℕ × List ℕ) := [
  ([9, 10, 10, 10, 10, 10, 9, 10], []),
  ([10, 10, 10, 10, 10, 10, 9, 10], [])]

theorem data71_4_ok : data71_4.all checkNode = true := by decide +kernel

/-- Nodes of part 71, piece 5, with their certificates. -/
def data71_5 : List (List ℕ × List ℕ) := [
  ([6, 6, 6, 7, 8, 8, 8, 8, 8, 8, 9, 10, 10], []),
  ([7, 6, 6, 7, 8, 8, 8, 8, 8, 8, 9, 10, 10], [])]

theorem data71_5_ok : data71_5.all checkNode = true := by decide +kernel

/-- Nodes of part 71, piece 6, with their certificates. -/
def data71_6 : List (List ℕ × List ℕ) := [
  ([6, 7, 6, 7, 8, 8, 8, 8, 8, 8, 9, 10, 10], []),
  ([7, 7, 6, 7, 8, 8, 8, 8, 8, 8, 9, 10, 10], [])]

theorem data71_6_ok : data71_6.all checkNode = true := by decide +kernel

/-- Nodes of part 71, piece 7, with their certificates. -/
def data71_7 : List (List ℕ × List ℕ) := [
  ([8, 7, 6, 7, 8, 8, 8, 8, 8, 8, 9, 10, 10], []),
  ([6, 6, 7, 7, 8, 8, 8, 8, 8, 8, 9, 10, 10], []),
  ([7, 6, 7, 7, 8, 8, 8, 8, 8, 8, 9, 10, 10], [])]

theorem data71_7_ok : data71_7.all checkNode = true := by decide +kernel

/-- Nodes of part 71, piece 8, with their certificates. -/
def data71_8 : List (List ℕ × List ℕ) := [
  ([6, 7, 7, 7, 8, 8, 8, 8, 8, 8, 9, 10, 10], []),
  ([7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 9, 10, 10], [])]

theorem data71_8_ok : data71_8.all checkNode = true := by decide +kernel

/-- Nodes of part 71, piece 9, with their certificates. -/
def data71_9 : List (List ℕ × List ℕ) := [
  ([8, 7, 7, 7, 8, 8, 8, 8, 8, 8, 9, 10, 10], []),
  ([7, 8, 7, 7, 8, 8, 8, 8, 8, 8, 9, 10, 10], [])]

theorem data71_9_ok : data71_9.all checkNode = true := by decide +kernel

/-- Nodes of part 71 with their certificates. -/
def data71 : List (List ℕ × List ℕ) :=
  data71_0 ++ data71_1 ++ data71_2 ++ data71_3 ++ data71_4 ++ data71_5 ++ data71_6 ++
    data71_7 ++ data71_8 ++ data71_9

/-- Every node of part 71 passes its walk. -/
theorem data71_ok : data71.all checkNode = true := by
  simp only [data71, List.all_append, data71_0_ok, data71_1_ok, data71_2_ok, data71_3_ok,
    data71_4_ok, data71_5_ok, data71_6_ok, data71_7_ok, data71_8_ok, data71_9_ok,
    Bool.and_self]

end Petrie21Calibration
