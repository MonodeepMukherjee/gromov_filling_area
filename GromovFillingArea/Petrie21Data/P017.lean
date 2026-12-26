/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.Petrie21Walk

/-!
# Certificates of the Petrie-cube calibration, part 17

Each entry is a node of the search tree of `GromovFillingArea.Petrie21Walk`: the letters of the
merged word from the first one to the last one, which is the top of the tree. It comes with the
packed diagonals of the canonical words below it, in depth-first order; see
`Petrie21Psd.diag` for the format. -/

set_option Elab.async false

@[expose] public section

namespace Petrie21Calibration

/-- Nodes of part 17, piece 0, with their certificates. -/
def data17_0 : List (List ℕ × List ℕ) := [
  ([8, 8, 7, 7, 7, 8, 8, 8, 8, 8, 8, 9, 10], []),
  ([6, 7, 8, 7, 7, 8, 8, 8, 8, 8, 8, 9, 10], []),
  ([7, 7, 8, 7, 7, 8, 8, 8, 8, 8, 8, 9, 10], [])]

theorem data17_0_ok : data17_0.all checkNode = true := by decide +kernel

/-- Nodes of part 17, piece 1, with their certificates. -/
def data17_1 : List (List ℕ × List ℕ) := [
  ([8, 7, 8, 7, 7, 8, 8, 8, 8, 8, 8, 9, 10], []),
  ([7, 8, 8, 7, 7, 8, 8, 8, 8, 8, 8, 9, 10], [])]

theorem data17_1_ok : data17_1.all checkNode = true := by decide +kernel

/-- Nodes of part 17, piece 2, with their certificates. -/
def data17_2 : List (List ℕ × List ℕ) := [
  ([8, 8, 8, 7, 7, 8, 8, 8, 8, 8, 8, 9, 10], []),
  ([6, 6, 7, 8, 7, 8, 8, 8, 8, 8, 8, 9, 10], []),
  ([7, 6, 7, 8, 7, 8, 8, 8, 8, 8, 8, 9, 10], [])]

theorem data17_2_ok : data17_2.all checkNode = true := by decide +kernel

/-- Nodes of part 17, piece 3, with their certificates. -/
def data17_3 : List (List ℕ × List ℕ) := [
  ([6, 7, 7, 8, 7, 8, 8, 8, 8, 8, 8, 9, 10], []),
  ([7, 7, 7, 8, 7, 8, 8, 8, 8, 8, 8, 9, 10], [])]

theorem data17_3_ok : data17_3.all checkNode = true := by decide +kernel

/-- Nodes of part 17, piece 4, with their certificates. -/
def data17_4 : List (List ℕ × List ℕ) := [
  ([8, 7, 7, 8, 7, 8, 8, 8, 8, 8, 8, 9, 10], []),
  ([7, 8, 7, 8, 7, 8, 8, 8, 8, 8, 8, 9, 10], [])]

theorem data17_4_ok : data17_4.all checkNode = true := by decide +kernel

/-- Nodes of part 17, piece 5, with their certificates. -/
def data17_5 : List (List ℕ × List ℕ) := [
  ([8, 8, 7, 8, 7, 8, 8, 8, 8, 8, 8, 9, 10], []),
  ([6, 7, 8, 8, 7, 8, 8, 8, 8, 8, 8, 9, 10], []),
  ([7, 7, 8, 8, 7, 8, 8, 8, 8, 8, 8, 9, 10], [])]

theorem data17_5_ok : data17_5.all checkNode = true := by decide +kernel

/-- Nodes of part 17, piece 6, with their certificates. -/
def data17_6 : List (List ℕ × List ℕ) := [
  ([8, 7, 8, 8, 7, 8, 8, 8, 8, 8, 8, 9, 10], []),
  ([7, 8, 8, 8, 7, 8, 8, 8, 8, 8, 8, 9, 10], [])]

theorem data17_6_ok : data17_6.all checkNode = true := by decide +kernel

/-- Nodes of part 17, piece 7, with their certificates. -/
def data17_7 : List (List ℕ × List ℕ) := [
  ([8, 8, 8, 8, 7, 8, 8, 8, 8, 8, 8, 9, 10], []),
  ([6, 6, 6, 7, 8, 8, 8, 8, 8, 8, 8, 9, 10], []),
  ([7, 6, 6, 7, 8, 8, 8, 8, 8, 8, 8, 9, 10], [])]

theorem data17_7_ok : data17_7.all checkNode = true := by decide +kernel

/-- Nodes of part 17, piece 8, with their certificates. -/
def data17_8 : List (List ℕ × List ℕ) := [
  ([6, 7, 6, 7, 8, 8, 8, 8, 8, 8, 8, 9, 10], []),
  ([7, 7, 6, 7, 8, 8, 8, 8, 8, 8, 8, 9, 10], [])]

theorem data17_8_ok : data17_8.all checkNode = true := by decide +kernel

/-- Nodes of part 17, piece 9, with their certificates. -/
def data17_9 : List (List ℕ × List ℕ) := [
  ([8, 7, 6, 7, 8, 8, 8, 8, 8, 8, 8, 9, 10], [])]

theorem data17_9_ok : data17_9.all checkNode = true := by decide +kernel

/-- Nodes of part 17 with their certificates. -/
def data17 : List (List ℕ × List ℕ) :=
  data17_0 ++ data17_1 ++ data17_2 ++ data17_3 ++ data17_4 ++ data17_5 ++ data17_6 ++
    data17_7 ++ data17_8 ++ data17_9

/-- Every node of part 17 passes its walk. -/
theorem data17_ok : data17.all checkNode = true := by
  simp only [data17, List.all_append, data17_0_ok, data17_1_ok, data17_2_ok, data17_3_ok,
    data17_4_ok, data17_5_ok, data17_6_ok, data17_7_ok, data17_8_ok, data17_9_ok,
    Bool.and_self]

end Petrie21Calibration
