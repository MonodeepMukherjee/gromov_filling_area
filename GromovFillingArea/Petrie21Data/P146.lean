/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.Petrie21Walk

/-!
# Certificates of the Petrie-cube calibration, part 146

Each entry is a node of the search tree of `GromovFillingArea.Petrie21Walk`: the letters of the
merged word from the first one to the last one, which is the top of the tree. It comes with the
packed diagonals of the canonical words below it, in depth-first order; see
`Petrie21Psd.diag` for the format. -/

set_option Elab.async false

@[expose] public section

namespace Petrie21Calibration

/-- Nodes of part 146, piece 0, with their certificates. -/
def data146_0 : List (List ℕ × List ℕ) := [
  ([6, 6, 7, 7, 7, 8, 8, 8, 8, 8, 8, 9, 10, 11], []),
  ([7, 6, 7, 7, 7, 8, 8, 8, 8, 8, 8, 9, 10, 11], []),
  ([6, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 9, 10, 11], []),
  ([7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 9, 10, 11], [])]

theorem data146_0_ok : data146_0.all checkNode = true := by decide +kernel

/-- Nodes of part 146, piece 1, with their certificates. -/
def data146_1 : List (List ℕ × List ℕ) := [
  ([8, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 9, 10, 11], []),
  ([8, 7, 7, 7, 8, 8, 8, 8, 8, 8, 9, 10, 11], []),
  ([6, 7, 8, 7, 7, 8, 8, 8, 8, 8, 8, 9, 10, 11], [])]

theorem data146_1_ok : data146_1.all checkNode = true := by decide +kernel

/-- Nodes of part 146, piece 2, with their certificates. -/
def data146_2 : List (List ℕ × List ℕ) := [
  ([7, 7, 8, 7, 7, 8, 8, 8, 8, 8, 8, 9, 10, 11], []),
  ([8, 7, 8, 7, 7, 8, 8, 8, 8, 8, 8, 9, 10, 11], []),
  ([8, 8, 7, 7, 8, 8, 8, 8, 8, 8, 9, 10, 11], [])]

theorem data146_2_ok : data146_2.all checkNode = true := by decide +kernel

/-- Nodes of part 146, piece 3, with their certificates. -/
def data146_3 : List (List ℕ × List ℕ) := [
  ([5, 6, 7, 8, 7, 8, 8, 8, 8, 8, 8, 9, 10, 11], []),
  ([6, 6, 7, 8, 7, 8, 8, 8, 8, 8, 8, 9, 10, 11], []),
  ([7, 6, 7, 8, 7, 8, 8, 8, 8, 8, 8, 9, 10, 11], []),
  ([6, 7, 7, 8, 7, 8, 8, 8, 8, 8, 8, 9, 10, 11], [])]

theorem data146_3_ok : data146_3.all checkNode = true := by decide +kernel

/-- Nodes of part 146, piece 4, with their certificates. -/
def data146_4 : List (List ℕ × List ℕ) := [
  ([7, 7, 7, 8, 7, 8, 8, 8, 8, 8, 8, 9, 10, 11], []),
  ([8, 7, 7, 8, 7, 8, 8, 8, 8, 8, 8, 9, 10, 11], []),
  ([8, 7, 8, 7, 8, 8, 8, 8, 8, 8, 9, 10, 11], [])]

theorem data146_4_ok : data146_4.all checkNode = true := by decide +kernel

/-- Nodes of part 146, piece 5, with their certificates. -/
def data146_5 : List (List ℕ × List ℕ) := [
  ([6, 7, 8, 8, 7, 8, 8, 8, 8, 8, 8, 9, 10, 11], []),
  ([7, 7, 8, 8, 7, 8, 8, 8, 8, 8, 8, 9, 10, 11], []),
  ([8, 7, 8, 8, 7, 8, 8, 8, 8, 8, 8, 9, 10, 11], []),
  ([8, 8, 8, 7, 8, 8, 8, 8, 8, 8, 9, 10, 11], [])]

theorem data146_5_ok : data146_5.all checkNode = true := by decide +kernel

/-- Nodes of part 146, piece 6, with their certificates. -/
def data146_6 : List (List ℕ × List ℕ) := [
  ([5, 6, 7, 8, 8, 8, 8, 8, 8, 8, 9, 10, 11], []),
  ([5, 6, 6, 7, 8, 8, 8, 8, 8, 8, 8, 9, 10, 11], []),
  ([6, 6, 6, 7, 8, 8, 8, 8, 8, 8, 8, 9, 10, 11], [])]

theorem data146_6_ok : data146_6.all checkNode = true := by decide +kernel

/-- Nodes of part 146, piece 7, with their certificates. -/
def data146_7 : List (List ℕ × List ℕ) := [
  ([7, 6, 6, 7, 8, 8, 8, 8, 8, 8, 8, 9, 10, 11], []),
  ([6, 7, 6, 7, 8, 8, 8, 8, 8, 8, 8, 9, 10, 11], []),
  ([7, 7, 6, 7, 8, 8, 8, 8, 8, 8, 8, 9, 10, 11], []),
  ([8, 7, 6, 7, 8, 8, 8, 8, 8, 8, 8, 9, 10, 11], [])]

theorem data146_7_ok : data146_7.all checkNode = true := by decide +kernel

/-- Nodes of part 146, piece 8, with their certificates. -/
def data146_8 : List (List ℕ × List ℕ) := [
  ([5, 6, 7, 7, 8, 8, 8, 8, 8, 8, 8, 9, 10, 11], []),
  ([6, 6, 7, 7, 8, 8, 8, 8, 8, 8, 8, 9, 10, 11], []),
  ([7, 6, 7, 7, 8, 8, 8, 8, 8, 8, 8, 9, 10, 11], []),
  ([6, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 9, 10, 11], [])]

theorem data146_8_ok : data146_8.all checkNode = true := by decide +kernel

/-- Nodes of part 146, piece 9, with their certificates. -/
def data146_9 : List (List ℕ × List ℕ) := [
  ([7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 9, 10, 11], []),
  ([8, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 9, 10, 11], []),
  ([8, 7, 7, 8, 8, 8, 8, 8, 8, 8, 9, 10, 11], [])]

theorem data146_9_ok : data146_9.all checkNode = true := by decide +kernel

/-- Nodes of part 146, piece 10, with their certificates. -/
def data146_10 : List (List ℕ × List ℕ) := [
  ([6, 7, 8, 7, 8, 8, 8, 8, 8, 8, 8, 9, 10, 11], []),
  ([7, 7, 8, 7, 8, 8, 8, 8, 8, 8, 8, 9, 10, 11], [])]

theorem data146_10_ok : data146_10.all checkNode = true := by decide +kernel

/-- Nodes of part 146 with their certificates. -/
def data146 : List (List ℕ × List ℕ) :=
  data146_0 ++ data146_1 ++ data146_2 ++ data146_3 ++ data146_4 ++ data146_5 ++
    data146_6 ++ data146_7 ++ data146_8 ++ data146_9 ++ data146_10

/-- Every node of part 146 passes its walk. -/
theorem data146_ok : data146.all checkNode = true := by
  simp only [data146, List.all_append, data146_0_ok, data146_1_ok, data146_2_ok,
    data146_3_ok, data146_4_ok, data146_5_ok, data146_6_ok, data146_7_ok, data146_8_ok,
    data146_9_ok, data146_10_ok,
    Bool.and_self]

end Petrie21Calibration
