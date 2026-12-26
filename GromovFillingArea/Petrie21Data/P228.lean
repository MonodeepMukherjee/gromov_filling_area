/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.Petrie21Walk

/-!
# Certificates of the Petrie-cube calibration, part 228

Each entry is a node of the search tree of `GromovFillingArea.Petrie21Walk`: the letters of the
merged word from the first one to the last one, which is the top of the tree. It comes with the
packed diagonals of the canonical words below it, in depth-first order; see
`Petrie21Psd.diag` for the format. -/

set_option Elab.async false

@[expose] public section

namespace Petrie21Calibration

/-- Nodes of part 228, piece 0, with their certificates. -/
def data228_0 : List (List ℕ × List ℕ) := [
  ([11, 10, 10, 10, 11, 11, 10, 11], []),
  ([11, 10, 10, 11, 11, 10, 11], []),
  ([9, 10, 11, 10, 11, 11, 10, 11], []),
  ([10, 10, 11, 10, 11, 11, 10, 11], [])]

theorem data228_0_ok : data228_0.all checkNode = true := by decide +kernel

/-- Nodes of part 228, piece 1, with their certificates. -/
def data228_1 : List (List ℕ × List ℕ) := [
  ([11, 10, 11, 10, 11, 11, 10, 11], []),
  ([11, 11, 10, 11, 11, 10, 11], []),
  ([8, 9, 10, 11, 11, 11, 10, 11], [])]

theorem data228_1_ok : data228_1.all checkNode = true := by decide +kernel

/-- Nodes of part 228, piece 2, with their certificates. -/
def data228_2 : List (List ℕ × List ℕ) := [
  ([9, 9, 10, 11, 11, 11, 10, 11], []),
  ([10, 9, 10, 11, 11, 11, 10, 11], []),
  ([9, 10, 10, 11, 11, 11, 10, 11], [])]

theorem data228_2_ok : data228_2.all checkNode = true := by decide +kernel

/-- Nodes of part 228, piece 3, with their certificates. -/
def data228_3 : List (List ℕ × List ℕ) := [
  ([10, 10, 10, 11, 11, 11, 10, 11], []),
  ([11, 10, 10, 11, 11, 11, 10, 11], []),
  ([11, 10, 11, 11, 11, 10, 11], []),
  ([9, 10, 11, 11, 11, 11, 10, 11], [])]

theorem data228_3_ok : data228_3.all checkNode = true := by decide +kernel

/-- Nodes of part 228, piece 4, with their certificates. -/
def data228_4 : List (List ℕ × List ℕ) := [
  ([10, 10, 11, 11, 11, 11, 10, 11], []),
  ([11, 10, 11, 11, 11, 11, 10, 11], []),
  ([11, 11, 11, 11, 11, 10, 11], []),
  ([5, 6, 7, 8, 8, 8, 8, 8, 8, 9, 10, 11, 11], [])]

theorem data228_4_ok : data228_4.all checkNode = true := by decide +kernel

/-- Nodes of part 228, piece 5, with their certificates. -/
def data228_5 : List (List ℕ × List ℕ) := [
  ([5, 6, 6, 7, 8, 8, 8, 8, 8, 8, 9, 10, 11, 11], []),
  ([6, 6, 6, 7, 8, 8, 8, 8, 8, 8, 9, 10, 11, 11], []),
  ([7, 6, 6, 7, 8, 8, 8, 8, 8, 8, 9, 10, 11, 11], []),
  ([6, 7, 6, 7, 8, 8, 8, 8, 8, 8, 9, 10, 11, 11], [])]

theorem data228_5_ok : data228_5.all checkNode = true := by decide +kernel

/-- Nodes of part 228, piece 6, with their certificates. -/
def data228_6 : List (List ℕ × List ℕ) := [
  ([7, 7, 6, 7, 8, 8, 8, 8, 8, 8, 9, 10, 11, 11], []),
  ([8, 7, 6, 7, 8, 8, 8, 8, 8, 8, 9, 10, 11, 11], []),
  ([5, 6, 7, 7, 8, 8, 8, 8, 8, 8, 9, 10, 11, 11], []),
  ([6, 6, 7, 7, 8, 8, 8, 8, 8, 8, 9, 10, 11, 11], [])]

theorem data228_6_ok : data228_6.all checkNode = true := by decide +kernel

/-- Nodes of part 228, piece 7, with their certificates. -/
def data228_7 : List (List ℕ × List ℕ) := [
  ([7, 6, 7, 7, 8, 8, 8, 8, 8, 8, 9, 10, 11, 11], []),
  ([6, 7, 7, 7, 8, 8, 8, 8, 8, 8, 9, 10, 11, 11], []),
  ([7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 9, 10, 11, 11], []),
  ([8, 7, 7, 7, 8, 8, 8, 8, 8, 8, 9, 10, 11, 11], [])]

theorem data228_7_ok : data228_7.all checkNode = true := by decide +kernel

/-- Nodes of part 228, piece 8, with their certificates. -/
def data228_8 : List (List ℕ × List ℕ) := [
  ([8, 7, 7, 8, 8, 8, 8, 8, 8, 9, 10, 11, 11], []),
  ([6, 7, 8, 7, 8, 8, 8, 8, 8, 8, 9, 10, 11, 11], []),
  ([7, 7, 8, 7, 8, 8, 8, 8, 8, 8, 9, 10, 11, 11], [])]

theorem data228_8_ok : data228_8.all checkNode = true := by decide +kernel

/-- Nodes of part 228, piece 9, with their certificates. -/
def data228_9 : List (List ℕ × List ℕ) := [
  ([8, 7, 8, 7, 8, 8, 8, 8, 8, 8, 9, 10, 11, 11], []),
  ([8, 8, 7, 8, 8, 8, 8, 8, 8, 9, 10, 11, 11], []),
  ([5, 6, 7, 8, 8, 8, 8, 8, 8, 8, 9, 10, 11, 11], []),
  ([6, 6, 7, 8, 8, 8, 8, 8, 8, 8, 9, 10, 11, 11], [])]

theorem data228_9_ok : data228_9.all checkNode = true := by decide +kernel

/-- Nodes of part 228, piece 10, with their certificates. -/
def data228_10 : List (List ℕ × List ℕ) := [
  ([7, 6, 7, 8, 8, 8, 8, 8, 8, 8, 9, 10, 11, 11], [])]

theorem data228_10_ok : data228_10.all checkNode = true := by decide +kernel

/-- Nodes of part 228 with their certificates. -/
def data228 : List (List ℕ × List ℕ) :=
  data228_0 ++ data228_1 ++ data228_2 ++ data228_3 ++ data228_4 ++ data228_5 ++
    data228_6 ++ data228_7 ++ data228_8 ++ data228_9 ++ data228_10

/-- Every node of part 228 passes its walk. -/
theorem data228_ok : data228.all checkNode = true := by
  simp only [data228, List.all_append, data228_0_ok, data228_1_ok, data228_2_ok,
    data228_3_ok, data228_4_ok, data228_5_ok, data228_6_ok, data228_7_ok, data228_8_ok,
    data228_9_ok, data228_10_ok,
    Bool.and_self]

end Petrie21Calibration
