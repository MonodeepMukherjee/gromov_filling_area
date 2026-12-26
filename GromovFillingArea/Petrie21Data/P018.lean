/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.Petrie21Walk

/-!
# Certificates of the Petrie-cube calibration, part 18

Each entry is a node of the search tree of `GromovFillingArea.Petrie21Walk`: the letters of the
merged word from the first one to the last one, which is the top of the tree. It comes with the
packed diagonals of the canonical words below it, in depth-first order; see
`Petrie21Psd.diag` for the format. -/

set_option Elab.async false

@[expose] public section

namespace Petrie21Calibration

/-- Nodes of part 18, piece 0, with their certificates. -/
def data18_0 : List (List ℕ × List ℕ) := [
  ([6, 6, 7, 7, 8, 8, 8, 8, 8, 8, 8, 9, 10], []),
  ([7, 6, 7, 7, 8, 8, 8, 8, 8, 8, 8, 9, 10], [])]

theorem data18_0_ok : data18_0.all checkNode = true := by decide +kernel

/-- Nodes of part 18, piece 1, with their certificates. -/
def data18_1 : List (List ℕ × List ℕ) := [
  ([6, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 9, 10], []),
  ([7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 9, 10], [])]

theorem data18_1_ok : data18_1.all checkNode = true := by decide +kernel

/-- Nodes of part 18, piece 2, with their certificates. -/
def data18_2 : List (List ℕ × List ℕ) := [
  ([8, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 9, 10], []),
  ([7, 8, 7, 7, 8, 8, 8, 8, 8, 8, 8, 9, 10], [])]

theorem data18_2_ok : data18_2.all checkNode = true := by decide +kernel

/-- Nodes of part 18, piece 3, with their certificates. -/
def data18_3 : List (List ℕ × List ℕ) := [
  ([8, 8, 7, 7, 8, 8, 8, 8, 8, 8, 8, 9, 10], []),
  ([6, 7, 8, 7, 8, 8, 8, 8, 8, 8, 8, 9, 10], []),
  ([7, 7, 8, 7, 8, 8, 8, 8, 8, 8, 8, 9, 10], [])]

theorem data18_3_ok : data18_3.all checkNode = true := by decide +kernel

/-- Nodes of part 18, piece 4, with their certificates. -/
def data18_4 : List (List ℕ × List ℕ) := [
  ([8, 7, 8, 7, 8, 8, 8, 8, 8, 8, 8, 9, 10], []),
  ([7, 8, 8, 7, 8, 8, 8, 8, 8, 8, 8, 9, 10], [])]

theorem data18_4_ok : data18_4.all checkNode = true := by decide +kernel

/-- Nodes of part 18, piece 5, with their certificates. -/
def data18_5 : List (List ℕ × List ℕ) := [
  ([8, 8, 8, 7, 8, 8, 8, 8, 8, 8, 8, 9, 10], []),
  ([6, 6, 7, 8, 8, 8, 8, 8, 8, 8, 8, 9, 10], []),
  ([7, 6, 7, 8, 8, 8, 8, 8, 8, 8, 8, 9, 10], [])]

theorem data18_5_ok : data18_5.all checkNode = true := by decide +kernel

/-- Nodes of part 18, piece 6, with their certificates. -/
def data18_6 : List (List ℕ × List ℕ) := [
  ([6, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 9, 10], []),
  ([7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 9, 10], [])]

theorem data18_6_ok : data18_6.all checkNode = true := by decide +kernel

/-- Nodes of part 18, piece 7, with their certificates. -/
def data18_7 : List (List ℕ × List ℕ) := [
  ([8, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 9, 10], []),
  ([7, 8, 7, 8, 8, 8, 8, 8, 8, 8, 8, 9, 10], [])]

theorem data18_7_ok : data18_7.all checkNode = true := by decide +kernel

/-- Nodes of part 18, piece 8, with their certificates. -/
def data18_8 : List (List ℕ × List ℕ) := [
  ([8, 8, 7, 8, 8, 8, 8, 8, 8, 8, 8, 9, 10], []),
  ([6, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 9, 10], []),
  ([7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 9, 10], [])]

theorem data18_8_ok : data18_8.all checkNode = true := by decide +kernel

/-- Nodes of part 18, piece 9, with their certificates. -/
def data18_9 : List (List ℕ × List ℕ) := [
  ([8, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 9, 10], []),
  ([7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 9, 10], [])]

theorem data18_9_ok : data18_9.all checkNode = true := by decide +kernel

/-- Nodes of part 18 with their certificates. -/
def data18 : List (List ℕ × List ℕ) :=
  data18_0 ++ data18_1 ++ data18_2 ++ data18_3 ++ data18_4 ++ data18_5 ++ data18_6 ++
    data18_7 ++ data18_8 ++ data18_9

/-- Every node of part 18 passes its walk. -/
theorem data18_ok : data18.all checkNode = true := by
  simp only [data18, List.all_append, data18_0_ok, data18_1_ok, data18_2_ok, data18_3_ok,
    data18_4_ok, data18_5_ok, data18_6_ok, data18_7_ok, data18_8_ok, data18_9_ok,
    Bool.and_self]

end Petrie21Calibration
