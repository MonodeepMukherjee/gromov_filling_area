/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.Petrie21Walk

/-!
# Certificates of the Petrie-cube calibration, part 0

Each entry is a node of the search tree of `GromovFillingArea.Petrie21Walk`: the letters of the
merged word from the first one to the last one, which is the top of the tree. It comes with the
packed diagonals of the canonical words below it, in depth-first order; see
`Petrie21Psd.diag` for the format. -/

set_option Elab.async false

@[expose] public section

namespace Petrie21Calibration

/-- Nodes of part 0, piece 0, with their certificates. -/
def data0_0 : List (List ℕ × List ℕ) := [
  ([8], [
  0x59882cc416628b31459882cc416620b310598a2cc416620b31059882cc516628b31059882cc416628b3145989]),
  ([7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 9], []),
  ([8, 7, 7, 7, 8, 8, 8, 8, 8, 8, 9], [])]

theorem data0_0_ok : data0_0.all checkNode = true := by decide +kernel

/-- Nodes of part 0, piece 1, with their certificates. -/
def data0_1 : List (List ℕ × List ℕ) := [
  ([7, 8, 7, 7, 8, 8, 8, 8, 8, 8, 9], []),
  ([8, 8, 7, 7, 8, 8, 8, 8, 8, 8, 9], [])]

theorem data0_1_ok : data0_1.all checkNode = true := by decide +kernel

/-- Nodes of part 0, piece 2, with their certificates. -/
def data0_2 : List (List ℕ × List ℕ) := [
  ([7, 7, 8, 7, 8, 8, 8, 8, 8, 8, 9], []),
  ([8, 7, 8, 7, 8, 8, 8, 8, 8, 8, 9], [])]

theorem data0_2_ok : data0_2.all checkNode = true := by decide +kernel

/-- Nodes of part 0, piece 3, with their certificates. -/
def data0_3 : List (List ℕ × List ℕ) := [
  ([7, 8, 8, 7, 8, 8, 8, 8, 8, 8, 9], []),
  ([8, 8, 8, 7, 8, 8, 8, 8, 8, 8, 9], [
      0x1762e05a8a714e2d45c0bb1702d4538a716a2e05d8b816a29c538b5170])]

theorem data0_3_ok : data0_3.all checkNode = true := by decide +kernel

/-- Nodes of part 0, piece 4, with their certificates. -/
def data0_4 : List (List ℕ × List ℕ) := [
  ([7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 9], []),
  ([8, 7, 7, 8, 8, 8, 8, 8, 8, 8, 9], [])]

theorem data0_4_ok : data0_4.all checkNode = true := by decide +kernel

/-- Nodes of part 0, piece 5, with their certificates. -/
def data0_5 : List (List ℕ × List ℕ) := [
  ([7, 8, 7, 8, 8, 8, 8, 8, 8, 8, 9], []),
  ([8, 8, 7, 8, 8, 8, 8, 8, 8, 8, 9], [])]

theorem data0_5_ok : data0_5.all checkNode = true := by decide +kernel

/-- Nodes of part 0, piece 6, with their certificates. -/
def data0_6 : List (List ℕ × List ℕ) := [
  ([7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 9], []),
  ([8, 7, 8, 8, 8, 8, 8, 8, 8, 8, 9], [])]

theorem data0_6_ok : data0_6.all checkNode = true := by decide +kernel

/-- Nodes of part 0, piece 7, with their certificates. -/
def data0_7 : List (List ℕ × List ℕ) := [
  ([7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 9], []),
  ([8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 9], [
  0x588a2cee16870b3ec5b122d0017210bcb4583e2c6a143a0a1d058d42c1f17968b9085a002d89167d8b43859dd,
      0x16c2c0590a314c2cc5b8c716e2cc530a31642c05b0ba16a2d85b0b5174,
  0x56aa2c9b14658a2e05a642c53186e0c37058a62d32145c0a32c59362b5517ac0ba285a742e3e169d0ba285eb1,
      0x15828c518b21662f8600be1662c8518a31582c45e8b916e2dc5c8bd162,
  0x4f9828ae16570b12060182ea417520c03058902cae145709f3059382c6b17a78bbd45a942ef517a78b1ac5939])]

theorem data0_7_ok : data0_7.all checkNode = true := by decide +kernel

/-- Nodes of part 0, piece 8, with their certificates. -/
def data0_8 : List (List ℕ × List ℕ) := [
  ([9, 8, 8, 8, 8, 8, 8, 8, 8, 8, 9], [
      0x1302cc590bd1782d45e0bd1642cc4c0a31662c4600bb176300588b3146]),
  ([9, 8, 8, 8, 8, 8, 8, 8, 8, 9], [
  0x57a62c3e17b20b9ac5b942dca17358bd90587c2bd3145b8a30459202cca17c90c0005f242cca16480a304516f]),
  ([9, 8, 8, 8, 8, 8, 8, 8, 9], [
  0x56d22f5617440b4e45c7a2d3917440bd5856d22c9914648a2d85a5e2c50186c8c36458a02d2f145b0a3245933]),
  ([9, 8, 8, 8, 8, 8, 8, 9], [
  0x5db22e7916a18b6885b442d43173c8bb6458362ca0145a0a53059622d9418d60b6505962294c145a0b2805837,
      0x1802dc5a0a614c2d05b8c516e2d0530a61682dc600b6168298530b416c]),
  ([8, 9, 8, 8, 8, 8, 8, 9], [
  0x5c402d4016d40b3f05b502d4017100bd6058522c8914a20a34c5bfa2e6c17360b7f451a6294416448b0a45eb1,
      0x17a2c85a8a314c2d05a8c716e2d0540a41722e8590b91482985a8b2188,
  0x5a182ce914bf8a3585ac42c7818508c3e859002d5214b98a43c5c522dc317438b8d451fe2a00166c0b7246385,
  0x59ba291914c10b2dc59f62fd318020bf4c59f62cb714c10a46459ba2ead17538b898532a299517130ba9c5d5b])]

theorem data0_8_ok : data0_8.all checkNode = true := by decide +kernel

/-- Nodes of part 0 with their certificates. -/
def data0 : List (List ℕ × List ℕ) :=
  data0_0 ++ data0_1 ++ data0_2 ++ data0_3 ++ data0_4 ++ data0_5 ++ data0_6 ++ data0_7 ++
    data0_8

/-- Every node of part 0 passes its walk. -/
theorem data0_ok : data0.all checkNode = true := by
  simp only [data0, List.all_append, data0_0_ok, data0_1_ok, data0_2_ok, data0_3_ok,
    data0_4_ok, data0_5_ok, data0_6_ok, data0_7_ok, data0_8_ok,
    Bool.and_self]

end Petrie21Calibration
