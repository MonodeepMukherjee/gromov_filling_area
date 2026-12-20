/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.CertifiedZustSplitN10M05S7
public import Mathlib.Tactic.IntervalCases

/-! Part 2 of slice `(a0, a1) = (8, 10)` of the kernel box enumeration of
`CertifiedZustSplitN10M05`. -/

@[expose] public section

namespace CertifiedZustSplitN10M05

open CertifiedBoxLP CertifiedLP CertifiedBoxWalk

set_option Elab.async false

theorem w8_10_10_0 :
    (!st3 8 10 10 0 || L4 8 10 10 0) = true := by
  decide +kernel
theorem w8_10_10_1 :
    (!st3 8 10 10 1 || L4 8 10 10 1) = true := by
  decide +kernel
theorem w8_10_10_2 :
    (!st3 8 10 10 2 || L4 8 10 10 2) = true := by
  decide +kernel
theorem w8_10_10_3 :
    (!st3 8 10 10 3 || L4 8 10 10 3) = true := by
  decide +kernel
theorem w8_10_10_4 :
    (!st3 8 10 10 4 || L4 8 10 10 4) = true := by
  decide +kernel
theorem w8_10_10_5 :
    (!st3 8 10 10 5 || L4 8 10 10 5) = true := by
  decide +kernel
theorem w8_10_10_6 :
    (!st3 8 10 10 6 || L4 8 10 10 6) = true := by
  decide +kernel
theorem w8_10_10_7 :
    (!st3 8 10 10 7 || L4 8 10 10 7) = true := by
  decide +kernel
theorem w8_10_10_8 :
    (!st3 8 10 10 8 || L4 8 10 10 8) = true := by
  decide +kernel
theorem w8_10_10_9 :
    (!st3 8 10 10 9 || L4 8 10 10 9) = true := by
  decide +kernel
theorem w8_10_10_10 :
    (!st3 8 10 10 10 || L4 8 10 10 10) = true := by
  decide +kernel
theorem w8_10_10_11 :
    (!st3 8 10 10 11 || L4 8 10 10 11) = true := by
  decide +kernel
theorem w8_10_10_12 :
    (!st3 8 10 10 12 || L4 8 10 10 12) = true := by
  decide +kernel
theorem w8_10_10_13 :
    (!st3 8 10 10 13 || L4 8 10 10 13) = true := by
  decide +kernel
theorem w8_10_10_14 :
    (!st3 8 10 10 14 || L4 8 10 10 14) = true := by
  decide +kernel
theorem w8_10_10_15 :
    (!st3 8 10 10 15 || L4 8 10 10 15) = true := by
  decide +kernel
theorem w8_10_10_16 :
    (!st3 8 10 10 16 || L4 8 10 10 16) = true := by
  decide +kernel
theorem w8_10_10_17 :
    (!st3 8 10 10 17 || L4 8 10 10 17) = true := by
  decide +kernel
theorem w8_10_10_18 :
    (!st3 8 10 10 18 || L4 8 10 10 18) = true := by
  decide +kernel
theorem w8_10_10_19 :
    (!st3 8 10 10 19 || L4 8 10 10 19) = true := by
  decide +kernel
theorem l8_10_10 : L3 8 10 10 = true :=
  allBelow_of_forall fun m hm => by
    interval_cases m
    exacts [w8_10_10_0, w8_10_10_1, w8_10_10_2, w8_10_10_3, w8_10_10_4, w8_10_10_5, w8_10_10_6,
      w8_10_10_7, w8_10_10_8, w8_10_10_9, w8_10_10_10, w8_10_10_11, w8_10_10_12, w8_10_10_13,
      w8_10_10_14, w8_10_10_15, w8_10_10_16, w8_10_10_17, w8_10_10_18, w8_10_10_19]
theorem u8_10_10 :
    (!st2 8 10 10 || L3 8 10 10) = true := by
  rw [l8_10_10, Bool.or_true]
theorem w8_10_11_0 :
    (!st3 8 10 11 0 || L4 8 10 11 0) = true := by
  decide +kernel
theorem w8_10_11_1 :
    (!st3 8 10 11 1 || L4 8 10 11 1) = true := by
  decide +kernel
theorem w8_10_11_2 :
    (!st3 8 10 11 2 || L4 8 10 11 2) = true := by
  decide +kernel
theorem w8_10_11_3 :
    (!st3 8 10 11 3 || L4 8 10 11 3) = true := by
  decide +kernel
theorem w8_10_11_4 :
    (!st3 8 10 11 4 || L4 8 10 11 4) = true := by
  decide +kernel
theorem w8_10_11_5 :
    (!st3 8 10 11 5 || L4 8 10 11 5) = true := by
  decide +kernel
theorem w8_10_11_6 :
    (!st3 8 10 11 6 || L4 8 10 11 6) = true := by
  decide +kernel
theorem w8_10_11_7 :
    (!st3 8 10 11 7 || L4 8 10 11 7) = true := by
  decide +kernel
theorem w8_10_11_8 :
    (!st3 8 10 11 8 || L4 8 10 11 8) = true := by
  decide +kernel
theorem w8_10_11_9 :
    (!st3 8 10 11 9 || L4 8 10 11 9) = true := by
  decide +kernel
theorem w8_10_11_10 :
    (!st3 8 10 11 10 || L4 8 10 11 10) = true := by
  decide +kernel
theorem w8_10_11_11 :
    (!st3 8 10 11 11 || L4 8 10 11 11) = true := by
  decide +kernel
theorem w8_10_11_12 :
    (!st3 8 10 11 12 || L4 8 10 11 12) = true := by
  decide +kernel
theorem w8_10_11_13 :
    (!st3 8 10 11 13 || L4 8 10 11 13) = true := by
  decide +kernel
theorem w8_10_11_14 :
    (!st3 8 10 11 14 || L4 8 10 11 14) = true := by
  decide +kernel
theorem w8_10_11_15 :
    (!st3 8 10 11 15 || L4 8 10 11 15) = true := by
  decide +kernel
theorem w8_10_11_16 :
    (!st3 8 10 11 16 || L4 8 10 11 16) = true := by
  decide +kernel
theorem w8_10_11_17 :
    (!st3 8 10 11 17 || L4 8 10 11 17) = true := by
  decide +kernel
theorem w8_10_11_18 :
    (!st3 8 10 11 18 || L4 8 10 11 18) = true := by
  decide +kernel
theorem w8_10_11_19 :
    (!st3 8 10 11 19 || L4 8 10 11 19) = true := by
  decide +kernel
theorem l8_10_11 : L3 8 10 11 = true :=
  allBelow_of_forall fun m hm => by
    interval_cases m
    exacts [w8_10_11_0, w8_10_11_1, w8_10_11_2, w8_10_11_3, w8_10_11_4, w8_10_11_5, w8_10_11_6,
      w8_10_11_7, w8_10_11_8, w8_10_11_9, w8_10_11_10, w8_10_11_11, w8_10_11_12, w8_10_11_13,
      w8_10_11_14, w8_10_11_15, w8_10_11_16, w8_10_11_17, w8_10_11_18, w8_10_11_19]
theorem u8_10_11 :
    (!st2 8 10 11 || L3 8 10 11) = true := by
  rw [l8_10_11, Bool.or_true]
theorem w8_10_12_0 :
    (!st3 8 10 12 0 || L4 8 10 12 0) = true := by
  decide +kernel
theorem w8_10_12_1 :
    (!st3 8 10 12 1 || L4 8 10 12 1) = true := by
  decide +kernel
theorem w8_10_12_2 :
    (!st3 8 10 12 2 || L4 8 10 12 2) = true := by
  decide +kernel
theorem w8_10_12_3 :
    (!st3 8 10 12 3 || L4 8 10 12 3) = true := by
  decide +kernel
theorem w8_10_12_4 :
    (!st3 8 10 12 4 || L4 8 10 12 4) = true := by
  decide +kernel
theorem w8_10_12_5 :
    (!st3 8 10 12 5 || L4 8 10 12 5) = true := by
  decide +kernel
theorem w8_10_12_6 :
    (!st3 8 10 12 6 || L4 8 10 12 6) = true := by
  decide +kernel
theorem w8_10_12_7 :
    (!st3 8 10 12 7 || L4 8 10 12 7) = true := by
  decide +kernel
theorem w8_10_12_8 :
    (!st3 8 10 12 8 || L4 8 10 12 8) = true := by
  decide +kernel
theorem w8_10_12_9 :
    (!st3 8 10 12 9 || L4 8 10 12 9) = true := by
  decide +kernel
theorem w8_10_12_10 :
    (!st3 8 10 12 10 || L4 8 10 12 10) = true := by
  decide +kernel
theorem w8_10_12_11 :
    (!st3 8 10 12 11 || L4 8 10 12 11) = true := by
  decide +kernel
theorem w8_10_12_12 :
    (!st3 8 10 12 12 || L4 8 10 12 12) = true := by
  decide +kernel
theorem w8_10_12_13 :
    (!st3 8 10 12 13 || L4 8 10 12 13) = true := by
  decide +kernel
theorem w8_10_12_14 :
    (!st3 8 10 12 14 || L4 8 10 12 14) = true := by
  decide +kernel
theorem w8_10_12_15 :
    (!st3 8 10 12 15 || L4 8 10 12 15) = true := by
  decide +kernel
theorem w8_10_12_16 :
    (!st3 8 10 12 16 || L4 8 10 12 16) = true := by
  decide +kernel
theorem w8_10_12_17 :
    (!st3 8 10 12 17 || L4 8 10 12 17) = true := by
  decide +kernel
theorem w8_10_12_18 :
    (!st3 8 10 12 18 || L4 8 10 12 18) = true := by
  decide +kernel
theorem w8_10_12_19 :
    (!st3 8 10 12 19 || L4 8 10 12 19) = true := by
  decide +kernel
theorem l8_10_12 : L3 8 10 12 = true :=
  allBelow_of_forall fun m hm => by
    interval_cases m
    exacts [w8_10_12_0, w8_10_12_1, w8_10_12_2, w8_10_12_3, w8_10_12_4, w8_10_12_5, w8_10_12_6,
      w8_10_12_7, w8_10_12_8, w8_10_12_9, w8_10_12_10, w8_10_12_11, w8_10_12_12, w8_10_12_13,
      w8_10_12_14, w8_10_12_15, w8_10_12_16, w8_10_12_17, w8_10_12_18, w8_10_12_19]
theorem u8_10_12 :
    (!st2 8 10 12 || L3 8 10 12) = true := by
  rw [l8_10_12, Bool.or_true]
theorem u8_10_13 :
    (!st2 8 10 13 || L3 8 10 13) = true := by
  decide +kernel
theorem u8_10_14 :
    (!st2 8 10 14 || L3 8 10 14) = true := by
  decide +kernel

end CertifiedZustSplitN10M05
