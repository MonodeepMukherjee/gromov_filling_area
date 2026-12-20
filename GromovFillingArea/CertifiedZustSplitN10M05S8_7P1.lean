/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.CertifiedZustSplitN10M05S7
public import Mathlib.Tactic.IntervalCases

/-! Part 1 of slice `(a0, a1) = (8, 7)` of the kernel box enumeration of
`CertifiedZustSplitN10M05`. -/

@[expose] public section

namespace CertifiedZustSplitN10M05

open CertifiedBoxLP CertifiedLP CertifiedBoxWalk

set_option Elab.async false

theorem w8_7_5_0 :
    (!st3 8 7 5 0 || L4 8 7 5 0) = true := by
  decide +kernel
theorem w8_7_5_1 :
    (!st3 8 7 5 1 || L4 8 7 5 1) = true := by
  decide +kernel
theorem w8_7_5_2 :
    (!st3 8 7 5 2 || L4 8 7 5 2) = true := by
  decide +kernel
theorem w8_7_5_3 :
    (!st3 8 7 5 3 || L4 8 7 5 3) = true := by
  decide +kernel
theorem w8_7_5_4 :
    (!st3 8 7 5 4 || L4 8 7 5 4) = true := by
  decide +kernel
theorem w8_7_5_5 :
    (!st3 8 7 5 5 || L4 8 7 5 5) = true := by
  decide +kernel
theorem w8_7_5_6 :
    (!st3 8 7 5 6 || L4 8 7 5 6) = true := by
  decide +kernel
theorem w8_7_5_7 :
    (!st3 8 7 5 7 || L4 8 7 5 7) = true := by
  decide +kernel
theorem w8_7_5_8 :
    (!st3 8 7 5 8 || L4 8 7 5 8) = true := by
  decide +kernel
theorem w8_7_5_9 :
    (!st3 8 7 5 9 || L4 8 7 5 9) = true := by
  decide +kernel
theorem w8_7_5_10 :
    (!st3 8 7 5 10 || L4 8 7 5 10) = true := by
  decide +kernel
theorem w8_7_5_11 :
    (!st3 8 7 5 11 || L4 8 7 5 11) = true := by
  decide +kernel
theorem w8_7_5_12 :
    (!st3 8 7 5 12 || L4 8 7 5 12) = true := by
  decide +kernel
theorem w8_7_5_13 :
    (!st3 8 7 5 13 || L4 8 7 5 13) = true := by
  decide +kernel
theorem w8_7_5_14 :
    (!st3 8 7 5 14 || L4 8 7 5 14) = true := by
  decide +kernel
theorem w8_7_5_15 :
    (!st3 8 7 5 15 || L4 8 7 5 15) = true := by
  decide +kernel
theorem w8_7_5_16 :
    (!st3 8 7 5 16 || L4 8 7 5 16) = true := by
  decide +kernel
theorem w8_7_5_17 :
    (!st3 8 7 5 17 || L4 8 7 5 17) = true := by
  decide +kernel
theorem w8_7_5_18 :
    (!st3 8 7 5 18 || L4 8 7 5 18) = true := by
  decide +kernel
theorem w8_7_5_19 :
    (!st3 8 7 5 19 || L4 8 7 5 19) = true := by
  decide +kernel
theorem l8_7_5 : L3 8 7 5 = true :=
  allBelow_of_forall fun m hm => by
    interval_cases m
    exacts [w8_7_5_0, w8_7_5_1, w8_7_5_2, w8_7_5_3, w8_7_5_4, w8_7_5_5, w8_7_5_6, w8_7_5_7,
      w8_7_5_8, w8_7_5_9, w8_7_5_10, w8_7_5_11, w8_7_5_12, w8_7_5_13, w8_7_5_14, w8_7_5_15,
      w8_7_5_16, w8_7_5_17, w8_7_5_18, w8_7_5_19]
theorem u8_7_5 :
    (!st2 8 7 5 || L3 8 7 5) = true := by
  rw [l8_7_5, Bool.or_true]
theorem w8_7_6_0 :
    (!st3 8 7 6 0 || L4 8 7 6 0) = true := by
  decide +kernel
theorem w8_7_6_1 :
    (!st3 8 7 6 1 || L4 8 7 6 1) = true := by
  decide +kernel
theorem w8_7_6_2 :
    (!st3 8 7 6 2 || L4 8 7 6 2) = true := by
  decide +kernel
theorem w8_7_6_3 :
    (!st3 8 7 6 3 || L4 8 7 6 3) = true := by
  decide +kernel
theorem w8_7_6_4 :
    (!st3 8 7 6 4 || L4 8 7 6 4) = true := by
  decide +kernel
theorem w8_7_6_5 :
    (!st3 8 7 6 5 || L4 8 7 6 5) = true := by
  decide +kernel
theorem w8_7_6_6 :
    (!st3 8 7 6 6 || L4 8 7 6 6) = true := by
  decide +kernel
theorem w8_7_6_7 :
    (!st3 8 7 6 7 || L4 8 7 6 7) = true := by
  decide +kernel
theorem w8_7_6_8 :
    (!st3 8 7 6 8 || L4 8 7 6 8) = true := by
  decide +kernel
theorem w8_7_6_9 :
    (!st3 8 7 6 9 || L4 8 7 6 9) = true := by
  decide +kernel
theorem w8_7_6_10 :
    (!st3 8 7 6 10 || L4 8 7 6 10) = true := by
  decide +kernel
theorem w8_7_6_11 :
    (!st3 8 7 6 11 || L4 8 7 6 11) = true := by
  decide +kernel
theorem w8_7_6_12 :
    (!st3 8 7 6 12 || L4 8 7 6 12) = true := by
  decide +kernel
theorem w8_7_6_13 :
    (!st3 8 7 6 13 || L4 8 7 6 13) = true := by
  decide +kernel
theorem w8_7_6_14 :
    (!st3 8 7 6 14 || L4 8 7 6 14) = true := by
  decide +kernel
theorem w8_7_6_15 :
    (!st3 8 7 6 15 || L4 8 7 6 15) = true := by
  decide +kernel
theorem w8_7_6_16 :
    (!st3 8 7 6 16 || L4 8 7 6 16) = true := by
  decide +kernel
theorem w8_7_6_17 :
    (!st3 8 7 6 17 || L4 8 7 6 17) = true := by
  decide +kernel
theorem w8_7_6_18 :
    (!st3 8 7 6 18 || L4 8 7 6 18) = true := by
  decide +kernel
theorem w8_7_6_19 :
    (!st3 8 7 6 19 || L4 8 7 6 19) = true := by
  decide +kernel
theorem l8_7_6 : L3 8 7 6 = true :=
  allBelow_of_forall fun m hm => by
    interval_cases m
    exacts [w8_7_6_0, w8_7_6_1, w8_7_6_2, w8_7_6_3, w8_7_6_4, w8_7_6_5, w8_7_6_6, w8_7_6_7,
      w8_7_6_8, w8_7_6_9, w8_7_6_10, w8_7_6_11, w8_7_6_12, w8_7_6_13, w8_7_6_14, w8_7_6_15,
      w8_7_6_16, w8_7_6_17, w8_7_6_18, w8_7_6_19]
theorem u8_7_6 :
    (!st2 8 7 6 || L3 8 7 6) = true := by
  rw [l8_7_6, Bool.or_true]
theorem w8_7_7_0 :
    (!st3 8 7 7 0 || L4 8 7 7 0) = true := by
  decide +kernel
theorem w8_7_7_1 :
    (!st3 8 7 7 1 || L4 8 7 7 1) = true := by
  decide +kernel
theorem w8_7_7_2 :
    (!st3 8 7 7 2 || L4 8 7 7 2) = true := by
  decide +kernel
theorem w8_7_7_3 :
    (!st3 8 7 7 3 || L4 8 7 7 3) = true := by
  decide +kernel
theorem w8_7_7_4 :
    (!st3 8 7 7 4 || L4 8 7 7 4) = true := by
  decide +kernel
theorem w8_7_7_5 :
    (!st3 8 7 7 5 || L4 8 7 7 5) = true := by
  decide +kernel
theorem w8_7_7_6 :
    (!st3 8 7 7 6 || L4 8 7 7 6) = true := by
  decide +kernel
theorem w8_7_7_7 :
    (!st3 8 7 7 7 || L4 8 7 7 7) = true := by
  decide +kernel
theorem w8_7_7_8 :
    (!st3 8 7 7 8 || L4 8 7 7 8) = true := by
  decide +kernel
theorem w8_7_7_9 :
    (!st3 8 7 7 9 || L4 8 7 7 9) = true := by
  decide +kernel
theorem w8_7_7_10 :
    (!st3 8 7 7 10 || L4 8 7 7 10) = true := by
  decide +kernel
theorem w8_7_7_11 :
    (!st3 8 7 7 11 || L4 8 7 7 11) = true := by
  decide +kernel
theorem w8_7_7_12 :
    (!st3 8 7 7 12 || L4 8 7 7 12) = true := by
  decide +kernel
theorem w8_7_7_13 :
    (!st3 8 7 7 13 || L4 8 7 7 13) = true := by
  decide +kernel
theorem w8_7_7_14 :
    (!st3 8 7 7 14 || L4 8 7 7 14) = true := by
  decide +kernel
theorem w8_7_7_15 :
    (!st3 8 7 7 15 || L4 8 7 7 15) = true := by
  decide +kernel
theorem w8_7_7_16 :
    (!st3 8 7 7 16 || L4 8 7 7 16) = true := by
  decide +kernel
theorem w8_7_7_17 :
    (!st3 8 7 7 17 || L4 8 7 7 17) = true := by
  decide +kernel
theorem w8_7_7_18 :
    (!st3 8 7 7 18 || L4 8 7 7 18) = true := by
  decide +kernel
theorem w8_7_7_19 :
    (!st3 8 7 7 19 || L4 8 7 7 19) = true := by
  decide +kernel
theorem l8_7_7 : L3 8 7 7 = true :=
  allBelow_of_forall fun m hm => by
    interval_cases m
    exacts [w8_7_7_0, w8_7_7_1, w8_7_7_2, w8_7_7_3, w8_7_7_4, w8_7_7_5, w8_7_7_6, w8_7_7_7,
      w8_7_7_8, w8_7_7_9, w8_7_7_10, w8_7_7_11, w8_7_7_12, w8_7_7_13, w8_7_7_14, w8_7_7_15,
      w8_7_7_16, w8_7_7_17, w8_7_7_18, w8_7_7_19]
theorem u8_7_7 :
    (!st2 8 7 7 || L3 8 7 7) = true := by
  rw [l8_7_7, Bool.or_true]
theorem w8_7_8_0 :
    (!st3 8 7 8 0 || L4 8 7 8 0) = true := by
  decide +kernel
theorem w8_7_8_1 :
    (!st3 8 7 8 1 || L4 8 7 8 1) = true := by
  decide +kernel
theorem w8_7_8_2 :
    (!st3 8 7 8 2 || L4 8 7 8 2) = true := by
  decide +kernel
theorem w8_7_8_3 :
    (!st3 8 7 8 3 || L4 8 7 8 3) = true := by
  decide +kernel
theorem w8_7_8_4 :
    (!st3 8 7 8 4 || L4 8 7 8 4) = true := by
  decide +kernel
theorem w8_7_8_5 :
    (!st3 8 7 8 5 || L4 8 7 8 5) = true := by
  decide +kernel
theorem w8_7_8_6 :
    (!st3 8 7 8 6 || L4 8 7 8 6) = true := by
  decide +kernel
theorem w8_7_8_7 :
    (!st3 8 7 8 7 || L4 8 7 8 7) = true := by
  decide +kernel
theorem w8_7_8_8 :
    (!st3 8 7 8 8 || L4 8 7 8 8) = true := by
  decide +kernel
theorem w8_7_8_9 :
    (!st3 8 7 8 9 || L4 8 7 8 9) = true := by
  decide +kernel
theorem w8_7_8_10 :
    (!st3 8 7 8 10 || L4 8 7 8 10) = true := by
  decide +kernel
theorem w8_7_8_11 :
    (!st3 8 7 8 11 || L4 8 7 8 11) = true := by
  decide +kernel
theorem w8_7_8_12 :
    (!st3 8 7 8 12 || L4 8 7 8 12) = true := by
  decide +kernel
theorem w8_7_8_13 :
    (!st3 8 7 8 13 || L4 8 7 8 13) = true := by
  decide +kernel
theorem w8_7_8_14 :
    (!st3 8 7 8 14 || L4 8 7 8 14) = true := by
  decide +kernel
theorem w8_7_8_15 :
    (!st3 8 7 8 15 || L4 8 7 8 15) = true := by
  decide +kernel
theorem w8_7_8_16 :
    (!st3 8 7 8 16 || L4 8 7 8 16) = true := by
  decide +kernel
theorem w8_7_8_17 :
    (!st3 8 7 8 17 || L4 8 7 8 17) = true := by
  decide +kernel
theorem w8_7_8_18 :
    (!st3 8 7 8 18 || L4 8 7 8 18) = true := by
  decide +kernel
theorem w8_7_8_19 :
    (!st3 8 7 8 19 || L4 8 7 8 19) = true := by
  decide +kernel
theorem l8_7_8 : L3 8 7 8 = true :=
  allBelow_of_forall fun m hm => by
    interval_cases m
    exacts [w8_7_8_0, w8_7_8_1, w8_7_8_2, w8_7_8_3, w8_7_8_4, w8_7_8_5, w8_7_8_6, w8_7_8_7,
      w8_7_8_8, w8_7_8_9, w8_7_8_10, w8_7_8_11, w8_7_8_12, w8_7_8_13, w8_7_8_14, w8_7_8_15,
      w8_7_8_16, w8_7_8_17, w8_7_8_18, w8_7_8_19]
theorem u8_7_8 :
    (!st2 8 7 8 || L3 8 7 8) = true := by
  rw [l8_7_8, Bool.or_true]
theorem w8_7_9_0 :
    (!st3 8 7 9 0 || L4 8 7 9 0) = true := by
  decide +kernel
theorem w8_7_9_1 :
    (!st3 8 7 9 1 || L4 8 7 9 1) = true := by
  decide +kernel
theorem w8_7_9_2 :
    (!st3 8 7 9 2 || L4 8 7 9 2) = true := by
  decide +kernel
theorem w8_7_9_3 :
    (!st3 8 7 9 3 || L4 8 7 9 3) = true := by
  decide +kernel
theorem w8_7_9_4 :
    (!st3 8 7 9 4 || L4 8 7 9 4) = true := by
  decide +kernel
theorem w8_7_9_5 :
    (!st3 8 7 9 5 || L4 8 7 9 5) = true := by
  decide +kernel
theorem w8_7_9_6 :
    (!st3 8 7 9 6 || L4 8 7 9 6) = true := by
  decide +kernel
theorem w8_7_9_7 :
    (!st3 8 7 9 7 || L4 8 7 9 7) = true := by
  decide +kernel
theorem w8_7_9_8 :
    (!st3 8 7 9 8 || L4 8 7 9 8) = true := by
  decide +kernel
theorem w8_7_9_9 :
    (!st3 8 7 9 9 || L4 8 7 9 9) = true := by
  decide +kernel
theorem w8_7_9_10 :
    (!st3 8 7 9 10 || L4 8 7 9 10) = true := by
  decide +kernel
theorem w8_7_9_11 :
    (!st3 8 7 9 11 || L4 8 7 9 11) = true := by
  decide +kernel
theorem w8_7_9_12 :
    (!st3 8 7 9 12 || L4 8 7 9 12) = true := by
  decide +kernel
theorem w8_7_9_13 :
    (!st3 8 7 9 13 || L4 8 7 9 13) = true := by
  decide +kernel
theorem w8_7_9_14 :
    (!st3 8 7 9 14 || L4 8 7 9 14) = true := by
  decide +kernel
theorem w8_7_9_15 :
    (!st3 8 7 9 15 || L4 8 7 9 15) = true := by
  decide +kernel
theorem w8_7_9_16 :
    (!st3 8 7 9 16 || L4 8 7 9 16) = true := by
  decide +kernel
theorem w8_7_9_17 :
    (!st3 8 7 9 17 || L4 8 7 9 17) = true := by
  decide +kernel
theorem w8_7_9_18 :
    (!st3 8 7 9 18 || L4 8 7 9 18) = true := by
  decide +kernel
theorem w8_7_9_19 :
    (!st3 8 7 9 19 || L4 8 7 9 19) = true := by
  decide +kernel
theorem l8_7_9 : L3 8 7 9 = true :=
  allBelow_of_forall fun m hm => by
    interval_cases m
    exacts [w8_7_9_0, w8_7_9_1, w8_7_9_2, w8_7_9_3, w8_7_9_4, w8_7_9_5, w8_7_9_6, w8_7_9_7,
      w8_7_9_8, w8_7_9_9, w8_7_9_10, w8_7_9_11, w8_7_9_12, w8_7_9_13, w8_7_9_14, w8_7_9_15,
      w8_7_9_16, w8_7_9_17, w8_7_9_18, w8_7_9_19]
theorem u8_7_9 :
    (!st2 8 7 9 || L3 8 7 9) = true := by
  rw [l8_7_9, Bool.or_true]

end CertifiedZustSplitN10M05
