/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.CertifiedZustSplitN10M05S7
public import Mathlib.Tactic.IntervalCases

/-! Part 1 of slice `(a0, a1) = (9, 8)` of the kernel box enumeration of
`CertifiedZustSplitN10M05`. -/

@[expose] public section

namespace CertifiedZustSplitN10M05

open CertifiedBoxLP CertifiedLP CertifiedBoxWalk

set_option Elab.async false

theorem u9_8_5 :
    (!st2 9 8 5 || L3 9 8 5) = true := by
  decide +kernel
theorem w9_8_6_0 :
    (!st3 9 8 6 0 || L4 9 8 6 0) = true := by
  decide +kernel
theorem w9_8_6_1 :
    (!st3 9 8 6 1 || L4 9 8 6 1) = true := by
  decide +kernel
theorem w9_8_6_2 :
    (!st3 9 8 6 2 || L4 9 8 6 2) = true := by
  decide +kernel
theorem w9_8_6_3 :
    (!st3 9 8 6 3 || L4 9 8 6 3) = true := by
  decide +kernel
theorem w9_8_6_4 :
    (!st3 9 8 6 4 || L4 9 8 6 4) = true := by
  decide +kernel
theorem w9_8_6_5 :
    (!st3 9 8 6 5 || L4 9 8 6 5) = true := by
  decide +kernel
theorem w9_8_6_6 :
    (!st3 9 8 6 6 || L4 9 8 6 6) = true := by
  decide +kernel
theorem w9_8_6_7 :
    (!st3 9 8 6 7 || L4 9 8 6 7) = true := by
  decide +kernel
theorem w9_8_6_8 :
    (!st3 9 8 6 8 || L4 9 8 6 8) = true := by
  decide +kernel
theorem w9_8_6_9 :
    (!st3 9 8 6 9 || L4 9 8 6 9) = true := by
  decide +kernel
theorem w9_8_6_10 :
    (!st3 9 8 6 10 || L4 9 8 6 10) = true := by
  decide +kernel
theorem w9_8_6_11 :
    (!st3 9 8 6 11 || L4 9 8 6 11) = true := by
  decide +kernel
theorem w9_8_6_12 :
    (!st3 9 8 6 12 || L4 9 8 6 12) = true := by
  decide +kernel
theorem w9_8_6_13 :
    (!st3 9 8 6 13 || L4 9 8 6 13) = true := by
  decide +kernel
theorem w9_8_6_14 :
    (!st3 9 8 6 14 || L4 9 8 6 14) = true := by
  decide +kernel
theorem w9_8_6_15 :
    (!st3 9 8 6 15 || L4 9 8 6 15) = true := by
  decide +kernel
theorem w9_8_6_16 :
    (!st3 9 8 6 16 || L4 9 8 6 16) = true := by
  decide +kernel
theorem w9_8_6_17 :
    (!st3 9 8 6 17 || L4 9 8 6 17) = true := by
  decide +kernel
theorem w9_8_6_18 :
    (!st3 9 8 6 18 || L4 9 8 6 18) = true := by
  decide +kernel
theorem w9_8_6_19 :
    (!st3 9 8 6 19 || L4 9 8 6 19) = true := by
  decide +kernel
theorem l9_8_6 : L3 9 8 6 = true :=
  allBelow_of_forall fun m hm => by
    interval_cases m
    exacts [w9_8_6_0, w9_8_6_1, w9_8_6_2, w9_8_6_3, w9_8_6_4, w9_8_6_5, w9_8_6_6, w9_8_6_7,
      w9_8_6_8, w9_8_6_9, w9_8_6_10, w9_8_6_11, w9_8_6_12, w9_8_6_13, w9_8_6_14, w9_8_6_15,
      w9_8_6_16, w9_8_6_17, w9_8_6_18, w9_8_6_19]
theorem u9_8_6 :
    (!st2 9 8 6 || L3 9 8 6) = true := by
  rw [l9_8_6, Bool.or_true]
theorem w9_8_7_0 :
    (!st3 9 8 7 0 || L4 9 8 7 0) = true := by
  decide +kernel
theorem w9_8_7_1 :
    (!st3 9 8 7 1 || L4 9 8 7 1) = true := by
  decide +kernel
theorem w9_8_7_2 :
    (!st3 9 8 7 2 || L4 9 8 7 2) = true := by
  decide +kernel
theorem w9_8_7_3 :
    (!st3 9 8 7 3 || L4 9 8 7 3) = true := by
  decide +kernel
theorem w9_8_7_4 :
    (!st3 9 8 7 4 || L4 9 8 7 4) = true := by
  decide +kernel
theorem w9_8_7_5 :
    (!st3 9 8 7 5 || L4 9 8 7 5) = true := by
  decide +kernel
theorem w9_8_7_6 :
    (!st3 9 8 7 6 || L4 9 8 7 6) = true := by
  decide +kernel
theorem w9_8_7_7 :
    (!st3 9 8 7 7 || L4 9 8 7 7) = true := by
  decide +kernel
theorem w9_8_7_8 :
    (!st3 9 8 7 8 || L4 9 8 7 8) = true := by
  decide +kernel
theorem w9_8_7_9 :
    (!st3 9 8 7 9 || L4 9 8 7 9) = true := by
  decide +kernel
theorem w9_8_7_10 :
    (!st3 9 8 7 10 || L4 9 8 7 10) = true := by
  decide +kernel
theorem w9_8_7_11 :
    (!st3 9 8 7 11 || L4 9 8 7 11) = true := by
  decide +kernel
theorem w9_8_7_12 :
    (!st3 9 8 7 12 || L4 9 8 7 12) = true := by
  decide +kernel
theorem w9_8_7_13 :
    (!st3 9 8 7 13 || L4 9 8 7 13) = true := by
  decide +kernel
theorem w9_8_7_14 :
    (!st3 9 8 7 14 || L4 9 8 7 14) = true := by
  decide +kernel
theorem w9_8_7_15 :
    (!st3 9 8 7 15 || L4 9 8 7 15) = true := by
  decide +kernel
theorem w9_8_7_16 :
    (!st3 9 8 7 16 || L4 9 8 7 16) = true := by
  decide +kernel
theorem w9_8_7_17 :
    (!st3 9 8 7 17 || L4 9 8 7 17) = true := by
  decide +kernel
theorem w9_8_7_18 :
    (!st3 9 8 7 18 || L4 9 8 7 18) = true := by
  decide +kernel
theorem w9_8_7_19 :
    (!st3 9 8 7 19 || L4 9 8 7 19) = true := by
  decide +kernel
theorem l9_8_7 : L3 9 8 7 = true :=
  allBelow_of_forall fun m hm => by
    interval_cases m
    exacts [w9_8_7_0, w9_8_7_1, w9_8_7_2, w9_8_7_3, w9_8_7_4, w9_8_7_5, w9_8_7_6, w9_8_7_7,
      w9_8_7_8, w9_8_7_9, w9_8_7_10, w9_8_7_11, w9_8_7_12, w9_8_7_13, w9_8_7_14, w9_8_7_15,
      w9_8_7_16, w9_8_7_17, w9_8_7_18, w9_8_7_19]
theorem u9_8_7 :
    (!st2 9 8 7 || L3 9 8 7) = true := by
  rw [l9_8_7, Bool.or_true]
theorem w9_8_8_0 :
    (!st3 9 8 8 0 || L4 9 8 8 0) = true := by
  decide +kernel
theorem w9_8_8_1 :
    (!st3 9 8 8 1 || L4 9 8 8 1) = true := by
  decide +kernel
theorem w9_8_8_2 :
    (!st3 9 8 8 2 || L4 9 8 8 2) = true := by
  decide +kernel
theorem w9_8_8_3 :
    (!st3 9 8 8 3 || L4 9 8 8 3) = true := by
  decide +kernel
theorem w9_8_8_4 :
    (!st3 9 8 8 4 || L4 9 8 8 4) = true := by
  decide +kernel
theorem w9_8_8_5 :
    (!st3 9 8 8 5 || L4 9 8 8 5) = true := by
  decide +kernel
theorem w9_8_8_6 :
    (!st3 9 8 8 6 || L4 9 8 8 6) = true := by
  decide +kernel
theorem w9_8_8_7 :
    (!st3 9 8 8 7 || L4 9 8 8 7) = true := by
  decide +kernel
theorem w9_8_8_8 :
    (!st3 9 8 8 8 || L4 9 8 8 8) = true := by
  decide +kernel
theorem w9_8_8_9 :
    (!st3 9 8 8 9 || L4 9 8 8 9) = true := by
  decide +kernel
theorem w9_8_8_10 :
    (!st3 9 8 8 10 || L4 9 8 8 10) = true := by
  decide +kernel
theorem w9_8_8_11 :
    (!st3 9 8 8 11 || L4 9 8 8 11) = true := by
  decide +kernel
theorem w9_8_8_12 :
    (!st3 9 8 8 12 || L4 9 8 8 12) = true := by
  decide +kernel
theorem w9_8_8_13 :
    (!st3 9 8 8 13 || L4 9 8 8 13) = true := by
  decide +kernel
theorem w9_8_8_14 :
    (!st3 9 8 8 14 || L4 9 8 8 14) = true := by
  decide +kernel
theorem w9_8_8_15 :
    (!st3 9 8 8 15 || L4 9 8 8 15) = true := by
  decide +kernel
theorem w9_8_8_16 :
    (!st3 9 8 8 16 || L4 9 8 8 16) = true := by
  decide +kernel
theorem w9_8_8_17 :
    (!st3 9 8 8 17 || L4 9 8 8 17) = true := by
  decide +kernel
theorem w9_8_8_18 :
    (!st3 9 8 8 18 || L4 9 8 8 18) = true := by
  decide +kernel
theorem w9_8_8_19 :
    (!st3 9 8 8 19 || L4 9 8 8 19) = true := by
  decide +kernel
theorem l9_8_8 : L3 9 8 8 = true :=
  allBelow_of_forall fun m hm => by
    interval_cases m
    exacts [w9_8_8_0, w9_8_8_1, w9_8_8_2, w9_8_8_3, w9_8_8_4, w9_8_8_5, w9_8_8_6, w9_8_8_7,
      w9_8_8_8, w9_8_8_9, w9_8_8_10, w9_8_8_11, w9_8_8_12, w9_8_8_13, w9_8_8_14, w9_8_8_15,
      w9_8_8_16, w9_8_8_17, w9_8_8_18, w9_8_8_19]
theorem u9_8_8 :
    (!st2 9 8 8 || L3 9 8 8) = true := by
  rw [l9_8_8, Bool.or_true]
theorem w9_8_9_0 :
    (!st3 9 8 9 0 || L4 9 8 9 0) = true := by
  decide +kernel
theorem w9_8_9_1 :
    (!st3 9 8 9 1 || L4 9 8 9 1) = true := by
  decide +kernel
theorem w9_8_9_2 :
    (!st3 9 8 9 2 || L4 9 8 9 2) = true := by
  decide +kernel
theorem w9_8_9_3 :
    (!st3 9 8 9 3 || L4 9 8 9 3) = true := by
  decide +kernel
theorem w9_8_9_4 :
    (!st3 9 8 9 4 || L4 9 8 9 4) = true := by
  decide +kernel
theorem w9_8_9_5 :
    (!st3 9 8 9 5 || L4 9 8 9 5) = true := by
  decide +kernel
theorem w9_8_9_6 :
    (!st3 9 8 9 6 || L4 9 8 9 6) = true := by
  decide +kernel
theorem w9_8_9_7 :
    (!st3 9 8 9 7 || L4 9 8 9 7) = true := by
  decide +kernel
theorem w9_8_9_8 :
    (!st3 9 8 9 8 || L4 9 8 9 8) = true := by
  decide +kernel
theorem w9_8_9_9 :
    (!st3 9 8 9 9 || L4 9 8 9 9) = true := by
  decide +kernel
theorem w9_8_9_10 :
    (!st3 9 8 9 10 || L4 9 8 9 10) = true := by
  decide +kernel
theorem w9_8_9_11 :
    (!st3 9 8 9 11 || L4 9 8 9 11) = true := by
  decide +kernel
theorem w9_8_9_12 :
    (!st3 9 8 9 12 || L4 9 8 9 12) = true := by
  decide +kernel
theorem w9_8_9_13 :
    (!st3 9 8 9 13 || L4 9 8 9 13) = true := by
  decide +kernel
theorem w9_8_9_14 :
    (!st3 9 8 9 14 || L4 9 8 9 14) = true := by
  decide +kernel
theorem w9_8_9_15 :
    (!st3 9 8 9 15 || L4 9 8 9 15) = true := by
  decide +kernel
theorem w9_8_9_16 :
    (!st3 9 8 9 16 || L4 9 8 9 16) = true := by
  decide +kernel
theorem w9_8_9_17 :
    (!st3 9 8 9 17 || L4 9 8 9 17) = true := by
  decide +kernel
theorem w9_8_9_18 :
    (!st3 9 8 9 18 || L4 9 8 9 18) = true := by
  decide +kernel
theorem w9_8_9_19 :
    (!st3 9 8 9 19 || L4 9 8 9 19) = true := by
  decide +kernel
theorem l9_8_9 : L3 9 8 9 = true :=
  allBelow_of_forall fun m hm => by
    interval_cases m
    exacts [w9_8_9_0, w9_8_9_1, w9_8_9_2, w9_8_9_3, w9_8_9_4, w9_8_9_5, w9_8_9_6, w9_8_9_7,
      w9_8_9_8, w9_8_9_9, w9_8_9_10, w9_8_9_11, w9_8_9_12, w9_8_9_13, w9_8_9_14, w9_8_9_15,
      w9_8_9_16, w9_8_9_17, w9_8_9_18, w9_8_9_19]
theorem u9_8_9 :
    (!st2 9 8 9 || L3 9 8 9) = true := by
  rw [l9_8_9, Bool.or_true]

end CertifiedZustSplitN10M05
