/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.CertifiedZustSplitN10M05S7
public import Mathlib.Tactic.IntervalCases

/-! Part 1 of slice `(a0, a1) = (9, 10)` of the kernel box enumeration of
`CertifiedZustSplitN10M05`. -/

@[expose] public section

namespace CertifiedZustSplitN10M05

open CertifiedBoxLP CertifiedLP CertifiedBoxWalk

set_option Elab.async false

theorem u9_10_5 :
    (!st2 9 10 5 || L3 9 10 5) = true := by
  decide +kernel
theorem u9_10_6 :
    (!st2 9 10 6 || L3 9 10 6) = true := by
  decide +kernel
theorem u9_10_7 :
    (!st2 9 10 7 || L3 9 10 7) = true := by
  decide +kernel
theorem w9_10_8_0 :
    (!st3 9 10 8 0 || L4 9 10 8 0) = true := by
  decide +kernel
theorem w9_10_8_1 :
    (!st3 9 10 8 1 || L4 9 10 8 1) = true := by
  decide +kernel
theorem w9_10_8_2 :
    (!st3 9 10 8 2 || L4 9 10 8 2) = true := by
  decide +kernel
theorem w9_10_8_3 :
    (!st3 9 10 8 3 || L4 9 10 8 3) = true := by
  decide +kernel
theorem w9_10_8_4 :
    (!st3 9 10 8 4 || L4 9 10 8 4) = true := by
  decide +kernel
theorem w9_10_8_5 :
    (!st3 9 10 8 5 || L4 9 10 8 5) = true := by
  decide +kernel
theorem w9_10_8_6 :
    (!st3 9 10 8 6 || L4 9 10 8 6) = true := by
  decide +kernel
theorem w9_10_8_7 :
    (!st3 9 10 8 7 || L4 9 10 8 7) = true := by
  decide +kernel
theorem w9_10_8_8 :
    (!st3 9 10 8 8 || L4 9 10 8 8) = true := by
  decide +kernel
theorem w9_10_8_9 :
    (!st3 9 10 8 9 || L4 9 10 8 9) = true := by
  decide +kernel
theorem w9_10_8_10 :
    (!st3 9 10 8 10 || L4 9 10 8 10) = true := by
  decide +kernel
theorem w9_10_8_11 :
    (!st3 9 10 8 11 || L4 9 10 8 11) = true := by
  decide +kernel
theorem w9_10_8_12 :
    (!st3 9 10 8 12 || L4 9 10 8 12) = true := by
  decide +kernel
theorem w9_10_8_13 :
    (!st3 9 10 8 13 || L4 9 10 8 13) = true := by
  decide +kernel
theorem w9_10_8_14 :
    (!st3 9 10 8 14 || L4 9 10 8 14) = true := by
  decide +kernel
theorem w9_10_8_15 :
    (!st3 9 10 8 15 || L4 9 10 8 15) = true := by
  decide +kernel
theorem w9_10_8_16 :
    (!st3 9 10 8 16 || L4 9 10 8 16) = true := by
  decide +kernel
theorem w9_10_8_17 :
    (!st3 9 10 8 17 || L4 9 10 8 17) = true := by
  decide +kernel
theorem w9_10_8_18 :
    (!st3 9 10 8 18 || L4 9 10 8 18) = true := by
  decide +kernel
theorem w9_10_8_19 :
    (!st3 9 10 8 19 || L4 9 10 8 19) = true := by
  decide +kernel
theorem l9_10_8 : L3 9 10 8 = true :=
  allBelow_of_forall fun m hm => by
    interval_cases m
    exacts [w9_10_8_0, w9_10_8_1, w9_10_8_2, w9_10_8_3, w9_10_8_4, w9_10_8_5, w9_10_8_6,
      w9_10_8_7, w9_10_8_8, w9_10_8_9, w9_10_8_10, w9_10_8_11, w9_10_8_12, w9_10_8_13,
      w9_10_8_14, w9_10_8_15, w9_10_8_16, w9_10_8_17, w9_10_8_18, w9_10_8_19]
theorem u9_10_8 :
    (!st2 9 10 8 || L3 9 10 8) = true := by
  rw [l9_10_8, Bool.or_true]
theorem w9_10_9_0 :
    (!st3 9 10 9 0 || L4 9 10 9 0) = true := by
  decide +kernel
theorem w9_10_9_1 :
    (!st3 9 10 9 1 || L4 9 10 9 1) = true := by
  decide +kernel
theorem w9_10_9_2 :
    (!st3 9 10 9 2 || L4 9 10 9 2) = true := by
  decide +kernel
theorem w9_10_9_3 :
    (!st3 9 10 9 3 || L4 9 10 9 3) = true := by
  decide +kernel
theorem w9_10_9_4 :
    (!st3 9 10 9 4 || L4 9 10 9 4) = true := by
  decide +kernel
theorem w9_10_9_5 :
    (!st3 9 10 9 5 || L4 9 10 9 5) = true := by
  decide +kernel
theorem w9_10_9_6 :
    (!st3 9 10 9 6 || L4 9 10 9 6) = true := by
  decide +kernel
theorem w9_10_9_7 :
    (!st3 9 10 9 7 || L4 9 10 9 7) = true := by
  decide +kernel
theorem w9_10_9_8 :
    (!st3 9 10 9 8 || L4 9 10 9 8) = true := by
  decide +kernel
theorem w9_10_9_9 :
    (!st3 9 10 9 9 || L4 9 10 9 9) = true := by
  decide +kernel
theorem w9_10_9_10 :
    (!st3 9 10 9 10 || L4 9 10 9 10) = true := by
  decide +kernel
theorem w9_10_9_11 :
    (!st3 9 10 9 11 || L4 9 10 9 11) = true := by
  decide +kernel
theorem w9_10_9_12 :
    (!st3 9 10 9 12 || L4 9 10 9 12) = true := by
  decide +kernel
theorem w9_10_9_13 :
    (!st3 9 10 9 13 || L4 9 10 9 13) = true := by
  decide +kernel
theorem w9_10_9_14 :
    (!st3 9 10 9 14 || L4 9 10 9 14) = true := by
  decide +kernel
theorem w9_10_9_15 :
    (!st3 9 10 9 15 || L4 9 10 9 15) = true := by
  decide +kernel
theorem w9_10_9_16 :
    (!st3 9 10 9 16 || L4 9 10 9 16) = true := by
  decide +kernel
theorem w9_10_9_17 :
    (!st3 9 10 9 17 || L4 9 10 9 17) = true := by
  decide +kernel
theorem w9_10_9_18 :
    (!st3 9 10 9 18 || L4 9 10 9 18) = true := by
  decide +kernel
theorem w9_10_9_19 :
    (!st3 9 10 9 19 || L4 9 10 9 19) = true := by
  decide +kernel
theorem l9_10_9 : L3 9 10 9 = true :=
  allBelow_of_forall fun m hm => by
    interval_cases m
    exacts [w9_10_9_0, w9_10_9_1, w9_10_9_2, w9_10_9_3, w9_10_9_4, w9_10_9_5, w9_10_9_6,
      w9_10_9_7, w9_10_9_8, w9_10_9_9, w9_10_9_10, w9_10_9_11, w9_10_9_12, w9_10_9_13,
      w9_10_9_14, w9_10_9_15, w9_10_9_16, w9_10_9_17, w9_10_9_18, w9_10_9_19]
theorem u9_10_9 :
    (!st2 9 10 9 || L3 9 10 9) = true := by
  rw [l9_10_9, Bool.or_true]

end CertifiedZustSplitN10M05
