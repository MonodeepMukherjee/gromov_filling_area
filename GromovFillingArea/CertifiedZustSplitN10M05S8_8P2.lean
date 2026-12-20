/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.CertifiedZustSplitN10M05S7
public import Mathlib.Tactic.IntervalCases

/-! Part 2 of slice `(a0, a1) = (8, 8)` of the kernel box enumeration of
`CertifiedZustSplitN10M05`. -/

@[expose] public section

namespace CertifiedZustSplitN10M05

open CertifiedBoxLP CertifiedLP CertifiedBoxWalk

set_option Elab.async false

theorem w8_8_10_0 :
    (!st3 8 8 10 0 || L4 8 8 10 0) = true := by
  decide +kernel
theorem w8_8_10_1 :
    (!st3 8 8 10 1 || L4 8 8 10 1) = true := by
  decide +kernel
theorem w8_8_10_2 :
    (!st3 8 8 10 2 || L4 8 8 10 2) = true := by
  decide +kernel
theorem w8_8_10_3 :
    (!st3 8 8 10 3 || L4 8 8 10 3) = true := by
  decide +kernel
theorem w8_8_10_4 :
    (!st3 8 8 10 4 || L4 8 8 10 4) = true := by
  decide +kernel
theorem w8_8_10_5 :
    (!st3 8 8 10 5 || L4 8 8 10 5) = true := by
  decide +kernel
theorem w8_8_10_6 :
    (!st3 8 8 10 6 || L4 8 8 10 6) = true := by
  decide +kernel
theorem w8_8_10_7 :
    (!st3 8 8 10 7 || L4 8 8 10 7) = true := by
  decide +kernel
theorem w8_8_10_8 :
    (!st3 8 8 10 8 || L4 8 8 10 8) = true := by
  decide +kernel
theorem w8_8_10_9 :
    (!st3 8 8 10 9 || L4 8 8 10 9) = true := by
  decide +kernel
theorem w8_8_10_10 :
    (!st3 8 8 10 10 || L4 8 8 10 10) = true := by
  decide +kernel
theorem w8_8_10_11 :
    (!st3 8 8 10 11 || L4 8 8 10 11) = true := by
  decide +kernel
theorem w8_8_10_12 :
    (!st3 8 8 10 12 || L4 8 8 10 12) = true := by
  decide +kernel
theorem w8_8_10_13 :
    (!st3 8 8 10 13 || L4 8 8 10 13) = true := by
  decide +kernel
theorem w8_8_10_14 :
    (!st3 8 8 10 14 || L4 8 8 10 14) = true := by
  decide +kernel
theorem w8_8_10_15 :
    (!st3 8 8 10 15 || L4 8 8 10 15) = true := by
  decide +kernel
theorem w8_8_10_16 :
    (!st3 8 8 10 16 || L4 8 8 10 16) = true := by
  decide +kernel
theorem w8_8_10_17 :
    (!st3 8 8 10 17 || L4 8 8 10 17) = true := by
  decide +kernel
theorem w8_8_10_18 :
    (!st3 8 8 10 18 || L4 8 8 10 18) = true := by
  decide +kernel
theorem w8_8_10_19 :
    (!st3 8 8 10 19 || L4 8 8 10 19) = true := by
  decide +kernel
theorem l8_8_10 : L3 8 8 10 = true :=
  allBelow_of_forall fun m hm => by
    interval_cases m
    exacts [w8_8_10_0, w8_8_10_1, w8_8_10_2, w8_8_10_3, w8_8_10_4, w8_8_10_5, w8_8_10_6,
      w8_8_10_7, w8_8_10_8, w8_8_10_9, w8_8_10_10, w8_8_10_11, w8_8_10_12, w8_8_10_13,
      w8_8_10_14, w8_8_10_15, w8_8_10_16, w8_8_10_17, w8_8_10_18, w8_8_10_19]
theorem u8_8_10 :
    (!st2 8 8 10 || L3 8 8 10) = true := by
  rw [l8_8_10, Bool.or_true]
theorem u8_8_11 :
    (!st2 8 8 11 || L3 8 8 11) = true := by
  decide +kernel
theorem u8_8_12 :
    (!st2 8 8 12 || L3 8 8 12) = true := by
  decide +kernel
theorem u8_8_13 :
    (!st2 8 8 13 || L3 8 8 13) = true := by
  decide +kernel
theorem u8_8_14 :
    (!st2 8 8 14 || L3 8 8 14) = true := by
  decide +kernel

end CertifiedZustSplitN10M05
