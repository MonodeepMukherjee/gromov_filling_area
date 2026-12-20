/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.CertifiedZustSplitN10M05S7
public import Mathlib.Tactic.IntervalCases

/-! Part 0 of slice `(a0, a1) = (8, 6)` of the kernel box enumeration of
`CertifiedZustSplitN10M05`. -/

@[expose] public section

namespace CertifiedZustSplitN10M05

open CertifiedBoxLP CertifiedLP CertifiedBoxWalk

set_option Elab.async false

theorem u8_6_0 :
    (!st2 8 6 0 || L3 8 6 0) = true := by
  decide +kernel
theorem u8_6_1 :
    (!st2 8 6 1 || L3 8 6 1) = true := by
  decide +kernel
theorem u8_6_2 :
    (!st2 8 6 2 || L3 8 6 2) = true := by
  decide +kernel
theorem u8_6_3 :
    (!st2 8 6 3 || L3 8 6 3) = true := by
  decide +kernel
theorem w8_6_4_0 :
    (!st3 8 6 4 0 || L4 8 6 4 0) = true := by
  decide +kernel
theorem w8_6_4_1 :
    (!st3 8 6 4 1 || L4 8 6 4 1) = true := by
  decide +kernel
theorem w8_6_4_2 :
    (!st3 8 6 4 2 || L4 8 6 4 2) = true := by
  decide +kernel
theorem w8_6_4_3 :
    (!st3 8 6 4 3 || L4 8 6 4 3) = true := by
  decide +kernel
theorem w8_6_4_4 :
    (!st3 8 6 4 4 || L4 8 6 4 4) = true := by
  decide +kernel
theorem w8_6_4_5 :
    (!st3 8 6 4 5 || L4 8 6 4 5) = true := by
  decide +kernel
theorem w8_6_4_6 :
    (!st3 8 6 4 6 || L4 8 6 4 6) = true := by
  decide +kernel
theorem w8_6_4_7 :
    (!st3 8 6 4 7 || L4 8 6 4 7) = true := by
  decide +kernel
theorem w8_6_4_8 :
    (!st3 8 6 4 8 || L4 8 6 4 8) = true := by
  decide +kernel
theorem w8_6_4_9 :
    (!st3 8 6 4 9 || L4 8 6 4 9) = true := by
  decide +kernel
theorem w8_6_4_10 :
    (!st3 8 6 4 10 || L4 8 6 4 10) = true := by
  decide +kernel
theorem w8_6_4_11 :
    (!st3 8 6 4 11 || L4 8 6 4 11) = true := by
  decide +kernel
theorem w8_6_4_12 :
    (!st3 8 6 4 12 || L4 8 6 4 12) = true := by
  decide +kernel
theorem w8_6_4_13 :
    (!st3 8 6 4 13 || L4 8 6 4 13) = true := by
  decide +kernel
theorem w8_6_4_14 :
    (!st3 8 6 4 14 || L4 8 6 4 14) = true := by
  decide +kernel
theorem w8_6_4_15 :
    (!st3 8 6 4 15 || L4 8 6 4 15) = true := by
  decide +kernel
theorem w8_6_4_16 :
    (!st3 8 6 4 16 || L4 8 6 4 16) = true := by
  decide +kernel
theorem w8_6_4_17 :
    (!st3 8 6 4 17 || L4 8 6 4 17) = true := by
  decide +kernel
theorem w8_6_4_18 :
    (!st3 8 6 4 18 || L4 8 6 4 18) = true := by
  decide +kernel
theorem w8_6_4_19 :
    (!st3 8 6 4 19 || L4 8 6 4 19) = true := by
  decide +kernel
theorem l8_6_4 : L3 8 6 4 = true :=
  allBelow_of_forall fun m hm => by
    interval_cases m
    exacts [w8_6_4_0, w8_6_4_1, w8_6_4_2, w8_6_4_3, w8_6_4_4, w8_6_4_5, w8_6_4_6, w8_6_4_7,
      w8_6_4_8, w8_6_4_9, w8_6_4_10, w8_6_4_11, w8_6_4_12, w8_6_4_13, w8_6_4_14, w8_6_4_15,
      w8_6_4_16, w8_6_4_17, w8_6_4_18, w8_6_4_19]
theorem u8_6_4 :
    (!st2 8 6 4 || L3 8 6 4) = true := by
  rw [l8_6_4, Bool.or_true]

end CertifiedZustSplitN10M05
