/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.CertifiedZustSplitN10M05S8_6
public import Mathlib.Tactic.IntervalCases

/-! Slice `(a0, a1) = (8, 7)` of the kernel box enumeration of
`CertifiedZustSplitN10M05`. -/

@[expose] public section

namespace CertifiedZustSplitN10M05

open CertifiedBoxLP CertifiedLP CertifiedBoxWalk

set_option Elab.async false

theorem u8_7_0 :
    (!st2 8 7 0 || L3 8 7 0) = true := by
  decide +kernel
theorem u8_7_1 :
    (!st2 8 7 1 || L3 8 7 1) = true := by
  decide +kernel
theorem u8_7_2 :
    (!st2 8 7 2 || L3 8 7 2) = true := by
  decide +kernel
theorem u8_7_3 :
    (!st2 8 7 3 || L3 8 7 3) = true := by
  decide +kernel
theorem u8_7_4 :
    (!st2 8 7 4 || L3 8 7 4) = true := by
  decide +kernel
theorem u8_7_5 :
    (!st2 8 7 5 || L3 8 7 5) = true := by
  decide +kernel
theorem u8_7_6 :
    (!st2 8 7 6 || L3 8 7 6) = true := by
  decide +kernel
theorem u8_7_7 :
    (!st2 8 7 7 || L3 8 7 7) = true := by
  decide +kernel
theorem u8_7_8 :
    (!st2 8 7 8 || L3 8 7 8) = true := by
  decide +kernel
theorem u8_7_9 :
    (!st2 8 7 9 || L3 8 7 9) = true := by
  decide +kernel
theorem u8_7_10 :
    (!st2 8 7 10 || L3 8 7 10) = true := by
  decide +kernel
theorem u8_7_11 :
    (!st2 8 7 11 || L3 8 7 11) = true := by
  decide +kernel
theorem u8_7_12 :
    (!st2 8 7 12 || L3 8 7 12) = true := by
  decide +kernel
theorem u8_7_13 :
    (!st2 8 7 13 || L3 8 7 13) = true := by
  decide +kernel
theorem u8_7_14 :
    (!st2 8 7 14 || L3 8 7 14) = true := by
  decide +kernel
theorem u8_7_15 :
    (!st2 8 7 15 || L3 8 7 15) = true := by
  decide +kernel
theorem u8_7_16 :
    (!st2 8 7 16 || L3 8 7 16) = true := by
  decide +kernel
theorem u8_7_17 :
    (!st2 8 7 17 || L3 8 7 17) = true := by
  decide +kernel
theorem u8_7_18 :
    (!st2 8 7 18 || L3 8 7 18) = true := by
  decide +kernel
theorem u8_7_19 :
    (!st2 8 7 19 || L3 8 7 19) = true := by
  decide +kernel
theorem v8_7 : L2 8 7 = true :=
  allBelow_of_forall fun m hm => by
    interval_cases m
    exacts [u8_7_0, u8_7_1, u8_7_2, u8_7_3, u8_7_4, u8_7_5, u8_7_6, u8_7_7, u8_7_8, u8_7_9,
      u8_7_10, u8_7_11, u8_7_12, u8_7_13, u8_7_14, u8_7_15, u8_7_16, u8_7_17, u8_7_18,
      u8_7_19]

end CertifiedZustSplitN10M05
