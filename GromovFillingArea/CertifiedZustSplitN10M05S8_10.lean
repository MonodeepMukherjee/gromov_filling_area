/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.CertifiedZustSplitN10M05S8_9
public import Mathlib.Tactic.IntervalCases

/-! Slice `(a0, a1) = (8, 10)` of the kernel box enumeration of
`CertifiedZustSplitN10M05`. -/

@[expose] public section

namespace CertifiedZustSplitN10M05

open CertifiedBoxLP CertifiedLP CertifiedBoxWalk

set_option Elab.async false

theorem u8_10_0 :
    (!st2 8 10 0 || L3 8 10 0) = true := by
  decide +kernel
theorem u8_10_1 :
    (!st2 8 10 1 || L3 8 10 1) = true := by
  decide +kernel
theorem u8_10_2 :
    (!st2 8 10 2 || L3 8 10 2) = true := by
  decide +kernel
theorem u8_10_3 :
    (!st2 8 10 3 || L3 8 10 3) = true := by
  decide +kernel
theorem u8_10_4 :
    (!st2 8 10 4 || L3 8 10 4) = true := by
  decide +kernel
theorem u8_10_5 :
    (!st2 8 10 5 || L3 8 10 5) = true := by
  decide +kernel
theorem u8_10_6 :
    (!st2 8 10 6 || L3 8 10 6) = true := by
  decide +kernel
theorem u8_10_7 :
    (!st2 8 10 7 || L3 8 10 7) = true := by
  decide +kernel
theorem u8_10_8 :
    (!st2 8 10 8 || L3 8 10 8) = true := by
  decide +kernel
theorem u8_10_9 :
    (!st2 8 10 9 || L3 8 10 9) = true := by
  decide +kernel
theorem u8_10_10 :
    (!st2 8 10 10 || L3 8 10 10) = true := by
  decide +kernel
theorem u8_10_11 :
    (!st2 8 10 11 || L3 8 10 11) = true := by
  decide +kernel
theorem u8_10_12 :
    (!st2 8 10 12 || L3 8 10 12) = true := by
  decide +kernel
theorem u8_10_13 :
    (!st2 8 10 13 || L3 8 10 13) = true := by
  decide +kernel
theorem u8_10_14 :
    (!st2 8 10 14 || L3 8 10 14) = true := by
  decide +kernel
theorem u8_10_15 :
    (!st2 8 10 15 || L3 8 10 15) = true := by
  decide +kernel
theorem u8_10_16 :
    (!st2 8 10 16 || L3 8 10 16) = true := by
  decide +kernel
theorem u8_10_17 :
    (!st2 8 10 17 || L3 8 10 17) = true := by
  decide +kernel
theorem u8_10_18 :
    (!st2 8 10 18 || L3 8 10 18) = true := by
  decide +kernel
theorem u8_10_19 :
    (!st2 8 10 19 || L3 8 10 19) = true := by
  decide +kernel
theorem v8_10 : L2 8 10 = true :=
  allBelow_of_forall fun m hm => by
    interval_cases m
    exacts [u8_10_0, u8_10_1, u8_10_2, u8_10_3, u8_10_4, u8_10_5, u8_10_6, u8_10_7, u8_10_8,
      u8_10_9, u8_10_10, u8_10_11, u8_10_12, u8_10_13, u8_10_14, u8_10_15, u8_10_16, u8_10_17,
      u8_10_18, u8_10_19]

end CertifiedZustSplitN10M05
