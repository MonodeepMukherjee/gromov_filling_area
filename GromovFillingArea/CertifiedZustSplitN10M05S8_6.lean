/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.CertifiedZustSplitN10M05S7
public import Mathlib.Tactic.IntervalCases

/-! Slice `(a0, a1) = (8, 6)` of the kernel box enumeration of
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
theorem u8_6_4 :
    (!st2 8 6 4 || L3 8 6 4) = true := by
  decide +kernel
theorem u8_6_5 :
    (!st2 8 6 5 || L3 8 6 5) = true := by
  decide +kernel
theorem u8_6_6 :
    (!st2 8 6 6 || L3 8 6 6) = true := by
  decide +kernel
theorem u8_6_7 :
    (!st2 8 6 7 || L3 8 6 7) = true := by
  decide +kernel
theorem u8_6_8 :
    (!st2 8 6 8 || L3 8 6 8) = true := by
  decide +kernel
theorem u8_6_9 :
    (!st2 8 6 9 || L3 8 6 9) = true := by
  decide +kernel
theorem u8_6_10 :
    (!st2 8 6 10 || L3 8 6 10) = true := by
  decide +kernel
theorem u8_6_11 :
    (!st2 8 6 11 || L3 8 6 11) = true := by
  decide +kernel
theorem u8_6_12 :
    (!st2 8 6 12 || L3 8 6 12) = true := by
  decide +kernel
theorem u8_6_13 :
    (!st2 8 6 13 || L3 8 6 13) = true := by
  decide +kernel
theorem u8_6_14 :
    (!st2 8 6 14 || L3 8 6 14) = true := by
  decide +kernel
theorem u8_6_15 :
    (!st2 8 6 15 || L3 8 6 15) = true := by
  decide +kernel
theorem u8_6_16 :
    (!st2 8 6 16 || L3 8 6 16) = true := by
  decide +kernel
theorem u8_6_17 :
    (!st2 8 6 17 || L3 8 6 17) = true := by
  decide +kernel
theorem u8_6_18 :
    (!st2 8 6 18 || L3 8 6 18) = true := by
  decide +kernel
theorem u8_6_19 :
    (!st2 8 6 19 || L3 8 6 19) = true := by
  decide +kernel
theorem v8_6 : L2 8 6 = true :=
  allBelow_of_forall fun m hm => by
    interval_cases m
    exacts [u8_6_0, u8_6_1, u8_6_2, u8_6_3, u8_6_4, u8_6_5, u8_6_6, u8_6_7, u8_6_8, u8_6_9,
      u8_6_10, u8_6_11, u8_6_12, u8_6_13, u8_6_14, u8_6_15, u8_6_16, u8_6_17, u8_6_18,
      u8_6_19]

end CertifiedZustSplitN10M05
