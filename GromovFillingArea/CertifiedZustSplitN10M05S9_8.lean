/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.CertifiedZustSplitN10M05S9_7
public import Mathlib.Tactic.IntervalCases

/-! Slice `(a0, a1) = (9, 8)` of the kernel box enumeration of
`CertifiedZustSplitN10M05`. -/

@[expose] public section

namespace CertifiedZustSplitN10M05

open CertifiedBoxLP CertifiedLP CertifiedBoxWalk

set_option Elab.async false

theorem u9_8_0 :
    (!st2 9 8 0 || L3 9 8 0) = true := by
  decide +kernel
theorem u9_8_1 :
    (!st2 9 8 1 || L3 9 8 1) = true := by
  decide +kernel
theorem u9_8_2 :
    (!st2 9 8 2 || L3 9 8 2) = true := by
  decide +kernel
theorem u9_8_3 :
    (!st2 9 8 3 || L3 9 8 3) = true := by
  decide +kernel
theorem u9_8_4 :
    (!st2 9 8 4 || L3 9 8 4) = true := by
  decide +kernel
theorem u9_8_5 :
    (!st2 9 8 5 || L3 9 8 5) = true := by
  decide +kernel
theorem u9_8_6 :
    (!st2 9 8 6 || L3 9 8 6) = true := by
  decide +kernel
theorem u9_8_7 :
    (!st2 9 8 7 || L3 9 8 7) = true := by
  decide +kernel
theorem u9_8_8 :
    (!st2 9 8 8 || L3 9 8 8) = true := by
  decide +kernel
theorem u9_8_9 :
    (!st2 9 8 9 || L3 9 8 9) = true := by
  decide +kernel
theorem u9_8_10 :
    (!st2 9 8 10 || L3 9 8 10) = true := by
  decide +kernel
theorem u9_8_11 :
    (!st2 9 8 11 || L3 9 8 11) = true := by
  decide +kernel
theorem u9_8_12 :
    (!st2 9 8 12 || L3 9 8 12) = true := by
  decide +kernel
theorem u9_8_13 :
    (!st2 9 8 13 || L3 9 8 13) = true := by
  decide +kernel
theorem u9_8_14 :
    (!st2 9 8 14 || L3 9 8 14) = true := by
  decide +kernel
theorem u9_8_15 :
    (!st2 9 8 15 || L3 9 8 15) = true := by
  decide +kernel
theorem u9_8_16 :
    (!st2 9 8 16 || L3 9 8 16) = true := by
  decide +kernel
theorem u9_8_17 :
    (!st2 9 8 17 || L3 9 8 17) = true := by
  decide +kernel
theorem u9_8_18 :
    (!st2 9 8 18 || L3 9 8 18) = true := by
  decide +kernel
theorem u9_8_19 :
    (!st2 9 8 19 || L3 9 8 19) = true := by
  decide +kernel
theorem v9_8 : L2 9 8 = true :=
  allBelow_of_forall fun m hm => by
    interval_cases m
    exacts [u9_8_0, u9_8_1, u9_8_2, u9_8_3, u9_8_4, u9_8_5, u9_8_6, u9_8_7, u9_8_8, u9_8_9,
      u9_8_10, u9_8_11, u9_8_12, u9_8_13, u9_8_14, u9_8_15, u9_8_16, u9_8_17, u9_8_18,
      u9_8_19]

end CertifiedZustSplitN10M05
