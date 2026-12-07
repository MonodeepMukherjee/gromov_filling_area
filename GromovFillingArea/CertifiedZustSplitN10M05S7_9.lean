/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.CertifiedZustSplitN10M05S7_8
public import Mathlib.Tactic.IntervalCases

/-! Slice `(a0, a1) = (7, 9)` of the kernel box enumeration of
`CertifiedZustSplitN10M05`. -/

@[expose] public section

namespace CertifiedZustSplitN10M05

open CertifiedBoxLP CertifiedLP CertifiedBoxWalk

set_option Elab.async false

theorem u7_9_0 :
    (!st2 7 9 0 || L3 7 9 0) = true := by
  decide +kernel
theorem u7_9_1 :
    (!st2 7 9 1 || L3 7 9 1) = true := by
  decide +kernel
theorem u7_9_2 :
    (!st2 7 9 2 || L3 7 9 2) = true := by
  decide +kernel
theorem u7_9_3 :
    (!st2 7 9 3 || L3 7 9 3) = true := by
  decide +kernel
theorem u7_9_4 :
    (!st2 7 9 4 || L3 7 9 4) = true := by
  decide +kernel
theorem u7_9_5 :
    (!st2 7 9 5 || L3 7 9 5) = true := by
  decide +kernel
theorem u7_9_6 :
    (!st2 7 9 6 || L3 7 9 6) = true := by
  decide +kernel
theorem u7_9_7 :
    (!st2 7 9 7 || L3 7 9 7) = true := by
  decide +kernel
theorem u7_9_8 :
    (!st2 7 9 8 || L3 7 9 8) = true := by
  decide +kernel
theorem u7_9_9 :
    (!st2 7 9 9 || L3 7 9 9) = true := by
  decide +kernel
theorem u7_9_10 :
    (!st2 7 9 10 || L3 7 9 10) = true := by
  decide +kernel
theorem u7_9_11 :
    (!st2 7 9 11 || L3 7 9 11) = true := by
  decide +kernel
theorem u7_9_12 :
    (!st2 7 9 12 || L3 7 9 12) = true := by
  decide +kernel
theorem u7_9_13 :
    (!st2 7 9 13 || L3 7 9 13) = true := by
  decide +kernel
theorem u7_9_14 :
    (!st2 7 9 14 || L3 7 9 14) = true := by
  decide +kernel
theorem u7_9_15 :
    (!st2 7 9 15 || L3 7 9 15) = true := by
  decide +kernel
theorem u7_9_16 :
    (!st2 7 9 16 || L3 7 9 16) = true := by
  decide +kernel
theorem u7_9_17 :
    (!st2 7 9 17 || L3 7 9 17) = true := by
  decide +kernel
theorem u7_9_18 :
    (!st2 7 9 18 || L3 7 9 18) = true := by
  decide +kernel
theorem u7_9_19 :
    (!st2 7 9 19 || L3 7 9 19) = true := by
  decide +kernel
theorem v7_9 : L2 7 9 = true :=
  allBelow_of_forall fun m hm => by
    interval_cases m
    exacts [u7_9_0, u7_9_1, u7_9_2, u7_9_3, u7_9_4, u7_9_5, u7_9_6, u7_9_7, u7_9_8, u7_9_9,
      u7_9_10, u7_9_11, u7_9_12, u7_9_13, u7_9_14, u7_9_15, u7_9_16, u7_9_17, u7_9_18,
      u7_9_19]

end CertifiedZustSplitN10M05
