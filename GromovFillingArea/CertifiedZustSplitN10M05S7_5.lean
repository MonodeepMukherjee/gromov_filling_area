/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.CertifiedZustSplitN10M05S6
public import Mathlib.Tactic.IntervalCases

/-! Slice `(a0, a1) = (7, 5)` of the kernel box enumeration of
`CertifiedZustSplitN10M05`. -/

@[expose] public section

namespace CertifiedZustSplitN10M05

open CertifiedBoxLP CertifiedLP CertifiedBoxWalk

set_option Elab.async false

theorem u7_5_0 :
    (!st2 7 5 0 || L3 7 5 0) = true := by
  decide +kernel
theorem u7_5_1 :
    (!st2 7 5 1 || L3 7 5 1) = true := by
  decide +kernel
theorem u7_5_2 :
    (!st2 7 5 2 || L3 7 5 2) = true := by
  decide +kernel
theorem u7_5_3 :
    (!st2 7 5 3 || L3 7 5 3) = true := by
  decide +kernel
theorem u7_5_4 :
    (!st2 7 5 4 || L3 7 5 4) = true := by
  decide +kernel
theorem u7_5_5 :
    (!st2 7 5 5 || L3 7 5 5) = true := by
  decide +kernel
theorem u7_5_6 :
    (!st2 7 5 6 || L3 7 5 6) = true := by
  decide +kernel
theorem u7_5_7 :
    (!st2 7 5 7 || L3 7 5 7) = true := by
  decide +kernel
theorem u7_5_8 :
    (!st2 7 5 8 || L3 7 5 8) = true := by
  decide +kernel
theorem u7_5_9 :
    (!st2 7 5 9 || L3 7 5 9) = true := by
  decide +kernel
theorem u7_5_10 :
    (!st2 7 5 10 || L3 7 5 10) = true := by
  decide +kernel
theorem u7_5_11 :
    (!st2 7 5 11 || L3 7 5 11) = true := by
  decide +kernel
theorem u7_5_12 :
    (!st2 7 5 12 || L3 7 5 12) = true := by
  decide +kernel
theorem u7_5_13 :
    (!st2 7 5 13 || L3 7 5 13) = true := by
  decide +kernel
theorem u7_5_14 :
    (!st2 7 5 14 || L3 7 5 14) = true := by
  decide +kernel
theorem u7_5_15 :
    (!st2 7 5 15 || L3 7 5 15) = true := by
  decide +kernel
theorem u7_5_16 :
    (!st2 7 5 16 || L3 7 5 16) = true := by
  decide +kernel
theorem u7_5_17 :
    (!st2 7 5 17 || L3 7 5 17) = true := by
  decide +kernel
theorem u7_5_18 :
    (!st2 7 5 18 || L3 7 5 18) = true := by
  decide +kernel
theorem u7_5_19 :
    (!st2 7 5 19 || L3 7 5 19) = true := by
  decide +kernel
theorem v7_5 : L2 7 5 = true :=
  allBelow_of_forall fun m hm => by
    interval_cases m
    exacts [u7_5_0, u7_5_1, u7_5_2, u7_5_3, u7_5_4, u7_5_5, u7_5_6, u7_5_7, u7_5_8, u7_5_9,
      u7_5_10, u7_5_11, u7_5_12, u7_5_13, u7_5_14, u7_5_15, u7_5_16, u7_5_17, u7_5_18,
      u7_5_19]

end CertifiedZustSplitN10M05
