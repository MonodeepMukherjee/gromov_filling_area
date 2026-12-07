/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.CertifiedZustSplitN10M05S7_9
public import Mathlib.Tactic.IntervalCases

/-! Slice `a0 = 7` of the kernel box enumeration of `CertifiedZustSplitN10M05`: one kernel
`decide` per surviving `(a0, a1, a2)`, checked sequentially (`Elab.async`
off) so that only one kernel evaluation is live at a time. -/

@[expose] public section

namespace CertifiedZustSplitN10M05

open CertifiedBoxLP CertifiedLP CertifiedBoxWalk

set_option Elab.async false

theorem t7_0 : (!st1 7 0 || L2 7 0) = true := by
  decide +kernel
theorem t7_1 : (!st1 7 1 || L2 7 1) = true := by
  decide +kernel
theorem t7_2 : (!st1 7 2 || L2 7 2) = true := by
  decide +kernel
theorem t7_3 : (!st1 7 3 || L2 7 3) = true := by
  decide +kernel
theorem t7_4 : (!st1 7 4 || L2 7 4) = true := by
  decide +kernel
theorem t7_5 : (!st1 7 5 || L2 7 5) = true := by
  rw [v7_5, Bool.or_true]
theorem t7_6 : (!st1 7 6 || L2 7 6) = true := by
  rw [v7_6, Bool.or_true]
theorem t7_7 : (!st1 7 7 || L2 7 7) = true := by
  rw [v7_7, Bool.or_true]
theorem t7_8 : (!st1 7 8 || L2 7 8) = true := by
  rw [v7_8, Bool.or_true]
theorem t7_9 : (!st1 7 9 || L2 7 9) = true := by
  rw [v7_9, Bool.or_true]
theorem t7_10 : (!st1 7 10 || L2 7 10) = true := by
  decide +kernel
theorem t7_11 : (!st1 7 11 || L2 7 11) = true := by
  decide +kernel
theorem t7_12 : (!st1 7 12 || L2 7 12) = true := by
  decide +kernel
theorem t7_13 : (!st1 7 13 || L2 7 13) = true := by
  decide +kernel
theorem t7_14 : (!st1 7 14 || L2 7 14) = true := by
  decide +kernel
theorem t7_15 : (!st1 7 15 || L2 7 15) = true := by
  decide +kernel
theorem t7_16 : (!st1 7 16 || L2 7 16) = true := by
  decide +kernel
theorem t7_17 : (!st1 7 17 || L2 7 17) = true := by
  decide +kernel
theorem t7_18 : (!st1 7 18 || L2 7 18) = true := by
  decide +kernel
theorem t7_19 : (!st1 7 19 || L2 7 19) = true := by
  decide +kernel

theorem c7 : L1 7 = true :=
  allBelow_of_forall fun m hm => by
    interval_cases m
    exacts [t7_0, t7_1, t7_2, t7_3, t7_4, t7_5, t7_6, t7_7, t7_8, t7_9, t7_10, t7_11, t7_12,
      t7_13, t7_14, t7_15, t7_16, t7_17, t7_18, t7_19]

end CertifiedZustSplitN10M05
