/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.CertifiedZustSplitN10M05S8
public import GromovFillingArea.CertifiedZustSplitN10M05S9_7
public import GromovFillingArea.CertifiedZustSplitN10M05S9_8
public import GromovFillingArea.CertifiedZustSplitN10M05S9_9
public import GromovFillingArea.CertifiedZustSplitN10M05S9_10
public import GromovFillingArea.CertifiedZustSplitN10M05S9_11
public import Mathlib.Tactic.IntervalCases

/-! Slice `a0 = 9` of the kernel box enumeration of `CertifiedZustSplitN10M05`: one kernel
`decide` per surviving `(a0, a1, a2)`, checked sequentially (`Elab.async`
off) so that only one kernel evaluation is live at a time. -/

@[expose] public section

namespace CertifiedZustSplitN10M05

open CertifiedBoxLP CertifiedLP CertifiedBoxWalk

set_option Elab.async false

theorem t9_0 : (!st1 9 0 || L2 9 0) = true := by
  decide +kernel
theorem t9_1 : (!st1 9 1 || L2 9 1) = true := by
  decide +kernel
theorem t9_2 : (!st1 9 2 || L2 9 2) = true := by
  decide +kernel
theorem t9_3 : (!st1 9 3 || L2 9 3) = true := by
  decide +kernel
theorem t9_4 : (!st1 9 4 || L2 9 4) = true := by
  decide +kernel
theorem t9_5 : (!st1 9 5 || L2 9 5) = true := by
  decide +kernel
theorem t9_6 : (!st1 9 6 || L2 9 6) = true := by
  decide +kernel
theorem t9_7 : (!st1 9 7 || L2 9 7) = true := by
  rw [v9_7, Bool.or_true]
theorem t9_8 : (!st1 9 8 || L2 9 8) = true := by
  rw [v9_8, Bool.or_true]
theorem t9_9 : (!st1 9 9 || L2 9 9) = true := by
  rw [v9_9, Bool.or_true]
theorem t9_10 : (!st1 9 10 || L2 9 10) = true := by
  rw [v9_10, Bool.or_true]
theorem t9_11 : (!st1 9 11 || L2 9 11) = true := by
  rw [v9_11, Bool.or_true]
theorem t9_12 : (!st1 9 12 || L2 9 12) = true := by
  decide +kernel
theorem t9_13 : (!st1 9 13 || L2 9 13) = true := by
  decide +kernel
theorem t9_14 : (!st1 9 14 || L2 9 14) = true := by
  decide +kernel
theorem t9_15 : (!st1 9 15 || L2 9 15) = true := by
  decide +kernel
theorem t9_16 : (!st1 9 16 || L2 9 16) = true := by
  decide +kernel
theorem t9_17 : (!st1 9 17 || L2 9 17) = true := by
  decide +kernel
theorem t9_18 : (!st1 9 18 || L2 9 18) = true := by
  decide +kernel
theorem t9_19 : (!st1 9 19 || L2 9 19) = true := by
  decide +kernel

theorem c9 : L1 9 = true :=
  allBelow_of_forall fun m hm => by
    interval_cases m
    exacts [t9_0, t9_1, t9_2, t9_3, t9_4, t9_5, t9_6, t9_7, t9_8, t9_9, t9_10, t9_11, t9_12,
      t9_13, t9_14, t9_15, t9_16, t9_17, t9_18, t9_19]

end CertifiedZustSplitN10M05
