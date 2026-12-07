/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.CertifiedZustSplitN10M05Data
public import Mathlib.Tactic.IntervalCases

/-! Slice `a0 = 0` of the kernel box enumeration of `CertifiedZustSplitN10M05`: one kernel
`decide` per surviving `(a0, a1, a2)`, checked sequentially (`Elab.async`
off) so that only one kernel evaluation is live at a time. -/

@[expose] public section

namespace CertifiedZustSplitN10M05

open CertifiedBoxLP CertifiedLP CertifiedBoxWalk

set_option Elab.async false

theorem t0_0 : (!st1 0 0 || L2 0 0) = true := by
  decide +kernel
theorem u0_1_0 :
    (!st2 0 1 0 || L3 0 1 0) = true := by
  decide +kernel
theorem u0_1_1 :
    (!st2 0 1 1 || L3 0 1 1) = true := by
  decide +kernel
theorem u0_1_2 :
    (!st2 0 1 2 || L3 0 1 2) = true := by
  decide +kernel
theorem u0_1_3 :
    (!st2 0 1 3 || L3 0 1 3) = true := by
  decide +kernel
theorem u0_1_4 :
    (!st2 0 1 4 || L3 0 1 4) = true := by
  decide +kernel
theorem u0_1_5 :
    (!st2 0 1 5 || L3 0 1 5) = true := by
  decide +kernel
theorem u0_1_6 :
    (!st2 0 1 6 || L3 0 1 6) = true := by
  decide +kernel
theorem u0_1_7 :
    (!st2 0 1 7 || L3 0 1 7) = true := by
  decide +kernel
theorem u0_1_8 :
    (!st2 0 1 8 || L3 0 1 8) = true := by
  decide +kernel
theorem u0_1_9 :
    (!st2 0 1 9 || L3 0 1 9) = true := by
  decide +kernel
theorem u0_1_10 :
    (!st2 0 1 10 || L3 0 1 10) = true := by
  decide +kernel
theorem u0_1_11 :
    (!st2 0 1 11 || L3 0 1 11) = true := by
  decide +kernel
theorem u0_1_12 :
    (!st2 0 1 12 || L3 0 1 12) = true := by
  decide +kernel
theorem u0_1_13 :
    (!st2 0 1 13 || L3 0 1 13) = true := by
  decide +kernel
theorem u0_1_14 :
    (!st2 0 1 14 || L3 0 1 14) = true := by
  decide +kernel
theorem u0_1_15 :
    (!st2 0 1 15 || L3 0 1 15) = true := by
  decide +kernel
theorem u0_1_16 :
    (!st2 0 1 16 || L3 0 1 16) = true := by
  decide +kernel
theorem u0_1_17 :
    (!st2 0 1 17 || L3 0 1 17) = true := by
  decide +kernel
theorem u0_1_18 :
    (!st2 0 1 18 || L3 0 1 18) = true := by
  decide +kernel
theorem u0_1_19 :
    (!st2 0 1 19 || L3 0 1 19) = true := by
  decide +kernel
theorem v0_1 : L2 0 1 = true :=
  allBelow_of_forall fun m hm => by
    interval_cases m
    exacts [u0_1_0, u0_1_1, u0_1_2, u0_1_3, u0_1_4, u0_1_5, u0_1_6, u0_1_7, u0_1_8, u0_1_9,
      u0_1_10, u0_1_11, u0_1_12, u0_1_13, u0_1_14, u0_1_15, u0_1_16, u0_1_17, u0_1_18,
      u0_1_19]
theorem t0_1 : (!st1 0 1 || L2 0 1) = true := by
  rw [v0_1, Bool.or_true]
theorem u0_2_0 :
    (!st2 0 2 0 || L3 0 2 0) = true := by
  decide +kernel
theorem u0_2_1 :
    (!st2 0 2 1 || L3 0 2 1) = true := by
  decide +kernel
theorem u0_2_2 :
    (!st2 0 2 2 || L3 0 2 2) = true := by
  decide +kernel
theorem u0_2_3 :
    (!st2 0 2 3 || L3 0 2 3) = true := by
  decide +kernel
theorem u0_2_4 :
    (!st2 0 2 4 || L3 0 2 4) = true := by
  decide +kernel
theorem u0_2_5 :
    (!st2 0 2 5 || L3 0 2 5) = true := by
  decide +kernel
theorem u0_2_6 :
    (!st2 0 2 6 || L3 0 2 6) = true := by
  decide +kernel
theorem u0_2_7 :
    (!st2 0 2 7 || L3 0 2 7) = true := by
  decide +kernel
theorem u0_2_8 :
    (!st2 0 2 8 || L3 0 2 8) = true := by
  decide +kernel
theorem u0_2_9 :
    (!st2 0 2 9 || L3 0 2 9) = true := by
  decide +kernel
theorem u0_2_10 :
    (!st2 0 2 10 || L3 0 2 10) = true := by
  decide +kernel
theorem u0_2_11 :
    (!st2 0 2 11 || L3 0 2 11) = true := by
  decide +kernel
theorem u0_2_12 :
    (!st2 0 2 12 || L3 0 2 12) = true := by
  decide +kernel
theorem u0_2_13 :
    (!st2 0 2 13 || L3 0 2 13) = true := by
  decide +kernel
theorem u0_2_14 :
    (!st2 0 2 14 || L3 0 2 14) = true := by
  decide +kernel
theorem u0_2_15 :
    (!st2 0 2 15 || L3 0 2 15) = true := by
  decide +kernel
theorem u0_2_16 :
    (!st2 0 2 16 || L3 0 2 16) = true := by
  decide +kernel
theorem u0_2_17 :
    (!st2 0 2 17 || L3 0 2 17) = true := by
  decide +kernel
theorem u0_2_18 :
    (!st2 0 2 18 || L3 0 2 18) = true := by
  decide +kernel
theorem u0_2_19 :
    (!st2 0 2 19 || L3 0 2 19) = true := by
  decide +kernel
theorem v0_2 : L2 0 2 = true :=
  allBelow_of_forall fun m hm => by
    interval_cases m
    exacts [u0_2_0, u0_2_1, u0_2_2, u0_2_3, u0_2_4, u0_2_5, u0_2_6, u0_2_7, u0_2_8, u0_2_9,
      u0_2_10, u0_2_11, u0_2_12, u0_2_13, u0_2_14, u0_2_15, u0_2_16, u0_2_17, u0_2_18,
      u0_2_19]
theorem t0_2 : (!st1 0 2 || L2 0 2) = true := by
  rw [v0_2, Bool.or_true]
theorem t0_3 : (!st1 0 3 || L2 0 3) = true := by
  decide +kernel
theorem t0_4 : (!st1 0 4 || L2 0 4) = true := by
  decide +kernel
theorem t0_5 : (!st1 0 5 || L2 0 5) = true := by
  decide +kernel
theorem t0_6 : (!st1 0 6 || L2 0 6) = true := by
  decide +kernel
theorem t0_7 : (!st1 0 7 || L2 0 7) = true := by
  decide +kernel
theorem t0_8 : (!st1 0 8 || L2 0 8) = true := by
  decide +kernel
theorem t0_9 : (!st1 0 9 || L2 0 9) = true := by
  decide +kernel
theorem t0_10 : (!st1 0 10 || L2 0 10) = true := by
  decide +kernel
theorem t0_11 : (!st1 0 11 || L2 0 11) = true := by
  decide +kernel
theorem t0_12 : (!st1 0 12 || L2 0 12) = true := by
  decide +kernel
theorem t0_13 : (!st1 0 13 || L2 0 13) = true := by
  decide +kernel
theorem t0_14 : (!st1 0 14 || L2 0 14) = true := by
  decide +kernel
theorem t0_15 : (!st1 0 15 || L2 0 15) = true := by
  decide +kernel
theorem t0_16 : (!st1 0 16 || L2 0 16) = true := by
  decide +kernel
theorem t0_17 : (!st1 0 17 || L2 0 17) = true := by
  decide +kernel
theorem t0_18 : (!st1 0 18 || L2 0 18) = true := by
  decide +kernel
theorem t0_19 : (!st1 0 19 || L2 0 19) = true := by
  decide +kernel

theorem c0 : L1 0 = true :=
  allBelow_of_forall fun m hm => by
    interval_cases m
    exacts [t0_0, t0_1, t0_2, t0_3, t0_4, t0_5, t0_6, t0_7, t0_8, t0_9, t0_10, t0_11, t0_12,
      t0_13, t0_14, t0_15, t0_16, t0_17, t0_18, t0_19]

end CertifiedZustSplitN10M05
