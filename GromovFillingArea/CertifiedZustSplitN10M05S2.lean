/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.CertifiedZustSplitN10M05S1
public import Mathlib.Tactic.IntervalCases

/-! Slice `a0 = 2` of the kernel box enumeration of `CertifiedZustSplitN10M05`: one kernel
`decide` per surviving `(a0, a1, a2)`, checked sequentially (`Elab.async`
off) so that only one kernel evaluation is live at a time. -/

@[expose] public section

namespace CertifiedZustSplitN10M05

open CertifiedBoxLP CertifiedLP CertifiedBoxWalk

set_option Elab.async false

theorem u2_0_0 :
    (!st2 2 0 0 || L3 2 0 0) = true := by
  decide +kernel
theorem u2_0_1 :
    (!st2 2 0 1 || L3 2 0 1) = true := by
  decide +kernel
theorem u2_0_2 :
    (!st2 2 0 2 || L3 2 0 2) = true := by
  decide +kernel
theorem u2_0_3 :
    (!st2 2 0 3 || L3 2 0 3) = true := by
  decide +kernel
theorem u2_0_4 :
    (!st2 2 0 4 || L3 2 0 4) = true := by
  decide +kernel
theorem u2_0_5 :
    (!st2 2 0 5 || L3 2 0 5) = true := by
  decide +kernel
theorem u2_0_6 :
    (!st2 2 0 6 || L3 2 0 6) = true := by
  decide +kernel
theorem u2_0_7 :
    (!st2 2 0 7 || L3 2 0 7) = true := by
  decide +kernel
theorem u2_0_8 :
    (!st2 2 0 8 || L3 2 0 8) = true := by
  decide +kernel
theorem u2_0_9 :
    (!st2 2 0 9 || L3 2 0 9) = true := by
  decide +kernel
theorem u2_0_10 :
    (!st2 2 0 10 || L3 2 0 10) = true := by
  decide +kernel
theorem u2_0_11 :
    (!st2 2 0 11 || L3 2 0 11) = true := by
  decide +kernel
theorem u2_0_12 :
    (!st2 2 0 12 || L3 2 0 12) = true := by
  decide +kernel
theorem u2_0_13 :
    (!st2 2 0 13 || L3 2 0 13) = true := by
  decide +kernel
theorem u2_0_14 :
    (!st2 2 0 14 || L3 2 0 14) = true := by
  decide +kernel
theorem u2_0_15 :
    (!st2 2 0 15 || L3 2 0 15) = true := by
  decide +kernel
theorem u2_0_16 :
    (!st2 2 0 16 || L3 2 0 16) = true := by
  decide +kernel
theorem u2_0_17 :
    (!st2 2 0 17 || L3 2 0 17) = true := by
  decide +kernel
theorem u2_0_18 :
    (!st2 2 0 18 || L3 2 0 18) = true := by
  decide +kernel
theorem u2_0_19 :
    (!st2 2 0 19 || L3 2 0 19) = true := by
  decide +kernel
theorem v2_0 : L2 2 0 = true :=
  allBelow_of_forall fun m hm => by
    interval_cases m
    exacts [u2_0_0, u2_0_1, u2_0_2, u2_0_3, u2_0_4, u2_0_5, u2_0_6, u2_0_7, u2_0_8, u2_0_9,
      u2_0_10, u2_0_11, u2_0_12, u2_0_13, u2_0_14, u2_0_15, u2_0_16, u2_0_17, u2_0_18,
      u2_0_19]
theorem t2_0 : (!st1 2 0 || L2 2 0) = true := by
  rw [v2_0, Bool.or_true]
theorem u2_1_0 :
    (!st2 2 1 0 || L3 2 1 0) = true := by
  decide +kernel
theorem u2_1_1 :
    (!st2 2 1 1 || L3 2 1 1) = true := by
  decide +kernel
theorem u2_1_2 :
    (!st2 2 1 2 || L3 2 1 2) = true := by
  decide +kernel
theorem u2_1_3 :
    (!st2 2 1 3 || L3 2 1 3) = true := by
  decide +kernel
theorem u2_1_4 :
    (!st2 2 1 4 || L3 2 1 4) = true := by
  decide +kernel
theorem u2_1_5 :
    (!st2 2 1 5 || L3 2 1 5) = true := by
  decide +kernel
theorem u2_1_6 :
    (!st2 2 1 6 || L3 2 1 6) = true := by
  decide +kernel
theorem u2_1_7 :
    (!st2 2 1 7 || L3 2 1 7) = true := by
  decide +kernel
theorem u2_1_8 :
    (!st2 2 1 8 || L3 2 1 8) = true := by
  decide +kernel
theorem u2_1_9 :
    (!st2 2 1 9 || L3 2 1 9) = true := by
  decide +kernel
theorem u2_1_10 :
    (!st2 2 1 10 || L3 2 1 10) = true := by
  decide +kernel
theorem u2_1_11 :
    (!st2 2 1 11 || L3 2 1 11) = true := by
  decide +kernel
theorem u2_1_12 :
    (!st2 2 1 12 || L3 2 1 12) = true := by
  decide +kernel
theorem u2_1_13 :
    (!st2 2 1 13 || L3 2 1 13) = true := by
  decide +kernel
theorem u2_1_14 :
    (!st2 2 1 14 || L3 2 1 14) = true := by
  decide +kernel
theorem u2_1_15 :
    (!st2 2 1 15 || L3 2 1 15) = true := by
  decide +kernel
theorem u2_1_16 :
    (!st2 2 1 16 || L3 2 1 16) = true := by
  decide +kernel
theorem u2_1_17 :
    (!st2 2 1 17 || L3 2 1 17) = true := by
  decide +kernel
theorem u2_1_18 :
    (!st2 2 1 18 || L3 2 1 18) = true := by
  decide +kernel
theorem u2_1_19 :
    (!st2 2 1 19 || L3 2 1 19) = true := by
  decide +kernel
theorem v2_1 : L2 2 1 = true :=
  allBelow_of_forall fun m hm => by
    interval_cases m
    exacts [u2_1_0, u2_1_1, u2_1_2, u2_1_3, u2_1_4, u2_1_5, u2_1_6, u2_1_7, u2_1_8, u2_1_9,
      u2_1_10, u2_1_11, u2_1_12, u2_1_13, u2_1_14, u2_1_15, u2_1_16, u2_1_17, u2_1_18,
      u2_1_19]
theorem t2_1 : (!st1 2 1 || L2 2 1) = true := by
  rw [v2_1, Bool.or_true]
theorem u2_2_0 :
    (!st2 2 2 0 || L3 2 2 0) = true := by
  decide +kernel
theorem u2_2_1 :
    (!st2 2 2 1 || L3 2 2 1) = true := by
  decide +kernel
theorem u2_2_2 :
    (!st2 2 2 2 || L3 2 2 2) = true := by
  decide +kernel
theorem u2_2_3 :
    (!st2 2 2 3 || L3 2 2 3) = true := by
  decide +kernel
theorem u2_2_4 :
    (!st2 2 2 4 || L3 2 2 4) = true := by
  decide +kernel
theorem u2_2_5 :
    (!st2 2 2 5 || L3 2 2 5) = true := by
  decide +kernel
theorem u2_2_6 :
    (!st2 2 2 6 || L3 2 2 6) = true := by
  decide +kernel
theorem u2_2_7 :
    (!st2 2 2 7 || L3 2 2 7) = true := by
  decide +kernel
theorem u2_2_8 :
    (!st2 2 2 8 || L3 2 2 8) = true := by
  decide +kernel
theorem u2_2_9 :
    (!st2 2 2 9 || L3 2 2 9) = true := by
  decide +kernel
theorem u2_2_10 :
    (!st2 2 2 10 || L3 2 2 10) = true := by
  decide +kernel
theorem u2_2_11 :
    (!st2 2 2 11 || L3 2 2 11) = true := by
  decide +kernel
theorem u2_2_12 :
    (!st2 2 2 12 || L3 2 2 12) = true := by
  decide +kernel
theorem u2_2_13 :
    (!st2 2 2 13 || L3 2 2 13) = true := by
  decide +kernel
theorem u2_2_14 :
    (!st2 2 2 14 || L3 2 2 14) = true := by
  decide +kernel
theorem u2_2_15 :
    (!st2 2 2 15 || L3 2 2 15) = true := by
  decide +kernel
theorem u2_2_16 :
    (!st2 2 2 16 || L3 2 2 16) = true := by
  decide +kernel
theorem u2_2_17 :
    (!st2 2 2 17 || L3 2 2 17) = true := by
  decide +kernel
theorem u2_2_18 :
    (!st2 2 2 18 || L3 2 2 18) = true := by
  decide +kernel
theorem u2_2_19 :
    (!st2 2 2 19 || L3 2 2 19) = true := by
  decide +kernel
theorem v2_2 : L2 2 2 = true :=
  allBelow_of_forall fun m hm => by
    interval_cases m
    exacts [u2_2_0, u2_2_1, u2_2_2, u2_2_3, u2_2_4, u2_2_5, u2_2_6, u2_2_7, u2_2_8, u2_2_9,
      u2_2_10, u2_2_11, u2_2_12, u2_2_13, u2_2_14, u2_2_15, u2_2_16, u2_2_17, u2_2_18,
      u2_2_19]
theorem t2_2 : (!st1 2 2 || L2 2 2) = true := by
  rw [v2_2, Bool.or_true]
theorem u2_3_0 :
    (!st2 2 3 0 || L3 2 3 0) = true := by
  decide +kernel
theorem u2_3_1 :
    (!st2 2 3 1 || L3 2 3 1) = true := by
  decide +kernel
theorem u2_3_2 :
    (!st2 2 3 2 || L3 2 3 2) = true := by
  decide +kernel
theorem u2_3_3 :
    (!st2 2 3 3 || L3 2 3 3) = true := by
  decide +kernel
theorem u2_3_4 :
    (!st2 2 3 4 || L3 2 3 4) = true := by
  decide +kernel
theorem u2_3_5 :
    (!st2 2 3 5 || L3 2 3 5) = true := by
  decide +kernel
theorem u2_3_6 :
    (!st2 2 3 6 || L3 2 3 6) = true := by
  decide +kernel
theorem u2_3_7 :
    (!st2 2 3 7 || L3 2 3 7) = true := by
  decide +kernel
theorem u2_3_8 :
    (!st2 2 3 8 || L3 2 3 8) = true := by
  decide +kernel
theorem u2_3_9 :
    (!st2 2 3 9 || L3 2 3 9) = true := by
  decide +kernel
theorem u2_3_10 :
    (!st2 2 3 10 || L3 2 3 10) = true := by
  decide +kernel
theorem u2_3_11 :
    (!st2 2 3 11 || L3 2 3 11) = true := by
  decide +kernel
theorem u2_3_12 :
    (!st2 2 3 12 || L3 2 3 12) = true := by
  decide +kernel
theorem u2_3_13 :
    (!st2 2 3 13 || L3 2 3 13) = true := by
  decide +kernel
theorem u2_3_14 :
    (!st2 2 3 14 || L3 2 3 14) = true := by
  decide +kernel
theorem u2_3_15 :
    (!st2 2 3 15 || L3 2 3 15) = true := by
  decide +kernel
theorem u2_3_16 :
    (!st2 2 3 16 || L3 2 3 16) = true := by
  decide +kernel
theorem u2_3_17 :
    (!st2 2 3 17 || L3 2 3 17) = true := by
  decide +kernel
theorem u2_3_18 :
    (!st2 2 3 18 || L3 2 3 18) = true := by
  decide +kernel
theorem u2_3_19 :
    (!st2 2 3 19 || L3 2 3 19) = true := by
  decide +kernel
theorem v2_3 : L2 2 3 = true :=
  allBelow_of_forall fun m hm => by
    interval_cases m
    exacts [u2_3_0, u2_3_1, u2_3_2, u2_3_3, u2_3_4, u2_3_5, u2_3_6, u2_3_7, u2_3_8, u2_3_9,
      u2_3_10, u2_3_11, u2_3_12, u2_3_13, u2_3_14, u2_3_15, u2_3_16, u2_3_17, u2_3_18,
      u2_3_19]
theorem t2_3 : (!st1 2 3 || L2 2 3) = true := by
  rw [v2_3, Bool.or_true]
theorem u2_4_0 :
    (!st2 2 4 0 || L3 2 4 0) = true := by
  decide +kernel
theorem u2_4_1 :
    (!st2 2 4 1 || L3 2 4 1) = true := by
  decide +kernel
theorem u2_4_2 :
    (!st2 2 4 2 || L3 2 4 2) = true := by
  decide +kernel
theorem u2_4_3 :
    (!st2 2 4 3 || L3 2 4 3) = true := by
  decide +kernel
theorem u2_4_4 :
    (!st2 2 4 4 || L3 2 4 4) = true := by
  decide +kernel
theorem u2_4_5 :
    (!st2 2 4 5 || L3 2 4 5) = true := by
  decide +kernel
theorem u2_4_6 :
    (!st2 2 4 6 || L3 2 4 6) = true := by
  decide +kernel
theorem u2_4_7 :
    (!st2 2 4 7 || L3 2 4 7) = true := by
  decide +kernel
theorem u2_4_8 :
    (!st2 2 4 8 || L3 2 4 8) = true := by
  decide +kernel
theorem u2_4_9 :
    (!st2 2 4 9 || L3 2 4 9) = true := by
  decide +kernel
theorem u2_4_10 :
    (!st2 2 4 10 || L3 2 4 10) = true := by
  decide +kernel
theorem u2_4_11 :
    (!st2 2 4 11 || L3 2 4 11) = true := by
  decide +kernel
theorem u2_4_12 :
    (!st2 2 4 12 || L3 2 4 12) = true := by
  decide +kernel
theorem u2_4_13 :
    (!st2 2 4 13 || L3 2 4 13) = true := by
  decide +kernel
theorem u2_4_14 :
    (!st2 2 4 14 || L3 2 4 14) = true := by
  decide +kernel
theorem u2_4_15 :
    (!st2 2 4 15 || L3 2 4 15) = true := by
  decide +kernel
theorem u2_4_16 :
    (!st2 2 4 16 || L3 2 4 16) = true := by
  decide +kernel
theorem u2_4_17 :
    (!st2 2 4 17 || L3 2 4 17) = true := by
  decide +kernel
theorem u2_4_18 :
    (!st2 2 4 18 || L3 2 4 18) = true := by
  decide +kernel
theorem u2_4_19 :
    (!st2 2 4 19 || L3 2 4 19) = true := by
  decide +kernel
theorem v2_4 : L2 2 4 = true :=
  allBelow_of_forall fun m hm => by
    interval_cases m
    exacts [u2_4_0, u2_4_1, u2_4_2, u2_4_3, u2_4_4, u2_4_5, u2_4_6, u2_4_7, u2_4_8, u2_4_9,
      u2_4_10, u2_4_11, u2_4_12, u2_4_13, u2_4_14, u2_4_15, u2_4_16, u2_4_17, u2_4_18,
      u2_4_19]
theorem t2_4 : (!st1 2 4 || L2 2 4) = true := by
  rw [v2_4, Bool.or_true]
theorem t2_5 : (!st1 2 5 || L2 2 5) = true := by
  decide +kernel
theorem t2_6 : (!st1 2 6 || L2 2 6) = true := by
  decide +kernel
theorem t2_7 : (!st1 2 7 || L2 2 7) = true := by
  decide +kernel
theorem t2_8 : (!st1 2 8 || L2 2 8) = true := by
  decide +kernel
theorem t2_9 : (!st1 2 9 || L2 2 9) = true := by
  decide +kernel
theorem t2_10 : (!st1 2 10 || L2 2 10) = true := by
  decide +kernel
theorem t2_11 : (!st1 2 11 || L2 2 11) = true := by
  decide +kernel
theorem t2_12 : (!st1 2 12 || L2 2 12) = true := by
  decide +kernel
theorem t2_13 : (!st1 2 13 || L2 2 13) = true := by
  decide +kernel
theorem t2_14 : (!st1 2 14 || L2 2 14) = true := by
  decide +kernel
theorem t2_15 : (!st1 2 15 || L2 2 15) = true := by
  decide +kernel
theorem t2_16 : (!st1 2 16 || L2 2 16) = true := by
  decide +kernel
theorem t2_17 : (!st1 2 17 || L2 2 17) = true := by
  decide +kernel
theorem t2_18 : (!st1 2 18 || L2 2 18) = true := by
  decide +kernel
theorem t2_19 : (!st1 2 19 || L2 2 19) = true := by
  decide +kernel

theorem c2 : L1 2 = true :=
  allBelow_of_forall fun m hm => by
    interval_cases m
    exacts [t2_0, t2_1, t2_2, t2_3, t2_4, t2_5, t2_6, t2_7, t2_8, t2_9, t2_10, t2_11, t2_12,
      t2_13, t2_14, t2_15, t2_16, t2_17, t2_18, t2_19]

end CertifiedZustSplitN10M05
