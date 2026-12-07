/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.CertifiedZustSplitN10M05S0
public import Mathlib.Tactic.IntervalCases

/-! Slice `a0 = 1` of the kernel box enumeration of `CertifiedZustSplitN10M05`: one kernel
`decide` per surviving `(a0, a1, a2)`, checked sequentially (`Elab.async`
off) so that only one kernel evaluation is live at a time. -/

@[expose] public section

namespace CertifiedZustSplitN10M05

open CertifiedBoxLP CertifiedLP CertifiedBoxWalk

set_option Elab.async false

theorem u1_0_0 :
    (!st2 1 0 0 || L3 1 0 0) = true := by
  decide +kernel
theorem u1_0_1 :
    (!st2 1 0 1 || L3 1 0 1) = true := by
  decide +kernel
theorem u1_0_2 :
    (!st2 1 0 2 || L3 1 0 2) = true := by
  decide +kernel
theorem u1_0_3 :
    (!st2 1 0 3 || L3 1 0 3) = true := by
  decide +kernel
theorem u1_0_4 :
    (!st2 1 0 4 || L3 1 0 4) = true := by
  decide +kernel
theorem u1_0_5 :
    (!st2 1 0 5 || L3 1 0 5) = true := by
  decide +kernel
theorem u1_0_6 :
    (!st2 1 0 6 || L3 1 0 6) = true := by
  decide +kernel
theorem u1_0_7 :
    (!st2 1 0 7 || L3 1 0 7) = true := by
  decide +kernel
theorem u1_0_8 :
    (!st2 1 0 8 || L3 1 0 8) = true := by
  decide +kernel
theorem u1_0_9 :
    (!st2 1 0 9 || L3 1 0 9) = true := by
  decide +kernel
theorem u1_0_10 :
    (!st2 1 0 10 || L3 1 0 10) = true := by
  decide +kernel
theorem u1_0_11 :
    (!st2 1 0 11 || L3 1 0 11) = true := by
  decide +kernel
theorem u1_0_12 :
    (!st2 1 0 12 || L3 1 0 12) = true := by
  decide +kernel
theorem u1_0_13 :
    (!st2 1 0 13 || L3 1 0 13) = true := by
  decide +kernel
theorem u1_0_14 :
    (!st2 1 0 14 || L3 1 0 14) = true := by
  decide +kernel
theorem u1_0_15 :
    (!st2 1 0 15 || L3 1 0 15) = true := by
  decide +kernel
theorem u1_0_16 :
    (!st2 1 0 16 || L3 1 0 16) = true := by
  decide +kernel
theorem u1_0_17 :
    (!st2 1 0 17 || L3 1 0 17) = true := by
  decide +kernel
theorem u1_0_18 :
    (!st2 1 0 18 || L3 1 0 18) = true := by
  decide +kernel
theorem u1_0_19 :
    (!st2 1 0 19 || L3 1 0 19) = true := by
  decide +kernel
theorem v1_0 : L2 1 0 = true :=
  allBelow_of_forall fun m hm => by
    interval_cases m
    exacts [u1_0_0, u1_0_1, u1_0_2, u1_0_3, u1_0_4, u1_0_5, u1_0_6, u1_0_7, u1_0_8, u1_0_9,
      u1_0_10, u1_0_11, u1_0_12, u1_0_13, u1_0_14, u1_0_15, u1_0_16, u1_0_17, u1_0_18,
      u1_0_19]
theorem t1_0 : (!st1 1 0 || L2 1 0) = true := by
  rw [v1_0, Bool.or_true]
theorem u1_1_0 :
    (!st2 1 1 0 || L3 1 1 0) = true := by
  decide +kernel
theorem u1_1_1 :
    (!st2 1 1 1 || L3 1 1 1) = true := by
  decide +kernel
theorem u1_1_2 :
    (!st2 1 1 2 || L3 1 1 2) = true := by
  decide +kernel
theorem u1_1_3 :
    (!st2 1 1 3 || L3 1 1 3) = true := by
  decide +kernel
theorem u1_1_4 :
    (!st2 1 1 4 || L3 1 1 4) = true := by
  decide +kernel
theorem u1_1_5 :
    (!st2 1 1 5 || L3 1 1 5) = true := by
  decide +kernel
theorem u1_1_6 :
    (!st2 1 1 6 || L3 1 1 6) = true := by
  decide +kernel
theorem u1_1_7 :
    (!st2 1 1 7 || L3 1 1 7) = true := by
  decide +kernel
theorem u1_1_8 :
    (!st2 1 1 8 || L3 1 1 8) = true := by
  decide +kernel
theorem u1_1_9 :
    (!st2 1 1 9 || L3 1 1 9) = true := by
  decide +kernel
theorem u1_1_10 :
    (!st2 1 1 10 || L3 1 1 10) = true := by
  decide +kernel
theorem u1_1_11 :
    (!st2 1 1 11 || L3 1 1 11) = true := by
  decide +kernel
theorem u1_1_12 :
    (!st2 1 1 12 || L3 1 1 12) = true := by
  decide +kernel
theorem u1_1_13 :
    (!st2 1 1 13 || L3 1 1 13) = true := by
  decide +kernel
theorem u1_1_14 :
    (!st2 1 1 14 || L3 1 1 14) = true := by
  decide +kernel
theorem u1_1_15 :
    (!st2 1 1 15 || L3 1 1 15) = true := by
  decide +kernel
theorem u1_1_16 :
    (!st2 1 1 16 || L3 1 1 16) = true := by
  decide +kernel
theorem u1_1_17 :
    (!st2 1 1 17 || L3 1 1 17) = true := by
  decide +kernel
theorem u1_1_18 :
    (!st2 1 1 18 || L3 1 1 18) = true := by
  decide +kernel
theorem u1_1_19 :
    (!st2 1 1 19 || L3 1 1 19) = true := by
  decide +kernel
theorem v1_1 : L2 1 1 = true :=
  allBelow_of_forall fun m hm => by
    interval_cases m
    exacts [u1_1_0, u1_1_1, u1_1_2, u1_1_3, u1_1_4, u1_1_5, u1_1_6, u1_1_7, u1_1_8, u1_1_9,
      u1_1_10, u1_1_11, u1_1_12, u1_1_13, u1_1_14, u1_1_15, u1_1_16, u1_1_17, u1_1_18,
      u1_1_19]
theorem t1_1 : (!st1 1 1 || L2 1 1) = true := by
  rw [v1_1, Bool.or_true]
theorem u1_2_0 :
    (!st2 1 2 0 || L3 1 2 0) = true := by
  decide +kernel
theorem u1_2_1 :
    (!st2 1 2 1 || L3 1 2 1) = true := by
  decide +kernel
theorem u1_2_2 :
    (!st2 1 2 2 || L3 1 2 2) = true := by
  decide +kernel
theorem u1_2_3 :
    (!st2 1 2 3 || L3 1 2 3) = true := by
  decide +kernel
theorem u1_2_4 :
    (!st2 1 2 4 || L3 1 2 4) = true := by
  decide +kernel
theorem u1_2_5 :
    (!st2 1 2 5 || L3 1 2 5) = true := by
  decide +kernel
theorem u1_2_6 :
    (!st2 1 2 6 || L3 1 2 6) = true := by
  decide +kernel
theorem u1_2_7 :
    (!st2 1 2 7 || L3 1 2 7) = true := by
  decide +kernel
theorem u1_2_8 :
    (!st2 1 2 8 || L3 1 2 8) = true := by
  decide +kernel
theorem u1_2_9 :
    (!st2 1 2 9 || L3 1 2 9) = true := by
  decide +kernel
theorem u1_2_10 :
    (!st2 1 2 10 || L3 1 2 10) = true := by
  decide +kernel
theorem u1_2_11 :
    (!st2 1 2 11 || L3 1 2 11) = true := by
  decide +kernel
theorem u1_2_12 :
    (!st2 1 2 12 || L3 1 2 12) = true := by
  decide +kernel
theorem u1_2_13 :
    (!st2 1 2 13 || L3 1 2 13) = true := by
  decide +kernel
theorem u1_2_14 :
    (!st2 1 2 14 || L3 1 2 14) = true := by
  decide +kernel
theorem u1_2_15 :
    (!st2 1 2 15 || L3 1 2 15) = true := by
  decide +kernel
theorem u1_2_16 :
    (!st2 1 2 16 || L3 1 2 16) = true := by
  decide +kernel
theorem u1_2_17 :
    (!st2 1 2 17 || L3 1 2 17) = true := by
  decide +kernel
theorem u1_2_18 :
    (!st2 1 2 18 || L3 1 2 18) = true := by
  decide +kernel
theorem u1_2_19 :
    (!st2 1 2 19 || L3 1 2 19) = true := by
  decide +kernel
theorem v1_2 : L2 1 2 = true :=
  allBelow_of_forall fun m hm => by
    interval_cases m
    exacts [u1_2_0, u1_2_1, u1_2_2, u1_2_3, u1_2_4, u1_2_5, u1_2_6, u1_2_7, u1_2_8, u1_2_9,
      u1_2_10, u1_2_11, u1_2_12, u1_2_13, u1_2_14, u1_2_15, u1_2_16, u1_2_17, u1_2_18,
      u1_2_19]
theorem t1_2 : (!st1 1 2 || L2 1 2) = true := by
  rw [v1_2, Bool.or_true]
theorem u1_3_0 :
    (!st2 1 3 0 || L3 1 3 0) = true := by
  decide +kernel
theorem u1_3_1 :
    (!st2 1 3 1 || L3 1 3 1) = true := by
  decide +kernel
theorem u1_3_2 :
    (!st2 1 3 2 || L3 1 3 2) = true := by
  decide +kernel
theorem u1_3_3 :
    (!st2 1 3 3 || L3 1 3 3) = true := by
  decide +kernel
theorem u1_3_4 :
    (!st2 1 3 4 || L3 1 3 4) = true := by
  decide +kernel
theorem u1_3_5 :
    (!st2 1 3 5 || L3 1 3 5) = true := by
  decide +kernel
theorem u1_3_6 :
    (!st2 1 3 6 || L3 1 3 6) = true := by
  decide +kernel
theorem u1_3_7 :
    (!st2 1 3 7 || L3 1 3 7) = true := by
  decide +kernel
theorem u1_3_8 :
    (!st2 1 3 8 || L3 1 3 8) = true := by
  decide +kernel
theorem u1_3_9 :
    (!st2 1 3 9 || L3 1 3 9) = true := by
  decide +kernel
theorem u1_3_10 :
    (!st2 1 3 10 || L3 1 3 10) = true := by
  decide +kernel
theorem u1_3_11 :
    (!st2 1 3 11 || L3 1 3 11) = true := by
  decide +kernel
theorem u1_3_12 :
    (!st2 1 3 12 || L3 1 3 12) = true := by
  decide +kernel
theorem u1_3_13 :
    (!st2 1 3 13 || L3 1 3 13) = true := by
  decide +kernel
theorem u1_3_14 :
    (!st2 1 3 14 || L3 1 3 14) = true := by
  decide +kernel
theorem u1_3_15 :
    (!st2 1 3 15 || L3 1 3 15) = true := by
  decide +kernel
theorem u1_3_16 :
    (!st2 1 3 16 || L3 1 3 16) = true := by
  decide +kernel
theorem u1_3_17 :
    (!st2 1 3 17 || L3 1 3 17) = true := by
  decide +kernel
theorem u1_3_18 :
    (!st2 1 3 18 || L3 1 3 18) = true := by
  decide +kernel
theorem u1_3_19 :
    (!st2 1 3 19 || L3 1 3 19) = true := by
  decide +kernel
theorem v1_3 : L2 1 3 = true :=
  allBelow_of_forall fun m hm => by
    interval_cases m
    exacts [u1_3_0, u1_3_1, u1_3_2, u1_3_3, u1_3_4, u1_3_5, u1_3_6, u1_3_7, u1_3_8, u1_3_9,
      u1_3_10, u1_3_11, u1_3_12, u1_3_13, u1_3_14, u1_3_15, u1_3_16, u1_3_17, u1_3_18,
      u1_3_19]
theorem t1_3 : (!st1 1 3 || L2 1 3) = true := by
  rw [v1_3, Bool.or_true]
theorem t1_4 : (!st1 1 4 || L2 1 4) = true := by
  decide +kernel
theorem t1_5 : (!st1 1 5 || L2 1 5) = true := by
  decide +kernel
theorem t1_6 : (!st1 1 6 || L2 1 6) = true := by
  decide +kernel
theorem t1_7 : (!st1 1 7 || L2 1 7) = true := by
  decide +kernel
theorem t1_8 : (!st1 1 8 || L2 1 8) = true := by
  decide +kernel
theorem t1_9 : (!st1 1 9 || L2 1 9) = true := by
  decide +kernel
theorem t1_10 : (!st1 1 10 || L2 1 10) = true := by
  decide +kernel
theorem t1_11 : (!st1 1 11 || L2 1 11) = true := by
  decide +kernel
theorem t1_12 : (!st1 1 12 || L2 1 12) = true := by
  decide +kernel
theorem t1_13 : (!st1 1 13 || L2 1 13) = true := by
  decide +kernel
theorem t1_14 : (!st1 1 14 || L2 1 14) = true := by
  decide +kernel
theorem t1_15 : (!st1 1 15 || L2 1 15) = true := by
  decide +kernel
theorem t1_16 : (!st1 1 16 || L2 1 16) = true := by
  decide +kernel
theorem t1_17 : (!st1 1 17 || L2 1 17) = true := by
  decide +kernel
theorem t1_18 : (!st1 1 18 || L2 1 18) = true := by
  decide +kernel
theorem t1_19 : (!st1 1 19 || L2 1 19) = true := by
  decide +kernel

theorem c1 : L1 1 = true :=
  allBelow_of_forall fun m hm => by
    interval_cases m
    exacts [t1_0, t1_1, t1_2, t1_3, t1_4, t1_5, t1_6, t1_7, t1_8, t1_9, t1_10, t1_11, t1_12,
      t1_13, t1_14, t1_15, t1_16, t1_17, t1_18, t1_19]

end CertifiedZustSplitN10M05
