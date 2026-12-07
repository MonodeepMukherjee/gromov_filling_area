/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.CertifiedZustSplitN10M05S3
public import Mathlib.Tactic.IntervalCases

/-! Slice `a0 = 4` of the kernel box enumeration of `CertifiedZustSplitN10M05`: one kernel
`decide` per surviving `(a0, a1, a2)`, checked sequentially (`Elab.async`
off) so that only one kernel evaluation is live at a time. -/

@[expose] public section

namespace CertifiedZustSplitN10M05

open CertifiedBoxLP CertifiedLP CertifiedBoxWalk

set_option Elab.async false

theorem t4_0 : (!st1 4 0 || L2 4 0) = true := by
  decide +kernel
theorem t4_1 : (!st1 4 1 || L2 4 1) = true := by
  decide +kernel
theorem u4_2_0 :
    (!st2 4 2 0 || L3 4 2 0) = true := by
  decide +kernel
theorem u4_2_1 :
    (!st2 4 2 1 || L3 4 2 1) = true := by
  decide +kernel
theorem u4_2_2 :
    (!st2 4 2 2 || L3 4 2 2) = true := by
  decide +kernel
theorem u4_2_3 :
    (!st2 4 2 3 || L3 4 2 3) = true := by
  decide +kernel
theorem u4_2_4 :
    (!st2 4 2 4 || L3 4 2 4) = true := by
  decide +kernel
theorem u4_2_5 :
    (!st2 4 2 5 || L3 4 2 5) = true := by
  decide +kernel
theorem u4_2_6 :
    (!st2 4 2 6 || L3 4 2 6) = true := by
  decide +kernel
theorem u4_2_7 :
    (!st2 4 2 7 || L3 4 2 7) = true := by
  decide +kernel
theorem u4_2_8 :
    (!st2 4 2 8 || L3 4 2 8) = true := by
  decide +kernel
theorem u4_2_9 :
    (!st2 4 2 9 || L3 4 2 9) = true := by
  decide +kernel
theorem u4_2_10 :
    (!st2 4 2 10 || L3 4 2 10) = true := by
  decide +kernel
theorem u4_2_11 :
    (!st2 4 2 11 || L3 4 2 11) = true := by
  decide +kernel
theorem u4_2_12 :
    (!st2 4 2 12 || L3 4 2 12) = true := by
  decide +kernel
theorem u4_2_13 :
    (!st2 4 2 13 || L3 4 2 13) = true := by
  decide +kernel
theorem u4_2_14 :
    (!st2 4 2 14 || L3 4 2 14) = true := by
  decide +kernel
theorem u4_2_15 :
    (!st2 4 2 15 || L3 4 2 15) = true := by
  decide +kernel
theorem u4_2_16 :
    (!st2 4 2 16 || L3 4 2 16) = true := by
  decide +kernel
theorem u4_2_17 :
    (!st2 4 2 17 || L3 4 2 17) = true := by
  decide +kernel
theorem u4_2_18 :
    (!st2 4 2 18 || L3 4 2 18) = true := by
  decide +kernel
theorem u4_2_19 :
    (!st2 4 2 19 || L3 4 2 19) = true := by
  decide +kernel
theorem v4_2 : L2 4 2 = true :=
  allBelow_of_forall fun m hm => by
    interval_cases m
    exacts [u4_2_0, u4_2_1, u4_2_2, u4_2_3, u4_2_4, u4_2_5, u4_2_6, u4_2_7, u4_2_8, u4_2_9,
      u4_2_10, u4_2_11, u4_2_12, u4_2_13, u4_2_14, u4_2_15, u4_2_16, u4_2_17, u4_2_18,
      u4_2_19]
theorem t4_2 : (!st1 4 2 || L2 4 2) = true := by
  rw [v4_2, Bool.or_true]
theorem u4_3_0 :
    (!st2 4 3 0 || L3 4 3 0) = true := by
  decide +kernel
theorem u4_3_1 :
    (!st2 4 3 1 || L3 4 3 1) = true := by
  decide +kernel
theorem u4_3_2 :
    (!st2 4 3 2 || L3 4 3 2) = true := by
  decide +kernel
theorem u4_3_3 :
    (!st2 4 3 3 || L3 4 3 3) = true := by
  decide +kernel
theorem u4_3_4 :
    (!st2 4 3 4 || L3 4 3 4) = true := by
  decide +kernel
theorem u4_3_5 :
    (!st2 4 3 5 || L3 4 3 5) = true := by
  decide +kernel
theorem u4_3_6 :
    (!st2 4 3 6 || L3 4 3 6) = true := by
  decide +kernel
theorem u4_3_7 :
    (!st2 4 3 7 || L3 4 3 7) = true := by
  decide +kernel
theorem u4_3_8 :
    (!st2 4 3 8 || L3 4 3 8) = true := by
  decide +kernel
theorem u4_3_9 :
    (!st2 4 3 9 || L3 4 3 9) = true := by
  decide +kernel
theorem u4_3_10 :
    (!st2 4 3 10 || L3 4 3 10) = true := by
  decide +kernel
theorem u4_3_11 :
    (!st2 4 3 11 || L3 4 3 11) = true := by
  decide +kernel
theorem u4_3_12 :
    (!st2 4 3 12 || L3 4 3 12) = true := by
  decide +kernel
theorem u4_3_13 :
    (!st2 4 3 13 || L3 4 3 13) = true := by
  decide +kernel
theorem u4_3_14 :
    (!st2 4 3 14 || L3 4 3 14) = true := by
  decide +kernel
theorem u4_3_15 :
    (!st2 4 3 15 || L3 4 3 15) = true := by
  decide +kernel
theorem u4_3_16 :
    (!st2 4 3 16 || L3 4 3 16) = true := by
  decide +kernel
theorem u4_3_17 :
    (!st2 4 3 17 || L3 4 3 17) = true := by
  decide +kernel
theorem u4_3_18 :
    (!st2 4 3 18 || L3 4 3 18) = true := by
  decide +kernel
theorem u4_3_19 :
    (!st2 4 3 19 || L3 4 3 19) = true := by
  decide +kernel
theorem v4_3 : L2 4 3 = true :=
  allBelow_of_forall fun m hm => by
    interval_cases m
    exacts [u4_3_0, u4_3_1, u4_3_2, u4_3_3, u4_3_4, u4_3_5, u4_3_6, u4_3_7, u4_3_8, u4_3_9,
      u4_3_10, u4_3_11, u4_3_12, u4_3_13, u4_3_14, u4_3_15, u4_3_16, u4_3_17, u4_3_18,
      u4_3_19]
theorem t4_3 : (!st1 4 3 || L2 4 3) = true := by
  rw [v4_3, Bool.or_true]
theorem u4_4_0 :
    (!st2 4 4 0 || L3 4 4 0) = true := by
  decide +kernel
theorem u4_4_1 :
    (!st2 4 4 1 || L3 4 4 1) = true := by
  decide +kernel
theorem u4_4_2 :
    (!st2 4 4 2 || L3 4 4 2) = true := by
  decide +kernel
theorem u4_4_3 :
    (!st2 4 4 3 || L3 4 4 3) = true := by
  decide +kernel
theorem u4_4_4 :
    (!st2 4 4 4 || L3 4 4 4) = true := by
  decide +kernel
theorem u4_4_5 :
    (!st2 4 4 5 || L3 4 4 5) = true := by
  decide +kernel
theorem u4_4_6 :
    (!st2 4 4 6 || L3 4 4 6) = true := by
  decide +kernel
theorem u4_4_7 :
    (!st2 4 4 7 || L3 4 4 7) = true := by
  decide +kernel
theorem u4_4_8 :
    (!st2 4 4 8 || L3 4 4 8) = true := by
  decide +kernel
theorem u4_4_9 :
    (!st2 4 4 9 || L3 4 4 9) = true := by
  decide +kernel
theorem u4_4_10 :
    (!st2 4 4 10 || L3 4 4 10) = true := by
  decide +kernel
theorem u4_4_11 :
    (!st2 4 4 11 || L3 4 4 11) = true := by
  decide +kernel
theorem u4_4_12 :
    (!st2 4 4 12 || L3 4 4 12) = true := by
  decide +kernel
theorem u4_4_13 :
    (!st2 4 4 13 || L3 4 4 13) = true := by
  decide +kernel
theorem u4_4_14 :
    (!st2 4 4 14 || L3 4 4 14) = true := by
  decide +kernel
theorem u4_4_15 :
    (!st2 4 4 15 || L3 4 4 15) = true := by
  decide +kernel
theorem u4_4_16 :
    (!st2 4 4 16 || L3 4 4 16) = true := by
  decide +kernel
theorem u4_4_17 :
    (!st2 4 4 17 || L3 4 4 17) = true := by
  decide +kernel
theorem u4_4_18 :
    (!st2 4 4 18 || L3 4 4 18) = true := by
  decide +kernel
theorem u4_4_19 :
    (!st2 4 4 19 || L3 4 4 19) = true := by
  decide +kernel
theorem v4_4 : L2 4 4 = true :=
  allBelow_of_forall fun m hm => by
    interval_cases m
    exacts [u4_4_0, u4_4_1, u4_4_2, u4_4_3, u4_4_4, u4_4_5, u4_4_6, u4_4_7, u4_4_8, u4_4_9,
      u4_4_10, u4_4_11, u4_4_12, u4_4_13, u4_4_14, u4_4_15, u4_4_16, u4_4_17, u4_4_18,
      u4_4_19]
theorem t4_4 : (!st1 4 4 || L2 4 4) = true := by
  rw [v4_4, Bool.or_true]
theorem u4_5_0 :
    (!st2 4 5 0 || L3 4 5 0) = true := by
  decide +kernel
theorem u4_5_1 :
    (!st2 4 5 1 || L3 4 5 1) = true := by
  decide +kernel
theorem u4_5_2 :
    (!st2 4 5 2 || L3 4 5 2) = true := by
  decide +kernel
theorem u4_5_3 :
    (!st2 4 5 3 || L3 4 5 3) = true := by
  decide +kernel
theorem u4_5_4 :
    (!st2 4 5 4 || L3 4 5 4) = true := by
  decide +kernel
theorem u4_5_5 :
    (!st2 4 5 5 || L3 4 5 5) = true := by
  decide +kernel
theorem u4_5_6 :
    (!st2 4 5 6 || L3 4 5 6) = true := by
  decide +kernel
theorem u4_5_7 :
    (!st2 4 5 7 || L3 4 5 7) = true := by
  decide +kernel
theorem u4_5_8 :
    (!st2 4 5 8 || L3 4 5 8) = true := by
  decide +kernel
theorem u4_5_9 :
    (!st2 4 5 9 || L3 4 5 9) = true := by
  decide +kernel
theorem u4_5_10 :
    (!st2 4 5 10 || L3 4 5 10) = true := by
  decide +kernel
theorem u4_5_11 :
    (!st2 4 5 11 || L3 4 5 11) = true := by
  decide +kernel
theorem u4_5_12 :
    (!st2 4 5 12 || L3 4 5 12) = true := by
  decide +kernel
theorem u4_5_13 :
    (!st2 4 5 13 || L3 4 5 13) = true := by
  decide +kernel
theorem u4_5_14 :
    (!st2 4 5 14 || L3 4 5 14) = true := by
  decide +kernel
theorem u4_5_15 :
    (!st2 4 5 15 || L3 4 5 15) = true := by
  decide +kernel
theorem u4_5_16 :
    (!st2 4 5 16 || L3 4 5 16) = true := by
  decide +kernel
theorem u4_5_17 :
    (!st2 4 5 17 || L3 4 5 17) = true := by
  decide +kernel
theorem u4_5_18 :
    (!st2 4 5 18 || L3 4 5 18) = true := by
  decide +kernel
theorem u4_5_19 :
    (!st2 4 5 19 || L3 4 5 19) = true := by
  decide +kernel
theorem v4_5 : L2 4 5 = true :=
  allBelow_of_forall fun m hm => by
    interval_cases m
    exacts [u4_5_0, u4_5_1, u4_5_2, u4_5_3, u4_5_4, u4_5_5, u4_5_6, u4_5_7, u4_5_8, u4_5_9,
      u4_5_10, u4_5_11, u4_5_12, u4_5_13, u4_5_14, u4_5_15, u4_5_16, u4_5_17, u4_5_18,
      u4_5_19]
theorem t4_5 : (!st1 4 5 || L2 4 5) = true := by
  rw [v4_5, Bool.or_true]
theorem u4_6_0 :
    (!st2 4 6 0 || L3 4 6 0) = true := by
  decide +kernel
theorem u4_6_1 :
    (!st2 4 6 1 || L3 4 6 1) = true := by
  decide +kernel
theorem u4_6_2 :
    (!st2 4 6 2 || L3 4 6 2) = true := by
  decide +kernel
theorem u4_6_3 :
    (!st2 4 6 3 || L3 4 6 3) = true := by
  decide +kernel
theorem u4_6_4 :
    (!st2 4 6 4 || L3 4 6 4) = true := by
  decide +kernel
theorem u4_6_5 :
    (!st2 4 6 5 || L3 4 6 5) = true := by
  decide +kernel
theorem u4_6_6 :
    (!st2 4 6 6 || L3 4 6 6) = true := by
  decide +kernel
theorem u4_6_7 :
    (!st2 4 6 7 || L3 4 6 7) = true := by
  decide +kernel
theorem u4_6_8 :
    (!st2 4 6 8 || L3 4 6 8) = true := by
  decide +kernel
theorem u4_6_9 :
    (!st2 4 6 9 || L3 4 6 9) = true := by
  decide +kernel
theorem u4_6_10 :
    (!st2 4 6 10 || L3 4 6 10) = true := by
  decide +kernel
theorem u4_6_11 :
    (!st2 4 6 11 || L3 4 6 11) = true := by
  decide +kernel
theorem u4_6_12 :
    (!st2 4 6 12 || L3 4 6 12) = true := by
  decide +kernel
theorem u4_6_13 :
    (!st2 4 6 13 || L3 4 6 13) = true := by
  decide +kernel
theorem u4_6_14 :
    (!st2 4 6 14 || L3 4 6 14) = true := by
  decide +kernel
theorem u4_6_15 :
    (!st2 4 6 15 || L3 4 6 15) = true := by
  decide +kernel
theorem u4_6_16 :
    (!st2 4 6 16 || L3 4 6 16) = true := by
  decide +kernel
theorem u4_6_17 :
    (!st2 4 6 17 || L3 4 6 17) = true := by
  decide +kernel
theorem u4_6_18 :
    (!st2 4 6 18 || L3 4 6 18) = true := by
  decide +kernel
theorem u4_6_19 :
    (!st2 4 6 19 || L3 4 6 19) = true := by
  decide +kernel
theorem v4_6 : L2 4 6 = true :=
  allBelow_of_forall fun m hm => by
    interval_cases m
    exacts [u4_6_0, u4_6_1, u4_6_2, u4_6_3, u4_6_4, u4_6_5, u4_6_6, u4_6_7, u4_6_8, u4_6_9,
      u4_6_10, u4_6_11, u4_6_12, u4_6_13, u4_6_14, u4_6_15, u4_6_16, u4_6_17, u4_6_18,
      u4_6_19]
theorem t4_6 : (!st1 4 6 || L2 4 6) = true := by
  rw [v4_6, Bool.or_true]
theorem t4_7 : (!st1 4 7 || L2 4 7) = true := by
  decide +kernel
theorem t4_8 : (!st1 4 8 || L2 4 8) = true := by
  decide +kernel
theorem t4_9 : (!st1 4 9 || L2 4 9) = true := by
  decide +kernel
theorem t4_10 : (!st1 4 10 || L2 4 10) = true := by
  decide +kernel
theorem t4_11 : (!st1 4 11 || L2 4 11) = true := by
  decide +kernel
theorem t4_12 : (!st1 4 12 || L2 4 12) = true := by
  decide +kernel
theorem t4_13 : (!st1 4 13 || L2 4 13) = true := by
  decide +kernel
theorem t4_14 : (!st1 4 14 || L2 4 14) = true := by
  decide +kernel
theorem t4_15 : (!st1 4 15 || L2 4 15) = true := by
  decide +kernel
theorem t4_16 : (!st1 4 16 || L2 4 16) = true := by
  decide +kernel
theorem t4_17 : (!st1 4 17 || L2 4 17) = true := by
  decide +kernel
theorem t4_18 : (!st1 4 18 || L2 4 18) = true := by
  decide +kernel
theorem t4_19 : (!st1 4 19 || L2 4 19) = true := by
  decide +kernel

theorem c4 : L1 4 = true :=
  allBelow_of_forall fun m hm => by
    interval_cases m
    exacts [t4_0, t4_1, t4_2, t4_3, t4_4, t4_5, t4_6, t4_7, t4_8, t4_9, t4_10, t4_11, t4_12,
      t4_13, t4_14, t4_15, t4_16, t4_17, t4_18, t4_19]

end CertifiedZustSplitN10M05
