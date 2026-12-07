/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.CertifiedZustSplitN10M05S5
public import Mathlib.Tactic.IntervalCases

/-! Slice `a0 = 6` of the kernel box enumeration of `CertifiedZustSplitN10M05`: one kernel
`decide` per surviving `(a0, a1, a2)`, checked sequentially (`Elab.async`
off) so that only one kernel evaluation is live at a time. -/

@[expose] public section

namespace CertifiedZustSplitN10M05

open CertifiedBoxLP CertifiedLP CertifiedBoxWalk

set_option Elab.async false

theorem t6_0 : (!st1 6 0 || L2 6 0) = true := by
  decide +kernel
theorem t6_1 : (!st1 6 1 || L2 6 1) = true := by
  decide +kernel
theorem t6_2 : (!st1 6 2 || L2 6 2) = true := by
  decide +kernel
theorem t6_3 : (!st1 6 3 || L2 6 3) = true := by
  decide +kernel
theorem u6_4_0 :
    (!st2 6 4 0 || L3 6 4 0) = true := by
  decide +kernel
theorem u6_4_1 :
    (!st2 6 4 1 || L3 6 4 1) = true := by
  decide +kernel
theorem u6_4_2 :
    (!st2 6 4 2 || L3 6 4 2) = true := by
  decide +kernel
theorem u6_4_3 :
    (!st2 6 4 3 || L3 6 4 3) = true := by
  decide +kernel
theorem u6_4_4 :
    (!st2 6 4 4 || L3 6 4 4) = true := by
  decide +kernel
theorem u6_4_5 :
    (!st2 6 4 5 || L3 6 4 5) = true := by
  decide +kernel
theorem u6_4_6 :
    (!st2 6 4 6 || L3 6 4 6) = true := by
  decide +kernel
theorem u6_4_7 :
    (!st2 6 4 7 || L3 6 4 7) = true := by
  decide +kernel
theorem u6_4_8 :
    (!st2 6 4 8 || L3 6 4 8) = true := by
  decide +kernel
theorem u6_4_9 :
    (!st2 6 4 9 || L3 6 4 9) = true := by
  decide +kernel
theorem u6_4_10 :
    (!st2 6 4 10 || L3 6 4 10) = true := by
  decide +kernel
theorem u6_4_11 :
    (!st2 6 4 11 || L3 6 4 11) = true := by
  decide +kernel
theorem u6_4_12 :
    (!st2 6 4 12 || L3 6 4 12) = true := by
  decide +kernel
theorem u6_4_13 :
    (!st2 6 4 13 || L3 6 4 13) = true := by
  decide +kernel
theorem u6_4_14 :
    (!st2 6 4 14 || L3 6 4 14) = true := by
  decide +kernel
theorem u6_4_15 :
    (!st2 6 4 15 || L3 6 4 15) = true := by
  decide +kernel
theorem u6_4_16 :
    (!st2 6 4 16 || L3 6 4 16) = true := by
  decide +kernel
theorem u6_4_17 :
    (!st2 6 4 17 || L3 6 4 17) = true := by
  decide +kernel
theorem u6_4_18 :
    (!st2 6 4 18 || L3 6 4 18) = true := by
  decide +kernel
theorem u6_4_19 :
    (!st2 6 4 19 || L3 6 4 19) = true := by
  decide +kernel
theorem v6_4 : L2 6 4 = true :=
  allBelow_of_forall fun m hm => by
    interval_cases m
    exacts [u6_4_0, u6_4_1, u6_4_2, u6_4_3, u6_4_4, u6_4_5, u6_4_6, u6_4_7, u6_4_8, u6_4_9,
      u6_4_10, u6_4_11, u6_4_12, u6_4_13, u6_4_14, u6_4_15, u6_4_16, u6_4_17, u6_4_18,
      u6_4_19]
theorem t6_4 : (!st1 6 4 || L2 6 4) = true := by
  rw [v6_4, Bool.or_true]
theorem u6_5_0 :
    (!st2 6 5 0 || L3 6 5 0) = true := by
  decide +kernel
theorem u6_5_1 :
    (!st2 6 5 1 || L3 6 5 1) = true := by
  decide +kernel
theorem u6_5_2 :
    (!st2 6 5 2 || L3 6 5 2) = true := by
  decide +kernel
theorem u6_5_3 :
    (!st2 6 5 3 || L3 6 5 3) = true := by
  decide +kernel
theorem u6_5_4 :
    (!st2 6 5 4 || L3 6 5 4) = true := by
  decide +kernel
theorem u6_5_5 :
    (!st2 6 5 5 || L3 6 5 5) = true := by
  decide +kernel
theorem u6_5_6 :
    (!st2 6 5 6 || L3 6 5 6) = true := by
  decide +kernel
theorem u6_5_7 :
    (!st2 6 5 7 || L3 6 5 7) = true := by
  decide +kernel
theorem u6_5_8 :
    (!st2 6 5 8 || L3 6 5 8) = true := by
  decide +kernel
theorem u6_5_9 :
    (!st2 6 5 9 || L3 6 5 9) = true := by
  decide +kernel
theorem u6_5_10 :
    (!st2 6 5 10 || L3 6 5 10) = true := by
  decide +kernel
theorem u6_5_11 :
    (!st2 6 5 11 || L3 6 5 11) = true := by
  decide +kernel
theorem u6_5_12 :
    (!st2 6 5 12 || L3 6 5 12) = true := by
  decide +kernel
theorem u6_5_13 :
    (!st2 6 5 13 || L3 6 5 13) = true := by
  decide +kernel
theorem u6_5_14 :
    (!st2 6 5 14 || L3 6 5 14) = true := by
  decide +kernel
theorem u6_5_15 :
    (!st2 6 5 15 || L3 6 5 15) = true := by
  decide +kernel
theorem u6_5_16 :
    (!st2 6 5 16 || L3 6 5 16) = true := by
  decide +kernel
theorem u6_5_17 :
    (!st2 6 5 17 || L3 6 5 17) = true := by
  decide +kernel
theorem u6_5_18 :
    (!st2 6 5 18 || L3 6 5 18) = true := by
  decide +kernel
theorem u6_5_19 :
    (!st2 6 5 19 || L3 6 5 19) = true := by
  decide +kernel
theorem v6_5 : L2 6 5 = true :=
  allBelow_of_forall fun m hm => by
    interval_cases m
    exacts [u6_5_0, u6_5_1, u6_5_2, u6_5_3, u6_5_4, u6_5_5, u6_5_6, u6_5_7, u6_5_8, u6_5_9,
      u6_5_10, u6_5_11, u6_5_12, u6_5_13, u6_5_14, u6_5_15, u6_5_16, u6_5_17, u6_5_18,
      u6_5_19]
theorem t6_5 : (!st1 6 5 || L2 6 5) = true := by
  rw [v6_5, Bool.or_true]
theorem u6_6_0 :
    (!st2 6 6 0 || L3 6 6 0) = true := by
  decide +kernel
theorem u6_6_1 :
    (!st2 6 6 1 || L3 6 6 1) = true := by
  decide +kernel
theorem u6_6_2 :
    (!st2 6 6 2 || L3 6 6 2) = true := by
  decide +kernel
theorem u6_6_3 :
    (!st2 6 6 3 || L3 6 6 3) = true := by
  decide +kernel
theorem u6_6_4 :
    (!st2 6 6 4 || L3 6 6 4) = true := by
  decide +kernel
theorem u6_6_5 :
    (!st2 6 6 5 || L3 6 6 5) = true := by
  decide +kernel
theorem u6_6_6 :
    (!st2 6 6 6 || L3 6 6 6) = true := by
  decide +kernel
theorem u6_6_7 :
    (!st2 6 6 7 || L3 6 6 7) = true := by
  decide +kernel
theorem u6_6_8 :
    (!st2 6 6 8 || L3 6 6 8) = true := by
  decide +kernel
theorem u6_6_9 :
    (!st2 6 6 9 || L3 6 6 9) = true := by
  decide +kernel
theorem u6_6_10 :
    (!st2 6 6 10 || L3 6 6 10) = true := by
  decide +kernel
theorem u6_6_11 :
    (!st2 6 6 11 || L3 6 6 11) = true := by
  decide +kernel
theorem u6_6_12 :
    (!st2 6 6 12 || L3 6 6 12) = true := by
  decide +kernel
theorem u6_6_13 :
    (!st2 6 6 13 || L3 6 6 13) = true := by
  decide +kernel
theorem u6_6_14 :
    (!st2 6 6 14 || L3 6 6 14) = true := by
  decide +kernel
theorem u6_6_15 :
    (!st2 6 6 15 || L3 6 6 15) = true := by
  decide +kernel
theorem u6_6_16 :
    (!st2 6 6 16 || L3 6 6 16) = true := by
  decide +kernel
theorem u6_6_17 :
    (!st2 6 6 17 || L3 6 6 17) = true := by
  decide +kernel
theorem u6_6_18 :
    (!st2 6 6 18 || L3 6 6 18) = true := by
  decide +kernel
theorem u6_6_19 :
    (!st2 6 6 19 || L3 6 6 19) = true := by
  decide +kernel
theorem v6_6 : L2 6 6 = true :=
  allBelow_of_forall fun m hm => by
    interval_cases m
    exacts [u6_6_0, u6_6_1, u6_6_2, u6_6_3, u6_6_4, u6_6_5, u6_6_6, u6_6_7, u6_6_8, u6_6_9,
      u6_6_10, u6_6_11, u6_6_12, u6_6_13, u6_6_14, u6_6_15, u6_6_16, u6_6_17, u6_6_18,
      u6_6_19]
theorem t6_6 : (!st1 6 6 || L2 6 6) = true := by
  rw [v6_6, Bool.or_true]
theorem u6_7_0 :
    (!st2 6 7 0 || L3 6 7 0) = true := by
  decide +kernel
theorem u6_7_1 :
    (!st2 6 7 1 || L3 6 7 1) = true := by
  decide +kernel
theorem u6_7_2 :
    (!st2 6 7 2 || L3 6 7 2) = true := by
  decide +kernel
theorem u6_7_3 :
    (!st2 6 7 3 || L3 6 7 3) = true := by
  decide +kernel
theorem u6_7_4 :
    (!st2 6 7 4 || L3 6 7 4) = true := by
  decide +kernel
theorem u6_7_5 :
    (!st2 6 7 5 || L3 6 7 5) = true := by
  decide +kernel
theorem u6_7_6 :
    (!st2 6 7 6 || L3 6 7 6) = true := by
  decide +kernel
theorem u6_7_7 :
    (!st2 6 7 7 || L3 6 7 7) = true := by
  decide +kernel
theorem u6_7_8 :
    (!st2 6 7 8 || L3 6 7 8) = true := by
  decide +kernel
theorem u6_7_9 :
    (!st2 6 7 9 || L3 6 7 9) = true := by
  decide +kernel
theorem u6_7_10 :
    (!st2 6 7 10 || L3 6 7 10) = true := by
  decide +kernel
theorem u6_7_11 :
    (!st2 6 7 11 || L3 6 7 11) = true := by
  decide +kernel
theorem u6_7_12 :
    (!st2 6 7 12 || L3 6 7 12) = true := by
  decide +kernel
theorem u6_7_13 :
    (!st2 6 7 13 || L3 6 7 13) = true := by
  decide +kernel
theorem u6_7_14 :
    (!st2 6 7 14 || L3 6 7 14) = true := by
  decide +kernel
theorem u6_7_15 :
    (!st2 6 7 15 || L3 6 7 15) = true := by
  decide +kernel
theorem u6_7_16 :
    (!st2 6 7 16 || L3 6 7 16) = true := by
  decide +kernel
theorem u6_7_17 :
    (!st2 6 7 17 || L3 6 7 17) = true := by
  decide +kernel
theorem u6_7_18 :
    (!st2 6 7 18 || L3 6 7 18) = true := by
  decide +kernel
theorem u6_7_19 :
    (!st2 6 7 19 || L3 6 7 19) = true := by
  decide +kernel
theorem v6_7 : L2 6 7 = true :=
  allBelow_of_forall fun m hm => by
    interval_cases m
    exacts [u6_7_0, u6_7_1, u6_7_2, u6_7_3, u6_7_4, u6_7_5, u6_7_6, u6_7_7, u6_7_8, u6_7_9,
      u6_7_10, u6_7_11, u6_7_12, u6_7_13, u6_7_14, u6_7_15, u6_7_16, u6_7_17, u6_7_18,
      u6_7_19]
theorem t6_7 : (!st1 6 7 || L2 6 7) = true := by
  rw [v6_7, Bool.or_true]
theorem u6_8_0 :
    (!st2 6 8 0 || L3 6 8 0) = true := by
  decide +kernel
theorem u6_8_1 :
    (!st2 6 8 1 || L3 6 8 1) = true := by
  decide +kernel
theorem u6_8_2 :
    (!st2 6 8 2 || L3 6 8 2) = true := by
  decide +kernel
theorem u6_8_3 :
    (!st2 6 8 3 || L3 6 8 3) = true := by
  decide +kernel
theorem u6_8_4 :
    (!st2 6 8 4 || L3 6 8 4) = true := by
  decide +kernel
theorem u6_8_5 :
    (!st2 6 8 5 || L3 6 8 5) = true := by
  decide +kernel
theorem u6_8_6 :
    (!st2 6 8 6 || L3 6 8 6) = true := by
  decide +kernel
theorem u6_8_7 :
    (!st2 6 8 7 || L3 6 8 7) = true := by
  decide +kernel
theorem u6_8_8 :
    (!st2 6 8 8 || L3 6 8 8) = true := by
  decide +kernel
theorem u6_8_9 :
    (!st2 6 8 9 || L3 6 8 9) = true := by
  decide +kernel
theorem u6_8_10 :
    (!st2 6 8 10 || L3 6 8 10) = true := by
  decide +kernel
theorem u6_8_11 :
    (!st2 6 8 11 || L3 6 8 11) = true := by
  decide +kernel
theorem u6_8_12 :
    (!st2 6 8 12 || L3 6 8 12) = true := by
  decide +kernel
theorem u6_8_13 :
    (!st2 6 8 13 || L3 6 8 13) = true := by
  decide +kernel
theorem u6_8_14 :
    (!st2 6 8 14 || L3 6 8 14) = true := by
  decide +kernel
theorem u6_8_15 :
    (!st2 6 8 15 || L3 6 8 15) = true := by
  decide +kernel
theorem u6_8_16 :
    (!st2 6 8 16 || L3 6 8 16) = true := by
  decide +kernel
theorem u6_8_17 :
    (!st2 6 8 17 || L3 6 8 17) = true := by
  decide +kernel
theorem u6_8_18 :
    (!st2 6 8 18 || L3 6 8 18) = true := by
  decide +kernel
theorem u6_8_19 :
    (!st2 6 8 19 || L3 6 8 19) = true := by
  decide +kernel
theorem v6_8 : L2 6 8 = true :=
  allBelow_of_forall fun m hm => by
    interval_cases m
    exacts [u6_8_0, u6_8_1, u6_8_2, u6_8_3, u6_8_4, u6_8_5, u6_8_6, u6_8_7, u6_8_8, u6_8_9,
      u6_8_10, u6_8_11, u6_8_12, u6_8_13, u6_8_14, u6_8_15, u6_8_16, u6_8_17, u6_8_18,
      u6_8_19]
theorem t6_8 : (!st1 6 8 || L2 6 8) = true := by
  rw [v6_8, Bool.or_true]
theorem t6_9 : (!st1 6 9 || L2 6 9) = true := by
  decide +kernel
theorem t6_10 : (!st1 6 10 || L2 6 10) = true := by
  decide +kernel
theorem t6_11 : (!st1 6 11 || L2 6 11) = true := by
  decide +kernel
theorem t6_12 : (!st1 6 12 || L2 6 12) = true := by
  decide +kernel
theorem t6_13 : (!st1 6 13 || L2 6 13) = true := by
  decide +kernel
theorem t6_14 : (!st1 6 14 || L2 6 14) = true := by
  decide +kernel
theorem t6_15 : (!st1 6 15 || L2 6 15) = true := by
  decide +kernel
theorem t6_16 : (!st1 6 16 || L2 6 16) = true := by
  decide +kernel
theorem t6_17 : (!st1 6 17 || L2 6 17) = true := by
  decide +kernel
theorem t6_18 : (!st1 6 18 || L2 6 18) = true := by
  decide +kernel
theorem t6_19 : (!st1 6 19 || L2 6 19) = true := by
  decide +kernel

theorem c6 : L1 6 = true :=
  allBelow_of_forall fun m hm => by
    interval_cases m
    exacts [t6_0, t6_1, t6_2, t6_3, t6_4, t6_5, t6_6, t6_7, t6_8, t6_9, t6_10, t6_11, t6_12,
      t6_13, t6_14, t6_15, t6_16, t6_17, t6_18, t6_19]

end CertifiedZustSplitN10M05
