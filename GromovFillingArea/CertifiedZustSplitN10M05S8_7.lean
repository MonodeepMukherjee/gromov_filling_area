/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.CertifiedZustSplitN10M05S8_7P0
public import GromovFillingArea.CertifiedZustSplitN10M05S8_7P1
public import GromovFillingArea.CertifiedZustSplitN10M05S8_7P2
public import GromovFillingArea.CertifiedZustSplitN10M05S8_7P3
public import Mathlib.Tactic.IntervalCases

/-! Slice `(a0, a1) = (8, 7)` of the kernel box enumeration of
`CertifiedZustSplitN10M05`. -/

@[expose] public section

namespace CertifiedZustSplitN10M05

open CertifiedBoxLP CertifiedLP CertifiedBoxWalk

set_option Elab.async false

theorem v8_7 : L2 8 7 = true :=
  allBelow_of_forall fun m hm => by
    interval_cases m
    exacts [u8_7_0, u8_7_1, u8_7_2, u8_7_3, u8_7_4, u8_7_5, u8_7_6, u8_7_7, u8_7_8, u8_7_9,
      u8_7_10, u8_7_11, u8_7_12, u8_7_13, u8_7_14, u8_7_15, u8_7_16, u8_7_17, u8_7_18,
      u8_7_19]

end CertifiedZustSplitN10M05
