/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.CertifiedZustSplitN10M05S8_10P0
public import GromovFillingArea.CertifiedZustSplitN10M05S8_10P1
public import GromovFillingArea.CertifiedZustSplitN10M05S8_10P2
public import GromovFillingArea.CertifiedZustSplitN10M05S8_10P3
public import Mathlib.Tactic.IntervalCases

/-! Slice `(a0, a1) = (8, 10)` of the kernel box enumeration of
`CertifiedZustSplitN10M05`. -/

@[expose] public section

namespace CertifiedZustSplitN10M05

open CertifiedBoxLP CertifiedLP CertifiedBoxWalk

set_option Elab.async false

theorem v8_10 : L2 8 10 = true :=
  allBelow_of_forall fun m hm => by
    interval_cases m
    exacts [u8_10_0, u8_10_1, u8_10_2, u8_10_3, u8_10_4, u8_10_5, u8_10_6, u8_10_7, u8_10_8,
      u8_10_9, u8_10_10, u8_10_11, u8_10_12, u8_10_13, u8_10_14, u8_10_15, u8_10_16, u8_10_17,
      u8_10_18, u8_10_19]

end CertifiedZustSplitN10M05
