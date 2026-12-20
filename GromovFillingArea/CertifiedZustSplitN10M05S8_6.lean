/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.CertifiedZustSplitN10M05S8_6P0
public import GromovFillingArea.CertifiedZustSplitN10M05S8_6P1
public import GromovFillingArea.CertifiedZustSplitN10M05S8_6P2
public import GromovFillingArea.CertifiedZustSplitN10M05S8_6P3
public import Mathlib.Tactic.IntervalCases

/-! Slice `(a0, a1) = (8, 6)` of the kernel box enumeration of
`CertifiedZustSplitN10M05`. -/

@[expose] public section

namespace CertifiedZustSplitN10M05

open CertifiedBoxLP CertifiedLP CertifiedBoxWalk

set_option Elab.async false

theorem v8_6 : L2 8 6 = true :=
  allBelow_of_forall fun m hm => by
    interval_cases m
    exacts [u8_6_0, u8_6_1, u8_6_2, u8_6_3, u8_6_4, u8_6_5, u8_6_6, u8_6_7, u8_6_8, u8_6_9,
      u8_6_10, u8_6_11, u8_6_12, u8_6_13, u8_6_14, u8_6_15, u8_6_16, u8_6_17, u8_6_18,
      u8_6_19]

end CertifiedZustSplitN10M05
