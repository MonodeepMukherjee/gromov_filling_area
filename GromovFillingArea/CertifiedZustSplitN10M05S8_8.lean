/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.CertifiedZustSplitN10M05S8_8P0
public import GromovFillingArea.CertifiedZustSplitN10M05S8_8P1
public import GromovFillingArea.CertifiedZustSplitN10M05S8_8P2
public import GromovFillingArea.CertifiedZustSplitN10M05S8_8P3
public import Mathlib.Tactic.IntervalCases

/-! Slice `(a0, a1) = (8, 8)` of the kernel box enumeration of
`CertifiedZustSplitN10M05`. -/

@[expose] public section

namespace CertifiedZustSplitN10M05

open CertifiedBoxLP CertifiedLP CertifiedBoxWalk

set_option Elab.async false

theorem v8_8 : L2 8 8 = true :=
  allBelow_of_forall fun m hm => by
    interval_cases m
    exacts [u8_8_0, u8_8_1, u8_8_2, u8_8_3, u8_8_4, u8_8_5, u8_8_6, u8_8_7, u8_8_8, u8_8_9,
      u8_8_10, u8_8_11, u8_8_12, u8_8_13, u8_8_14, u8_8_15, u8_8_16, u8_8_17, u8_8_18,
      u8_8_19]

end CertifiedZustSplitN10M05
