/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.CertifiedZustSplitN10M05S8_9P0
public import GromovFillingArea.CertifiedZustSplitN10M05S8_9P1
public import GromovFillingArea.CertifiedZustSplitN10M05S8_9P2
public import GromovFillingArea.CertifiedZustSplitN10M05S8_9P3
public import Mathlib.Tactic.IntervalCases

/-! Slice `(a0, a1) = (8, 9)` of the kernel box enumeration of
`CertifiedZustSplitN10M05`. -/

@[expose] public section

namespace CertifiedZustSplitN10M05

open CertifiedBoxLP CertifiedLP CertifiedBoxWalk

set_option Elab.async false

theorem v8_9 : L2 8 9 = true :=
  allBelow_of_forall fun m hm => by
    interval_cases m
    exacts [u8_9_0, u8_9_1, u8_9_2, u8_9_3, u8_9_4, u8_9_5, u8_9_6, u8_9_7, u8_9_8, u8_9_9,
      u8_9_10, u8_9_11, u8_9_12, u8_9_13, u8_9_14, u8_9_15, u8_9_16, u8_9_17, u8_9_18,
      u8_9_19]

end CertifiedZustSplitN10M05
