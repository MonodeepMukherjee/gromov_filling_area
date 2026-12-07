#!/usr/bin/env python3
"""Cell-area (Lebesgue measure) module for the split box certificates
(`CertifiedZustSplit<Name>`), e.g. n = 10 mesh 1/2.

Thin wrapper around `scripts/certify_cell_areas.py` (unchanged; other sessions own it): runs
its generator with two text patches,
  * the `obj_measure` docstring bullet is wrapped (it exceeds 100 columns for large `D`),
  * the module imports `CertifiedZustSplit<Name>Data` (where `AN*`, `G`, `D`, `Da` live)
    instead of the main module, so it builds independently of the slice chain.
No numerics (pure text generation). Usage:
    python3 scripts/certify_cell_areas_split.py --n 10 --u 2 --name N10M05 --D 1000000 \
        --V 11301441/200000 --objN 452057640 --prefix CertifiedZustSplit
"""
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
src = open(os.path.join(HERE, "certify_cell_areas.py")).read()

old_doc = ("* `obj_measure`: `∑_k ({n}-k) ∑_(a,b) |cell a × cell b ∩ R_k| · G k a b / {D} = "
           "{Vs}`.")
new_doc = ("* `obj_measure`: `∑_k ({n}-k) ∑_(a,b) |cell a × cell b ∩ R_k| · G k a b / {D}\n"
           "  = {Vs}`.")
old_imp = "public import GromovFillingArea.{pf}{name}\n"
new_imp = "public import GromovFillingArea.{pf}{name}Data\n"
old_doc2 = ("/-- **Objective as Lebesgue measure**: `∑_k ({n}-k) ∫_(R_k) F_k = {Vs}` "
            "for the certified step\n")
new_doc2 = ("/-- **Objective as Lebesgue measure**: `∑_k ({n}-k) ∫_(R_k) F_k = {Vs}`\n"
            "for the certified step\n")
for old, new in [(old_doc, new_doc), (old_imp, new_imp), (old_doc2, new_doc2)]:
    assert src.count(old) == 1, old
    src = src.replace(old, new)

g = {"__name__": "__main__", "__file__": os.path.join(HERE, "certify_cell_areas.py")}
sys.argv[0] = g["__file__"]
exec(compile(src, g["__file__"], "exec"), g)
