# McShane–Whitney · metric coarea · Kantorovich W₁ — results (Attack #10)

*Run 2026-12-18. Script: `experiments/run_mcshane_coarea_ot_attack.py` (2 workers under `scripts/memguard.py`).
Raw data: `results/mcshane_coarea_ot/configs.jsonl`, `floor_sup_search.json`. Lean:
`GromovFillingArea/OptimalTransport/McShaneCoareaDuality.lean` ([PASS], 0 warnings, no sorry or
axiom). Figure: `visuals/mcshane_whitney_coarea_attack.png`.*

**Bottom line.** The McShane–coarea–OT coupling yields a **genus-independent** lower bound
`Area ≥ π²/2 ≈ 4.935`, not `2π`. Both the numerics and a short argument show that this is the
**ceiling of the method** whenever level sets are bounded below only by boundary chords. The
remaining gap `2π − π²/2 ≈ 1.348` (formally: `chord_gap_gt`) is the whole difficulty of the
conjecture, so this attack does not prove it for any genus.

## 1. The coupling (what is proved, what is not)

Let `M` be a filling of `S¹` (length `2π`) with `d_M ≥ d_{S¹}` on `∂M`. Then `d_M = d_{S¹}` on
`∂M`, so every 1-Lipschitz `f : S¹ → ℝ` is 1-Lipschitz on `(∂M, d_M)`.

1. **Extensions (Lean, any metric space, any topology).** `f̃ = sup_y (f(y) − d(·, y))` and
   `f̂ = inf_y (f(y) + d(·, y))` agree with `f` on `∂M`, are 1-Lipschitz, and sandwich every
   1-Lipschitz extension: `f̃ ≤ F ≤ f̂`.
2. **Dipole potentials.** For `δ_p → δ_{−p}`, `W₁ = π` and `f = d_{S¹}(·, p)` is an optimal
   Kantorovich potential. Its Whitney extension is exactly `d_M(·, p)` (Lean: `whitneyExt_dist`).
   Its McShane extension is `π − d_M(·, −p)`. Both have `|∇| = 1` a.e., so the coarea formula
   gives an **identity**: `Area(M) = ∫₀^π H¹({d_M(·, p) = t}) dt`. The numerical coarea
   efficiency `∫|∇f|/Area` is `1.000 ± 0.006` in every run.
3. **Chord floor.** For `0 < t < π`, the level set `{d_M(·, p) = t}` separates the boundary
   arc around `p` from the arc around `−p`. Its boundary in the mod-2 sense is the two points at
   distance `t` from `p`, so it contains a path joining them. That holds in every genus, because
   a mod-2 1-chain with two boundary points contains a path between them. So
   `H¹ ≥ min(2t, 2π − 2t)`, and `Area ≥ ∫₀^π min(2t, 2π−2t) dt = π²/2` (Lean:
   `integral_chordFloor`, `integral_ge_of_chordFloor_le`).
4. **Why it stops at π²/2.** On the hemisphere the slice is a half circle of length `π sin t`
   (Lean: `integral_hemisphereSlice = 2π`, `chordFloor_le_hemisphereSlice`). The chord floor
   replaces each slice by the boundary geodesic between its endpoints and loses
   `π sin t − min(2t, 2π − 2t)`. For a general boundary potential with two crossings per level,
   the superlevel arc shrinks at a rate of at least 2. Changing variables gives
   `∫ floor ≤ ½∫₀^{2π} min(ℓ, 2π−ℓ) dℓ = π²/2`, so no 1-Lipschitz boundary potential beats the
   dipole. This argument is on paper only; it is not formalized. A random search over 4000
   Lipschitz-normalized Fourier potentials (orders 1–6) found at most 3.999 (`cos θ` type),
   against 4.9348 for the dipole (= π²/2 to 7 digits).

Higher-genus handles never **shorten** slices: a level set that crosses a handle picks up about
one waist (`ℓ`) per crossing (panel C). Handles therefore cannot push the coarea integral below
the chord floor. That re-proves the genus-independent π²/2 bound. It says nothing about the band
between π²/2 and 2π.

## 2. Numerical model

* `M_g` = round unit hemisphere with `2g` geodesic discs of radius `r` removed. Each removed pair
  is joined by a flat cylinder with waist `ℓ = 2π sin r` and length `L`, glued isometrically.
  The grid is `g ∈ {0..4}`, `ℓ ∈ {0.05, 0.25, 0.75, 1.5, 2.5}`, `L ∈ {0.5, 1.5}`, with
  `N = 256` and `512` boundary nodes, 82 configurations in all.
* Distances come from Dijkstra on a 3-hop stencil with exact chart geodesics (great-circle arcs,
  flat-cylinder geodesics). On the hemisphere the relative error against the exact distance is
  0.4% mean and 2.1% max.
* Admissibility test: `max_{a,b∈∂M} (d_{S¹} − d_M) ≤ 0.02`.
* The `W₁` LP is the Kantorovich dual on the cycle graph, solved with HiGHS, for the upper
  semicircle transported to the lower one. It matches the closed form `π/4` to 8e-16.
* Slice profiles are exact for piecewise-linear potentials.

**Findings**

* 78 of 82 surfaces were built. The 4 failures are `g = 4`, `ℓ = 2.5`: 8 discs do not fit.
* Of the 78, 30 are admissible (2 of genus 0, 28 with handles). Every `L = 0.5` handle is a
  **shortcut**, with boundary-distance defects of 0.56–1.95. Inadmissible surfaces are outside
  the conjecture.
* Every admissible handled surface has `Area − 2π ≥ +0.074`. The minimum is `g = 1`,
  `ℓ = 0.05`, `L = 1.5`. Area always equals `2π − 4πg(1 − cos r) + gℓL` to within 1.7e-3, which
  checks the mesh.
* On every admissible surface the slice profile satisfies `H¹ ≥ chord floor` at 100% of the
  levels. On inadmissible ones it fails at up to 19% of the levels. There the chord floor is invalid,
  because it assumes `d_M = d_{S¹}` on the boundary.
* The McShane and Whitney extensions of the LP potential give coarea integrals that differ by
  at most 0.014. Boundary agreement `max |f̃ − f|` is at most 8e-13 when the surface is admissible and up to
  1.54 when it is not. It is a useful admissibility detector, though not a perfect one: some
  inadmissible surfaces still agree, when the shortcut does not affect the chosen potential.

These model surfaces are a one-parameter family of handle attachments to the extremal
hemisphere, not a search over all fillings. They test the method, not the conjecture.

## 3. Full table

`eff` = `∫|∇f| dA / Area`; `floor int` = `∫ chord floor`; `H>=floor` = fraction of levels with
`H¹ ≥ floor − 0.05`; `bdry err` = `max |f̃ − f|` on `∂M`.

| N | g | ell | L | V | Area | Area-2pi | shortcut | adm | eff(d_p) | eff(LP McS) | floor int | H>=floor | bdry err |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| 256 | 0 | 0.0 | 0.0 | 12299 | 6.2824 | -0.0008 | 0.000 | Y | 1.0032 | 1.0033 | 4.9348 | 1.000 | 1.9e-13 |
| 256 | 1 | 0.05 | 0.5 | 18451 | 6.3070 | +0.0238 | 0.604 | N | 1.0033 | 1.0003 | 4.9348 | 1.000 | 5.3e-01 |
| 256 | 1 | 0.05 | 1.5 | 22291 | 6.3570 | +0.0738 | 0.000 | Y | 1.0032 | 1.0033 | 4.9348 | 1.000 | 1.9e-13 |
| 256 | 1 | 0.25 | 0.5 | 13513 | 6.3975 | +0.1144 | 0.652 | N | 1.0032 | 1.0006 | 4.9348 | 1.000 | 5.8e-01 |
| 256 | 1 | 0.25 | 1.5 | 15817 | 6.6475 | +0.3644 | 0.000 | Y | 1.0036 | 1.0037 | 4.9348 | 1.000 | 1.9e-13 |
| 256 | 1 | 0.75 | 0.5 | 12744 | 6.5681 | +0.2850 | 0.714 | N | 1.0025 | 1.0000 | 4.9348 | 1.000 | 6.4e-01 |
| 256 | 1 | 0.75 | 1.5 | 14015 | 7.3181 | +1.0350 | 0.000 | Y | 1.0020 | 1.0025 | 4.9348 | 1.000 | 1.9e-13 |
| 256 | 1 | 1.5 | 0.5 | 12854 | 6.6697 | +0.3865 | 0.685 | N | 1.0015 | 1.0007 | 4.9342 | 1.000 | 6.3e-01 |
| 256 | 1 | 1.5 | 1.5 | 15396 | 8.1697 | +1.8865 | 0.000 | Y | 1.0018 | 1.0027 | 4.9348 | 1.000 | 1.9e-13 |
| 256 | 1 | 2.5 | 0.5 | 12350 | 6.4955 | +0.2123 | 1.413 | N | 1.0006 | 1.0004 | 4.7859 | 0.880 | 1.0e+00 |
| 256 | 1 | 2.5 | 1.5 | 16532 | 8.9955 | +2.7123 | 0.621 | N | 1.0026 | 1.0028 | 4.9348 | 1.000 | 2.5e-01 |
| 256 | 2 | 0.05 | 0.5 | 24606 | 6.3316 | +0.0484 | 0.604 | N | 1.0013 | 1.0003 | 4.8450 | 0.925 | 5.3e-01 |
| 256 | 2 | 0.05 | 1.5 | 32286 | 6.4316 | +0.1484 | 0.000 | Y | 1.0033 | 1.0032 | 4.9348 | 1.000 | 1.9e-13 |
| 256 | 2 | 0.25 | 0.5 | 14730 | 6.5127 | +0.2295 | 0.652 | N | 1.0014 | 1.0005 | 4.8283 | 0.917 | 5.8e-01 |
| 256 | 2 | 0.25 | 1.5 | 19338 | 7.0127 | +0.7295 | 0.000 | Y | 1.0040 | 1.0039 | 4.9348 | 1.000 | 1.9e-13 |
| 256 | 2 | 0.75 | 0.5 | 13193 | 6.8539 | +0.5707 | 0.714 | N | 1.0001 | 0.9993 | 4.7992 | 0.892 | 6.4e-01 |
| 256 | 2 | 0.75 | 1.5 | 15735 | 8.3539 | +2.0707 | 0.000 | Y | 1.0014 | 1.0018 | 4.9348 | 1.000 | 1.9e-13 |
| 256 | 2 | 1.5 | 0.5 | 13401 | 7.0569 | +0.7738 | 0.685 | N | 0.9997 | 1.0002 | 4.7829 | 0.863 | 6.3e-01 |
| 256 | 2 | 1.5 | 1.5 | 18485 | 10.0569 | +3.7738 | 0.000 | Y | 1.0013 | 1.0018 | 4.9348 | 1.000 | 1.9e-13 |
| 256 | 2 | 2.5 | 0.5 | 12407 | 6.7087 | +0.4255 | 1.413 | N | 1.0004 | 0.9990 | 4.6528 | 0.913 | 1.0e+00 |
| 256 | 2 | 2.5 | 1.5 | 20771 | 11.7087 | +5.4255 | 0.621 | N | 1.0030 | 1.0027 | 4.9348 | 1.000 | 2.5e-01 |
| 256 | 3 | 0.05 | 0.5 | 30758 | 6.3562 | +0.0730 | 0.604 | N | 1.0013 | 1.0004 | 4.8450 | 0.925 | 5.3e-01 |
| 256 | 3 | 0.05 | 1.5 | 42278 | 6.5062 | +0.2230 | 0.000 | Y | 1.0032 | 1.0032 | 4.9348 | 1.000 | 1.9e-13 |
| 256 | 3 | 0.25 | 0.5 | 15943 | 6.6279 | +0.3447 | 0.652 | N | 1.0013 | 1.0004 | 4.8283 | 0.917 | 5.8e-01 |
| 256 | 3 | 0.25 | 1.5 | 22855 | 7.3779 | +1.0947 | 0.000 | Y | 1.0043 | 1.0042 | 4.9348 | 1.000 | 1.9e-13 |
| 256 | 3 | 0.75 | 0.5 | 13641 | 7.1397 | +0.8565 | 0.948 | N | 0.9983 | 0.9983 | 4.5928 | 0.813 | 8.5e-01 |
| 256 | 3 | 0.75 | 1.5 | 17454 | 9.3897 | +3.1065 | 0.000 | Y | 1.0013 | 1.0015 | 4.9348 | 1.000 | 1.9e-13 |
| 256 | 3 | 1.5 | 0.5 | 13949 | 7.4442 | +1.1610 | 1.916 | N | 0.9975 | 0.9991 | 3.7149 | 0.863 | 6.3e-01 |
| 256 | 3 | 1.5 | 1.5 | 21575 | 11.9442 | +5.6610 | 1.078 | N | 1.0012 | 1.0009 | 4.5878 | 0.900 | 1.9e-13 |
| 256 | 3 | 2.5 | 0.5 | 12443 | 6.9218 | +0.6386 | 1.771 | N | 0.9991 | 0.9994 | 3.4884 | 0.871 | 1.5e+00 |
| 256 | 3 | 2.5 | 1.5 | 24989 | 14.4218 | +8.1386 | 1.007 | N | 1.0025 | 1.0033 | 4.6318 | 0.979 | 7.9e-01 |
| 256 | 4 | 0.05 | 0.5 | 36911 | 6.3808 | +0.0976 | 1.563 | N | 0.9997 | 0.9986 | 4.5610 | 0.925 | 7.6e-01 |
| 256 | 4 | 0.05 | 1.5 | 52271 | 6.5808 | +0.2976 | 0.565 | N | 1.0025 | 1.0032 | 4.9293 | 0.992 | 1.9e-13 |
| 256 | 4 | 0.25 | 0.5 | 17155 | 6.7430 | +0.4599 | 1.615 | N | 0.9998 | 0.9986 | 4.5275 | 0.921 | 8.2e-01 |
| 256 | 4 | 0.25 | 1.5 | 26371 | 7.7430 | +1.4599 | 0.615 | N | 1.0041 | 1.0045 | 4.9242 | 0.983 | 1.9e-13 |
| 256 | 4 | 0.75 | 0.5 | 14087 | 7.4255 | +1.1423 | 0.948 | N | 0.9978 | 0.9974 | 4.5953 | 0.855 | 8.5e-01 |
| 256 | 4 | 0.75 | 1.5 | 19171 | 10.4255 | +4.1423 | 0.000 | Y | 1.0012 | 1.0009 | 4.9348 | 1.000 | 1.9e-13 |
| 256 | 4 | 1.5 | 0.5 | 14499 | 7.8315 | +1.5483 | 1.916 | N | 0.9973 | 0.9987 | 3.6601 | 0.892 | 6.3e-01 |
| 256 | 4 | 1.5 | 1.5 | 24667 | 13.8315 | +7.5483 | 1.078 | N | 1.0010 | 1.0008 | 4.8991 | 0.988 | 1.9e-13 |
| 256 | 4 | 2.5 | 0.5 | – | infeasible_placement | | | | | | | | |
| 256 | 4 | 2.5 | 1.5 | – | infeasible_placement | | | | | | | | |
| 512 | 0 | 0.0 | 0.0 | 48687 | 6.2830 | -0.0002 | 0.000 | Y | 1.0037 | 1.0037 | 4.9348 | 1.000 | 7.6e-13 |
| 512 | 1 | 0.05 | 0.5 | 54698 | 6.3076 | +0.0244 | 0.648 | N | 1.0038 | 1.0025 | 4.9348 | 1.000 | 5.8e-01 |
| 512 | 1 | 0.05 | 1.5 | 58538 | 6.3576 | +0.0744 | 0.000 | Y | 1.0037 | 1.0037 | 4.9348 | 1.000 | 7.6e-13 |
| 512 | 1 | 0.25 | 0.5 | 49757 | 6.3981 | +0.1150 | 0.697 | N | 1.0037 | 1.0025 | 4.9348 | 1.000 | 6.3e-01 |
| 512 | 1 | 0.25 | 1.5 | 52061 | 6.6481 | +0.3650 | 0.000 | Y | 1.0041 | 1.0041 | 4.9348 | 1.000 | 7.6e-13 |
| 512 | 1 | 0.75 | 0.5 | 50559 | 6.5683 | +0.2851 | 0.729 | N | 1.0033 | 1.0023 | 4.9347 | 1.000 | 6.7e-01 |
| 512 | 1 | 0.75 | 1.5 | 55643 | 7.3183 | +1.0351 | 0.000 | Y | 1.0040 | 1.0045 | 4.9348 | 1.000 | 7.6e-13 |
| 512 | 1 | 1.5 | 0.5 | 50841 | 6.6698 | +0.3866 | 0.707 | N | 1.0035 | 1.0024 | 4.9342 | 1.000 | 6.5e-01 |
| 512 | 1 | 1.5 | 1.5 | 60927 | 8.1698 | +1.8866 | 0.000 | Y | 1.0040 | 1.0045 | 4.9348 | 1.000 | 7.6e-13 |
| 512 | 1 | 2.5 | 0.5 | 48909 | 6.4956 | +0.2124 | 0.629 | N | 1.0036 | 1.0039 | 4.9339 | 0.942 | 5.6e-01 |
| 512 | 1 | 2.5 | 1.5 | 65637 | 8.9956 | +2.7124 | 0.000 | Y | 1.0044 | 1.0051 | 4.9348 | 1.000 | 7.6e-13 |
| 512 | 2 | 0.05 | 0.5 | 60707 | 6.3322 | +0.0490 | 0.648 | N | 1.0031 | 1.0025 | 4.8407 | 0.925 | 5.8e-01 |
| 512 | 2 | 0.05 | 1.5 | 68387 | 6.4322 | +0.1490 | 0.000 | Y | 1.0037 | 1.0037 | 4.9348 | 1.000 | 7.6e-13 |
| 512 | 2 | 0.25 | 0.5 | 50830 | 6.5133 | +0.2301 | 0.697 | N | 1.0031 | 1.0023 | 4.8240 | 0.917 | 6.3e-01 |
| 512 | 2 | 0.25 | 1.5 | 55438 | 7.0133 | +0.7301 | 0.000 | Y | 1.0045 | 1.0044 | 4.9348 | 1.000 | 7.6e-13 |
| 512 | 2 | 0.75 | 0.5 | 52428 | 6.8536 | +0.5704 | 0.729 | N | 1.0030 | 1.0019 | 4.7992 | 0.892 | 6.7e-01 |
| 512 | 2 | 0.75 | 1.5 | 62596 | 8.3536 | +2.0704 | 0.000 | Y | 1.0043 | 1.0046 | 4.9348 | 1.000 | 7.6e-13 |
| 512 | 2 | 1.5 | 0.5 | 53002 | 7.0566 | +0.7734 | 0.707 | N | 1.0031 | 1.0026 | 4.7804 | 0.863 | 6.5e-01 |
| 512 | 2 | 1.5 | 1.5 | 73174 | 10.0566 | +3.7734 | 0.000 | Y | 1.0045 | 1.0046 | 4.9348 | 1.000 | 7.6e-13 |
| 512 | 2 | 2.5 | 0.5 | 49131 | 6.7082 | +0.4250 | 0.708 | N | 1.0033 | 1.0037 | 4.7036 | 0.909 | 5.6e-01 |
| 512 | 2 | 2.5 | 1.5 | 82587 | 11.7082 | +5.4250 | 0.000 | Y | 1.0050 | 1.0053 | 4.9348 | 1.000 | 7.6e-13 |
| 512 | 3 | 0.05 | 0.5 | 66716 | 6.3568 | +0.0736 | 0.648 | N | 1.0032 | 1.0026 | 4.8407 | 0.925 | 5.8e-01 |
| 512 | 3 | 0.05 | 1.5 | 78236 | 6.5068 | +0.2236 | 0.000 | Y | 1.0037 | 1.0037 | 4.9348 | 1.000 | 7.6e-13 |
| 512 | 3 | 0.25 | 0.5 | 51902 | 6.6285 | +0.3453 | 0.697 | N | 1.0031 | 1.0022 | 4.8240 | 0.917 | 6.3e-01 |
| 512 | 3 | 0.25 | 1.5 | 58814 | 7.3785 | +1.0953 | 0.000 | Y | 1.0048 | 1.0047 | 4.9348 | 1.000 | 7.6e-13 |
| 512 | 3 | 0.75 | 0.5 | 54292 | 7.1389 | +0.8557 | 0.984 | N | 1.0023 | 1.0025 | 4.5840 | 0.813 | 8.6e-01 |
| 512 | 3 | 0.75 | 1.5 | 69544 | 9.3889 | +3.1057 | 0.000 | Y | 1.0046 | 1.0051 | 4.9348 | 1.000 | 7.6e-13 |
| 512 | 3 | 1.5 | 0.5 | 55162 | 7.4434 | +1.1602 | 1.954 | N | 1.0022 | 1.0026 | 3.7149 | 0.863 | 6.5e-01 |
| 512 | 3 | 1.5 | 1.5 | 85420 | 11.9434 | +5.6602 | 1.120 | N | 1.0051 | 1.0044 | 4.5878 | 0.900 | 7.6e-13 |
| 512 | 3 | 2.5 | 0.5 | 49362 | 6.9209 | +0.6377 | 1.682 | N | 1.0037 | 1.0029 | 3.4288 | 0.905 | 1.5e+00 |
| 512 | 3 | 2.5 | 1.5 | 99546 | 14.4209 | +8.1377 | 0.908 | N | 1.0060 | 1.0061 | 4.7363 | 0.963 | 7.2e-01 |
| 512 | 4 | 0.05 | 0.5 | 72725 | 6.3814 | +0.0982 | 0.648 | N | 1.0027 | 1.0023 | 4.7237 | 0.892 | 5.8e-01 |
| 512 | 4 | 0.05 | 1.5 | 88085 | 6.5814 | +0.2982 | 0.000 | Y | 1.0037 | 1.0037 | 4.9348 | 1.000 | 7.6e-13 |
| 512 | 4 | 0.25 | 0.5 | 52973 | 6.7436 | +0.4604 | 0.697 | N | 1.0024 | 1.0022 | 4.6768 | 0.876 | 6.3e-01 |
| 512 | 4 | 0.25 | 1.5 | 62189 | 7.7436 | +1.4604 | 0.000 | Y | 1.0051 | 1.0049 | 4.9348 | 1.000 | 7.6e-13 |
| 512 | 4 | 0.75 | 0.5 | 56154 | 7.4242 | +1.1410 | 0.984 | N | 1.0019 | 1.0023 | 4.5843 | 0.855 | 8.6e-01 |
| 512 | 4 | 0.75 | 1.5 | 76490 | 10.4242 | +4.1410 | 0.000 | Y | 1.0047 | 1.0052 | 4.9348 | 1.000 | 7.6e-13 |
| 512 | 4 | 1.5 | 0.5 | 57317 | 7.8302 | +1.5470 | 1.954 | N | 1.0020 | 1.0025 | 3.6041 | 0.905 | 6.5e-01 |
| 512 | 4 | 1.5 | 1.5 | 97661 | 13.8302 | +7.5470 | 1.120 | N | 1.0053 | 1.0049 | 4.8852 | 0.988 | 7.6e-13 |
| 512 | 4 | 2.5 | 0.5 | – | infeasible_placement | | | | | | | | |
| 512 | 4 | 2.5 | 1.5 | – | infeasible_placement | | | | | | | | |

configs: 82, ok: 78, admissible: 30
min area over admissible: 6.2824
min area over inadmissible: 6.3070
max |area - formula|: 1.74e-03
max LP W1 gap: 7.77e-16
g=0 N=256: dist rel err mean 0.0039 max 0.0203
g=0 N=512: dist rel err mean 0.0040 max 0.0207

## 4. What would be needed to go further

The chord floor treats each slice as if it could run along the boundary geodesic. To reach `2π`,
a slice-length bound would have to use the interior, for example `H¹(slice_t) ≥ π sin t` on
average over `p`. Averaging over `p ∈ S¹` is what Gromov's `L^∞` / Busemann–Hausdorff argument
does for genus 0. No genus-blind slice bound above the chord floor follows from 1-Lipschitz
extension and boundary transport alone.
