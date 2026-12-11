# Proof-carrying numerics log

Each entry: an exact rational certificate produced by `scripts/certify_exact.py` and checked
by the Lean kernel (`decide +kernel` on natural-number data, generic weak-duality lemmas in
`GromovFillingArea/CertifiedLP.lean`). Axioms of the final theorems: `propext`,
`Classical.choice`, `Quot.sound` only (no `native_decide`, no `sorry`).

## 2026-12-06 — Züst ℓ∞⁶ LP, uniform mesh 1/2 (`GromovFillingArea/CertifiedZustN6M05.lean`)

n = 6, 12 cells of width 1/2 on [-3, 3], 340 nonzero cell pairs in 50 symmetry orbits. Exact
`Fraction` enumeration with the *strict* (more conservative) difference-constraint filter gives
44 940 admissible boxes but the same 336 distinct rows as the float run (7 812 boxes). HiGHS gives
A₆ = 20; the rationalised primal (denominator 12, objective weights integral) is exactly feasible
and has objective 20, and a repaired dual on 22 rows (denominator 10) sums to 20. **Proved in
Lean:** `lpValue_isGreatest` (the finite LP value is exactly 20, primal witness + weak duality
for every real feasible `f`) and `fill_bound : 5.482 < (π/6)²·20` (≈ 5.483114, vs 2π ≈ 6.2832).
**Still outside the kernel (trusted Python, exact arithmetic):** the cell areas / orbit weights,
the orbit quotient, and completeness of the box enumeration; **not formalized:** Züst's reduction
Fill(S₆) ≥ (π/n)² A_n and the safety of the relaxed box filter.

## 2026-12-07 — Züst ℓ∞⁸ LP, uniform mesh 1/2 (`GromovFillingArea/CertifiedZustN8M05.lean`)

n = 8, 16 cells on [-4, 4], 784 nonzero cell pairs in 112 orbits. Strict exact enumeration:
2 032 208 boxes, 6 156 distinct rows (same as the float run). HiGHS gives A₈ = 35.8333…; the
rationalised primal (denominator 144) is exactly feasible with objective **215/6**, and a repaired
dual on 59 rows (denominator 32 322) sums to 215/6, so the finite LP value is exactly 215/6.
**Proved in Lean** (kernel `decide`, all 6 156 rows checked): `lpValue_isGreatest` (value = 215/6)
and `fill_bound : 5.524 < (π/8)²·215/6` (≈ 5.525950), improving the n = 6 certificate (5.4831).
Build time 293 s. Trust boundary as for n = 6 (Python-exact areas/orbits/enumeration; Züst's
reduction and the filter's safety are not formalized).
**Engineering note:** kernel `decide` must avoid Mathlib typeclass arithmetic (`List.sum`, `*`,
`^`, `/`, `%`, `List.getD`, `flatMap`/`++`): with raw `Nat.add/mul/ble/shiftRight/mod`, structural
recursion and append-free chunk decoding the n = 8 file went from 909 s to 293 s. Long list
literals (> ~1 000 elements) hit `maxRecDepth`, so rows are emitted in blocks of 400.

## 2026-12-07 — Züst ℓ∞⁶ LP, uniform mesh 1/4 (`GromovFillingArea/CertifiedZustN6M025.lean`)

n = 6, 24 cells of width 1/4, 1 240 nonzero cell pairs in 170 orbits. Strict exact enumeration:
799 752 boxes, 11 110 distinct rows (same as float). Primal: denominator 12, objective **323/16**
(= 20.1875) exactly feasible. Rounded/repaired duals left a gap (≥ 7.7·10⁻⁵), so the dual is now
obtained exactly by complementary slackness: solve M[S,J]ᵀ y = w_J in `Fraction`s on the float
dual support S (104 rows) and the dual-tight columns J, then verify y ≥ 0 and all 170 columns
(denominator 40 815 004 303 680). **Proved in Lean:** `lpValue_isGreatest` (LP value exactly
323/16) and `fill_bound : 5.533 < (π/6)²·323/16` (≈ 5.534518) — the strongest certified Züst
bound so far (vs 5.4831 at mesh 1/2 and 5.5260 for n = 8). Build 316 s. Same trust boundary.
**Engineering:** dual support rows are now listed first in `rows` (membership by
`List.mem_append_left`, no index/`getD`/`rows.length` kernel walks), the dual combination is
emitted once as data and checked by `comb_eq : combineR dualRows Y = comb` (append-free
`combineR`, `ysum`, `dual_bound'` in `CertifiedLP`). Before this the same file did not finish in 40 min.

**Not yet certified (float only):** n = 10 mesh 1/2 (A₁₀ = 56.5076, bound 5.5771; 122 276 rows of
45 entries, ~30× the n = 6/¼ kernel work, i.e. an estimated 2–3 h build, plus a long strict
exact enumeration). Finer meshes (n = 6/⅛, n = 8/¼) exceed the 400 000-row enumeration cap and
would need the cutting-plane script plus a Lean-side box enumeration to certify.

## 2026-12-07 — Kernel-enumerated boxes, n = 6, mesh 1/2 (`CertifiedZustBoxesN6M05.lean`)

New pipeline `scripts/certify_zust_boxes.py` + generic `GromovFillingArea/CertifiedBoxLP.lean`:
the trusted Python row list is gone. The primal step function is stored **per cell**
(`G k a b / 12`, k = 1..5, a, b < 12), and the kernel (`chk_true`, `decide +kernel`) runs a pruned
DFS over all 12⁶ cell tuples (46 812 nodes, 7 812 leaves — exactly the float script's box
count) checking `∑_{i<j} G(j−i, a_i, a_j) ≤ 12` at every leaf. **Proved in Lean:**
`box_feasible` — for every real x with |x_i − x_{i+1}| ≤ 1, |x_5 + x_0| ≤ 1 (the set E₆) and
every x_i in the *open* cell a_i, `∑_{i<j} F_{j−i}(x_i, x_j) ≤ 1`; the pruning tests are proved
sound over ℝ (chain/antiperiodic-wrap distance bounds), so filter safety and enumeration
completeness are now theorems. `obj_value`: `∑_k (6−k) ∑ area·F = 20` and `fill_bound`
5.482 < (π/6)²·20. Axioms: propext, Classical.choice, Quot.sound. Build 26 s. *Lesson:* closed
cells fail (a boundary point can sit in a zero-area cell pair where F = 0; worst row 24/12);
open cells are the right a.e. formulation, and for them each pairwise test is exactly "the open
cell pair meets R_{j−i}", so zero-area pairs never survive pruning. **Still trusted:** the
cell-area table `AN k a b / 8` (exact `Fraction` polygon clipping) and Züst's reduction
Fill ≥ (π/n)²·objective (not formalized). The dual side is unchanged (`CertifiedZustN6M05`).

## 2026-12-07 — Cell-area table proved as Lebesgue measure (`CertifiedCellArea`, `CertifiedZustAreas*`)

The last trusted Python input of the kernel-enumerated primal certificates is gone. Generic module
`GromovFillingArea/CertifiedCellArea.lean`: Fubini slices (`vol_slices`, via `Measure.prod_apply`)
plus an affine `∫⁻` (`lint_affine`, FTC) give `volume (Q ∩ R_k) ∈ {0, h²/2, h²}` for an open grid
square `Q` whose corners lie on R_k's boundary lines (`vol_full`, `vol_empty`, `vol_cutA..D`);
`vol_of_code` turns a `Bool` integer case test `code` into
`volume (cell a ×ˢ cell b ∩ R_k) = ofReal (q / (2u²))`. Per instance
(`scripts/certify_cell_areas.py`, pure text generation): `areaChk_true` (kernel `decide` over all
k, a, b) ⇒ **`area_eq`**: the `AN k a b / Da` table equals Lebesgue measure, and
**`obj_measure`**: `∑_k (n-k) ∑_(a,b) |cell a × cell b ∩ R_k| · G k a b / D = V` as a real-number
identity about `MeasureTheory.volume`. Done for n = 4 mesh ½ (V = 26/3, bound 5.345 <
(π/4)²·26/3; `CertifiedZustBoxesN4M05` also newly verified, 45 s) and n = 6 mesh ½ (V = 20, bound
5.482). With `box_feasible` these are primal certificates with **no trusted Python data**; axioms
propext / Classical.choice / Quot.sound. **Still not formalized:** Züst's reduction
Fill ≥ (π/n)² · objective. **Not certified:** `CertifiedZustBoxesN6M025` (265 720 leaves) did not
finish in 60 min of kernel `decide` and was stopped; `CertifiedZustBoxesN8M05` not attempted. The
per-leaf `nth`/`nthL` lookups (O(N) list walks, 15–28 per leaf) dominate; an incremental
row-walking enumeration is the next step.

## 2026-12-07 — Fast kernel enumeration: n = 6 mesh ¼ and n = 8 mesh ½ fully kernel-checked (`CertifiedZustFast*`)

New `scripts/certify_zust_fast.py` + generic `GromovFillingArea/CertifiedBoxWalk.lean`. Same
statements as `CertifiedZustBoxes*` (`chk_true`, `chk_sound`, `box_feasible`, `obj_value`,
`fill_bound`), but (i) at the last DFS level the rows `G (n-1-j) a_j ·` are fetched once per parent
and walked in lockstep (`walkAll`, soundness `walkAll_spec`), so a leaf costs O(n) raw additions
instead of n(n-1)/2 O(N) list lookups; (ii) `chk_true` is split into one `decide +kernel` per first
coordinate `a0` (`c0 … c{N-1}`, reassembled by `allBelow_of_forall` + `interval_cases`), because a
single `decide` over the whole tree thrashed memory (the Lean process sat at ~8 % CPU in state U);
(iii) the leaf identity `rowN = preS … (sumNth rowsL a_last)` is `rfl` (an `omega` proof hit the
heartbeat limit at n = 8, 28 atoms over literal tables). **Proved, no trusted Python data** (with
`CertifiedZustAreas*` for the area tables via Lebesgue measure, `obj_measure`):
* n = 6, mesh ¼: 265 720 leaves / 1 594 200 child tests, build 216 s (the unsplit boxes version
  did not finish in 60 min); objective **323/16**, `fill_bound` 5.533 < (π/6)²·323/16 ≈ 5.5345.
* n = 8, mesh ½: 195 312 leaves / 1 562 384 child tests, build 34 min wall time under memory
  pressure (CPU-starved; the `decide` work itself is a few minutes); objective **215/6**,
  `fill_bound` 5.524 < (π/8)²·215/6 ≈ 5.5260.
The primal side of the strongest certified Züst bound (5.5345) is therefore kernel-checked end to
end: box enumeration + filter soundness (`box_feasible`), objective as a Lebesgue-measure identity
(`CertifiedZustAreasN6M025.obj_measure`). Exact LP optimality is still from the dual in
`CertifiedZustN6M025`/`N8M05` (Python row list). **Not formalized:** Züst's reduction
Fill ≥ (π/n)²·objective. **Next:** n = 10 mesh ½ (float 5.5771; ~4.9 M leaves, so ~25× n = 6/¼,
too big without further splitting or symmetry reduction), or finer meshes via the cutting-plane LP
plus this kernel enumeration (no row list needed for the primal).

## 2026-12-07 — Exact comass for the γ₃ ⊂ L^∞_3 dual field (`CertifiedLinf3BB`, `CertifiedLinf3Comass`)

The `ThreeAnchorDualBound` calibration (F = curl A, A piecewise P2 on the Kuhn N = 4 grid,
exact flux certFlux·π², certFlux = 421446414557/695784701952) relied on a **floating-point**
comass ≤ 0.99999894. New `scripts/certify_linf3_comass.py` recomputes the 1532 distinct
tet-vertex values 2³⁰·F exactly (integers; 1529 distinct |F| triples) and emits
`CertifiedLinf3Comass.lean`; the generic part is the hand-written `CertifiedLinf3BB.lean`.
**Proved in Lean** (`comass_le`), about Lebesgue measure of unit-cube sections
(`CubeSection.cubeStrip`, reusing `CubeSectionProjection`'s corner-triangle lemmas): for every such
F (any signs), every |a|, |b| ≤ 1, every c, and each cyclic axis role,
|F_k − aF_i − bF_j| · λ(cubeStrip a b c) ≤ K = 1083405501/2³⁰ ≈ 1.009, i.e. comass ≤ 1.009 for
μH² on L^∞_3; and `bound_gt`: 3π²/5 < certFlux·π²/K ≈ 5.9248. Method: reflections → a, b ≥ 0;
area ≤ 1, or ≤ 1 − (a₀+b₀−1)²/(4a₀b₀) at the lower box corner (new lemma: (a+b−1)²/(ab) is
monotone on a+b ≥ 1); a depth-16 dyadic quadtree branch and bound `Linf3BB.bb` with soundness
proved by induction, so no box list is stored. Kernel: 1 484 723 box tests in 26
`decide +kernel` blocks, build 90 s; no `native_decide`, `axiom` or `sorry` in the sources (`#print axioms` not
run this round). *Failed
routes:* Pólya certificates for the equivalent cubic form fail at every degree ≤ 40 (in the
hexagon direction the cubic vanishes at a simplex vertex with zero first-order edge terms).
K = 1.001 (bound 5.9722, 10.6 M box tests in Python) passes in Python, but its Lean build was
still running after ~45 min and was stopped. **Still trusted:** that the triples are the
absolute tet-vertex values of curl A (script, exact arithmetic from the JSON), convexity of
comass (vertices suffice for piecewise-linear F), and the analytic calibration step (Stokes for
Lipschitz disks, area formula in a normed space, clamp onto [0, π]³) listed in
`ThreeAnchorDualBound`. **Next:** a second-order box bound or finer blocks to reach K ≈ 1.0002
(bound 5.977), and deriving the vertex values from the A data inside Lean.

## 2026-12-07 (round 4) — Züst ℓ∞¹⁰, mesh ½: areas proved, box chain in progress (`CertifiedZustSplitN10M05*`)

The n = 10 mesh ½ primal (round 2, `scripts/certify_zust_split.py`) has objective
**11301441/200000 = 56.507205**, and `fill_bound` gives 5.576 < (π/10)²·11301441/200000 ≈ 5.5771,
the largest Züst value in this repo. Symmetry `x ↦ −x` halves the work to a0 < 10. The kernel
enumeration is a linear chain of slice modules, one `decide +kernel` per (a0, a1, a2).
**Proved this round:** `CertifiedZustAreasN10M05` (new wrapper
`scripts/certify_cell_areas_split.py`, which imports the `…Data` module so it does not wait for
the chain): `area_eq` (all 9·20·20 area entries are Lebesgue measure) and `obj_measure`
(objective = 11301441/200000 as a `volume` identity). Build 13 s; root import added. **Box
chain status:** S0–S6, S7_5, S7_6 and **S7_7** pass (S7_7 alone took 49 min; S6 took 91 min).
S7_8 did **not** finish: it was stopped at the 2 h background-task limit, with lock waits
behind other sessions' builds included. Next round: rerun it alone, or split it per a2 like
S7_5–S7_9. S7_9, S7, S8_6–S8_10, S8, S9_7–S9_11, S9 and the main `CertifiedZustSplitN10M05`
(`box_feasible`, `fill_bound`) are **not yet verified**; at about 15–50 min per slice that is
roughly 5–10 more build hours over later rounds. Until the main module passes, 5.5771 stays a
*float* bound; the strongest fully kernel-checked primal remains 5.5345 (n = 6, mesh ¼). The LP
dual (exact optimality) for n = 10 is not attempted. Züst's reduction is not formalized.

## 2026-12-08 — Non-uniform grids: Züst n = 4 value 11π²/20 and n = 8 18-cell grid (`CertifiedZustN4Explicit`, `CertifiedZustN8Grid18`)

New `scripts/certify_exact_grid.py` (same exact pipeline as `certify_exact.py`, any symmetric
breakpoint list) and float search `scripts/zust_grid_greedy.py` (greedily adds the symmetric
breakpoint pair that raises the LP most; logs `benchmarks/zust_grid_greedy_n{6,7,8}*.jsonl`).
* **n = 4, Züst's grid {±2, ±6/5, ±4/5}** (5 cells, 10 orbits, 121 strict boxes, 9 rows): exact
  LP value **44/5** (primal denominator 2, dual on 5 rows, denominator 25, primal = dual), so
  `fill_bound` 5.427 < (π/4)²·44/5 and `fill_value_eq` (π/4)²·44/5 = 11π²/20 ≈ 5.42828, Züst's
  published n = 4 value (the uniform ½ mesh only gave 26/3, 5.345).
* **n = 8, ½ grid plus ±11/4** (18 cells, 6 610 rows): exact LP value **1153/32 = 36.03125**
  (primal denominator 384; exact complementary-slackness dual on 76 rows, denominator 32 224,
  primal = dual), so `fill_bound` 5.555 < (π/8)²·1153/32 ≈ **5.5565**. That beats the strongest
  certified Züst value so far (5.5345, n = 6 mesh ¼) using fewer rows than n = 6/¼ (6 610 vs 11 110).
* Greedy findings (float only): the best first point is n/2 − 5/4 at both n = 6 (7/4) and n = 8
  (11/4). For n = 6, a 20-cell grid (no ±5/4, ±11/4) already reaches the uniform-¼ value 5.5345,
  and no single ⅛-lattice pair improves on it. For n = 8, none of the 7 remaining ¼-lattice pairs
  improves 1153/32 (all give exactly 36.03125; up to 93 574 rows). n = 7 reaches only 5.4786.
**Lean status: generated but NOT yet kernel-verified.** Both modules were queued on the
`verify_and_log` build lock behind another session's `CertifiedZustSplitN10M05S7_9` (running more
than 3 h at about 10 % CPU), and the n = 4 run hit the 2 h background limit before it got the
lock. Until `verify_and_log` prints `[PASS]`, both are Python-exact results only, and no root
import has been added. Trust boundary once verified: as for `CertifiedZustN6M05` (Python-exact rows,
areas and orbits; the corners ±6/5, ±11/4 are off R_k's boundary lines, so the
`CertifiedCellArea`/box-walk pipeline does not apply as is). Züst's reduction is not formalized.
