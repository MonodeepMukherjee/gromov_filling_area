# Urysohn width for the FAC programme — plan and progress

Session started 2026-12-12 (unattended, ~10 h). Nothing is committed.

## 1. Survey: where a Urysohn-width lemma plugs in

| Existing result | Module | What width adds |
| :--- | :--- | :--- |
| `IsometricFilling`, `8 ≤ μH[2]` target | `Basic` | `UW` is a topological–metric invariant of `M`; lower bounds use only `ι` isometric. |
| `circle2Pi_dist_add_pi` (antipodes at distance `π`) | `AntipodalRadius` | Real Borsuk–Ulam on `S¹`: a fibre of any `f : M → ℝ` contains an antipodal pair, so fibre diameter `≥ π`. |
| `sin_slice_coarea_bound`, `coarea_hemisphere_slice_ge_eight` | `SliceCoareaBound` | These take the coarea inequality and slice lengths as **hypotheses**. Width supplies the slice side: the fibre structure of `f`. Coarea itself is not in Mathlib (open). |
| `two_pi_sq_div_three_le_of_slices` | `LInfThreeShellSlicing` | Same pattern (slices of a 1-Lipschitz radial map). |
| `hopBall`, `IsometricBoundary`, `menger_dual_flow`, 6-cycle counterexample | `MengerDiscreteFAC` | Discrete Borsuk–Ulam on `Fin (2m)`: Lipschitz potentials have an antipodal near-tie. |
| `dist_le_hops`, `antipodal_chain_long` | `MengerMetricBridge` | Same: hop-Lipschitz potentials on the ε-net graph. |
| `DiscreteIsometricFilling` (masses, boundary cycle) | `DiscreteGraphFilling` | Discrete coarea: `Σ mass·osc = Σ_levels (fibre mass)`. |
| Radial/isothermal, Jenkins–Strebel modules | `RadialIsothermal`, `JenkinsStrebel*` | Jenkins–Strebel cylinders give explicit maps `M → ` (ribbon graph); their fibres (core curves) are the natural upper-bound witnesses for `UW_1`. Not formalized here. |

**Chain we aim for.** (a) width lower bound from boundary isometry
(`π ≤ fibreWidth f` for every continuous `f : M → ℝ`, more generally into any space that
injects continuously into `ℝ`, e.g. a 1-complex in `ℝ¹`); (b) a coarea/fibre-length inequality,
discrete version proved, continuous version stated as a hypothesis (as in `SliceCoareaBound`).

**Honest caveats.**
* For a 1-complex `Γ` with cycles, the boundary restriction `S¹ → Γ` can have small fibres
  (identity onto a circle graph); lower bounds for genuine `UW_1` must use the filling topology
  (`no_boundary_retraction`), not only boundary distances. For trees the expected sharp boundary
  bound is `2π/3` (tripod), cf. Katz `FillRad(S¹) = π/3`. Open in Lean.
* "Monotone under 1-Lipschitz maps" is false in the naive direction (collapse to a point). The
  correct statement: if `φ : X → X'` is continuous and **distance non-decreasing**
  (`c · d(x,y) ≤ d(φx, φy)`), then `c · UW_k(X) ≤ UW_k(X')`. Isometric embeddings and scaling
  are special cases.

## 2. Lean modules

* `GromovFillingArea/UrysohnWidth.lean`: `fibreWidth`, `widthInto`, `urysohnWidth k`
  (finite geometric simplicial complexes of dim `≤ k` in `EuclideanSpace ℝ (Fin N)`),
  monotonicity in `k`, expanding-map monotonicity/scaling, `≤ ediam`, `UW_0 = ediam` (connected).
* `GromovFillingArea/UrysohnFilling.lean`: real Borsuk–Ulam on `Circle2Pi`; `π ≤ fibreWidth f`
  for `f : M → ℝ`; complexes in `ℝ¹`; discrete Borsuk–Ulam on `Fin (2m)`.
* `GromovFillingArea/DiscreteCoarea.lean`: finite layer-cake/coarea identity and the
  area `≥ Σ fibre masses` inequality.

## 3. Numerics

`scripts/urysohn_width_numerics.py` → `benchmarks/urysohn_width.json` (under memguard, 3 GB).

## Progress log

(updated hourly below)

* **08:40.** `UrysohnWidth` [PASS], `UrysohnFilling` [PASS], `DiscreteCoarea` [PASS]
  (0 warnings each, logged in `benchmarks/results.jsonl`). Proved: definitions; `UW` antitone in
  `k`; expanding-map monotonicity (`c·UW(X) ≤ UW(X')`); `UW_k ≤ diam`; `UW_0 = diam` for
  connected `X`; real Borsuk–Ulam on `S¹`; `π ≤ widthInto M ℝ`, `π ≤ fibreWidth` for any complex
  in `ℝ¹`; `π ≤ UW_0(M) ≤ diam M`; discrete Borsuk–Ulam on `ℤ/2m`; layer-cake coarea, discrete
  Eilenberg inequality, graph coarea `Σ(Δφ)⁺ = Σ_t outCut{φ ≤ t}`, cuts×levels ≤ variation.
* **08:50.** `UrysohnCoarea` [PASS] (connected sets: `dist ≤ μH[1]`; width-based
  coarea bound with coarea as hypothesis). `UrysohnStar` [PASS]: **every map from a filling to a
  star tree has a fibre of diameter `≥ 2π/3`** (universal-chord argument). `UrysohnStarPod`
  [PASS]: concrete `N`-pod `Pod N ⊆ ℝ^N` satisfies the star hypotheses. `UrysohnCoarse` [PASS]:
  coarse Borsuk–Ulam for `ε`-nets. `UrysohnHemisphere` [PASS]: **sharp equalities**
  `widthInto Hemi ℝ = π`, `UW_0(Hemi) = π`, `widthInto Hemi (Pod 3) = 2π/3` (explicit tripod).
* Numerics script written; queued behind another session's `genus_config_lp` job.
* **09:05.** `UrysohnHemisphereComplex` [PASS]: star complex in `ℝ⁴` via
  `SimplicialComplex.ofAffineIndependent`; **`UW_1(Hemi) ≤ 2π/3 < π = UW_0(Hemi)`** in the
  genuine simplicial sense. REPORT section appended (numerics placeholder). The 9 modules were
  appended to the root `GromovFillingArea.lean`, and a full root verify is running.

* **09:12.** `UrysohnTree` [PASS]: tree bound in Helly form (`ConnectedHelly Y` ⇒ fibre width
  `≥ 2π/3`); `ℝ` is Helly. `UrysohnTreePod` [PASS]: `Pod N` is Helly. Root import verified
  [PASS] with the first 9 modules; re-verifying with the 2 tree modules. Numerics are still
  queued behind the other session's genus loop (genus 2 running).

* **09:18.** `UrysohnTreeComplex` [PASS]: `treeWidth` (width over Helly/tree complexes),
  Helly pulls back along continuous injections, the star complex is Helly,
  `treeWidth k M ≥ 2π/3` for all fillings, and **`treeWidth 1 Hemi = 2π/3`**. Root import
  [PASS] with all 12 modules. Numerics wait on the genus job (background waiter).

* **09:25.** `UrysohnTree.not_connectedHelly_circle` [PASS]; `UrysohnPodClassification` [PASS]
  (`widthInto Hemi (Pod 2) = π`, `widthInto Hemi (Pod N) = 2π/3` for `N ≥ 3`). Root [PASS]
  with 13 modules.

* **09:30.** `UrysohnCover` [PASS] (lifting through coverings for simply connected fillings:
  Helly cover ⇒ `2π/3`, real cover ⇒ `π`; circle targets ⇒ `π`). `UrysohnHemisphereCircle`
  [PASS]: `Hemi` is contractible/simply connected and locally path-connected;
  **`widthInto Hemi S¹ = π`**. Root [PASS] with 15 modules.

* **09:35.** `UrysohnTreeWedge` [PASS] (Helly survives one-point unions); `UrysohnTreeSet`
  [PASS]: **every finite straight-edge tree is Helly**, so every map from a filling to a finite
  tree has a fibre of diameter `≥ 2π/3`.

* **10:12.** Numerics done (`benchmarks/urysohn_width.json`, memguard 3 GB, 2.8 s): polar angle
  width `π`; tripod `2.1008` at bin `0.004` (`2.1124` at `0.01`) → `2π/3 ≈ 2.0944`; PL coarea
  `6.2801` vs area `6.2816`; graph coarea identity holds. REPORT numerics filled in.
  Benchmark discrete fillings are not stored (seeded), so their widths were not computed.

## Summary of [PASS] modules (all 0 sorry / axiom / warnings)

`UrysohnWidth`, `UrysohnFilling`, `UrysohnCoarea`, `DiscreteCoarea`, `UrysohnStar`,
`UrysohnStarPod`, `UrysohnCoarse`, `UrysohnHemisphere`, `UrysohnHemisphereComplex`,
`UrysohnTree`, `UrysohnTreePod`, `UrysohnTreeComplex`, `UrysohnPodClassification`,
`UrysohnCover`, `UrysohnHemisphereCircle`, `UrysohnTreeWedge`, `UrysohnTreeSet`, `UrysohnSummary`.

## Open items

* General finite trees: DONE (`UrysohnTreeSet`). Infinite trees are still open.
* Disk fillings: `UrysohnCover` reduces `UW_1(D) ≥ 2π/3` to two facts not in Mathlib: the
  universal cover of a finite graph is a tree, and Helly for (infinite) trees.
* Genuine `UW_1(M) ≥ c` over all 1-complexes: must use `no_boundary_retraction` (cycle-graph
  targets defeat boundary-only arguments). Needs retraction of a graph onto an embedded cycle.
* ~~`UW_1(Hemi) ≤ 2π/3` in the simplicial sense~~: done (`UrysohnHemisphereComplex`).
* Is `UW_1(Hemi) = 2π/3`? The lower bound for all 1-complexes is open (it would follow from
  the general-graph item above).
* Continuous coarea (Eilenberg) inequality and connectedness of fibre pieces.
