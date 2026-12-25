# Gromov's Filling Area Conjecture: A Neuro-Symbolic Formalization and Discovery Report

*Project report, 26–29 November 2026. Repository: `gromov_filling_area` (Lean 4 v4.36.0,
Mathlib). This report summarizes `README.md`, the verification log
`benchmarks/results.jsonl` and the numerical result files in `benchmarks/`. Where the two
differ, the README and the raw JSON are authoritative.*

---

## Abstract

Gromov's Filling Area Conjecture states that every Riemannian filling of a circle of length
`2π` (a compact surface `M` with `∂M = S¹` and `d_M(x, y) = d_{S¹}(x, y)` on the boundary) has
area at least `2π`, the area of the round hemisphere. Genus 0 is Pu's theorem (via Gromov).
Genus 1 is due to Bangert, Croke, Ivanov and Katz (2005). Higher genus is open.

This project pairs an LLM prover (Claude) with the Lean 4 kernel as the only judge of
correctness. As of 5 December 2026 the result is a library of **89 Lean modules plus a root
module**. All **90 build targets pass**, with **0 `sorry`**, **0 `admit`** and **0 custom
axioms**. Over **452 logged verification attempts**, 239 failed and were repaired from
compiler diagnostics.

The strongest unconditional theorem is

```lean
theorem gromov_universal_pi_sq_div_two_bound (F : IsometricFilling M) :
    ENNReal.ofReal (Real.pi ^ 2 / 2) ≤ MeasureTheory.Measure.hausdorffMeasure 2 (univ : Set M)
```

That is `μH[2](M) ≥ π²/2 ≈ 4.935`, or Riemannian area `≥ π³/8 ≈ 0.617 · 2π`. In Mathlib's
units the conjectured value is `μH[2] = 8`. Fillings with a Lipschitz parametrization by a
compact subset of `ℝ²` (every compact Riemannian surface has one) satisfy the stronger
`NAnchor.gromov_lipschitz_two_pi_sq_div_three`: `μH[2](M) ≥ 2π²/3 ≈ 6.580`, or area
`≥ 0.822 · 2π` (§3.19). This improves `16π²/27 ≈ 5.849` (§3.18), and neither needs an
area-formula hypothesis.

In the conformal class of the round hemisphere, a Crofton formula for projective lines proves
Pu's inequality. It gives the **sharp** area `2π`, with stability and rigidity, and its only
hypothesis is the boundary condition (§3.20). The planar isodiametric inequality is also proved,
removing that hypothesis from the bridge between Riemannian `2π` and `μH[2] ≥ 8` (§3.21).
Alongside these, the library has an exact area-deficit conservation law, a core/annulus
decomposition, and further conditional sharp results.

Large-scale numerics point the same way. Multi-anchor `L^∞_n` ceilings extrapolate to
**`8`** (the hemisphere), not to `14ζ(3)/π`. Discrete metrics certified at Steiner
resolution `k = 64` on genus 0–3 all stay above `2π`. **No counterexample was found.**

---

## 1. Architecture

### 1.1 The compiler-in-the-loop protocol

```
 CLAUDE.md policy ──constrains──▶ LLM prover ──edit .lean──▶ scripts/verify_and_log.py
                                       ▲                       (lake build <Module>)
                                       │                              │
                                       └── [PASS]/[FAIL] + error tail ┘
                                                                      │ append
                                                                      ▼
                                                        benchmarks/results.jsonl
```

- **Policy layer (`CLAUDE.md`).** The agent must run
  `python3 scripts/verify_and_log.py <Module> <File> claude-app` after *every* `.lean` edit,
  and continue until it prints `[PASS]` with no errors and no `sorry` warnings.
  - `axiom` and `admit` are banned.
  - Every file keeps the `module` keyword and `@[expose] public section`.
  - Lines must be under 100 characters.
  - Hard geometric steps must be split into small, reusable helper lemmas.
- **Symbolic oracle.** `verify_and_log.py` runs `lake build`. A run fails on a non-zero
  exit code *or* on any `declaration uses 'sorry'` warning. On failure it returns the full
  diagnostics, which are the agent's only source of feedback.
- **Telemetry.** `benchmarks/results.jsonl` is append-only, with one record per attempt:
  `{timestamp, model, module, file, success, has_sorry, compile_ms, error_tail}`.
- **Independent check.** GitHub Lean Action CI rebuilds the whole library on every push.

### 1.2 Verification statistics

| Metric | Value |
| :--- | :--- |
| Build targets (89 modules + root `GromovFillingArea`) | **90 / 90 passing** |
| `sorry` / `admit` / custom axioms | **0 / 0 / 0** |
| Logged verification attempts | 452 (26 Nov 16:39 UTC – 4 Dec 20:58 UTC) |
| Failed attempts, all repaired or re-run | 239 |
| Median successful compile time | 46.6 s (min 10.6 s) |
| Axioms reported by `#print axioms` on headline theorems | `propext`, `Classical.choice`, `Quot.sound` |

The failures are informative. They include type mismatches, deprecated Mathlib names
(`diff` → `sdiff`, `mem_setOf_eq` → `mem_ofPred_eq`), `positivity` gaps, parse precedence
errors, and style-linter breaches. Two root builds were killed rather than failed: `lake`
stalled while git re-hashed Mathlib's checkout under heavy CPU contention. This is recorded
in the README.

Compile times above about 10 minutes were all measured while 7–8 numerical workers shared
the machine. They reflect contention, not proof complexity.

### 1.3 Why this design works for an LLM

The kernel cannot be persuaded, so a confident but wrong proof cannot be merged. The
style and decomposition rules keep each repair step small. Typically one lemma changes per
build, and the next diagnostic is precise. The JSONL log makes the search reproducible and
lets different prover models be compared on the same harness.

---

## 2. Formal setting and normalization

`IsometricFilling M` packages a compact metric space `M`, an isometric boundary map
`ι : Circle2Pi → M` and the field `no_boundary_retraction`. That field says `ι(S¹)` is not
a retract of `M`. It holds for genuine compact surfaces with one boundary circle, and it
rules out degenerate "fillings" such as `M = S¹`. It is a structure field, not a theorem
derived from surface topology.

**Normalization.** This is the most important convention in the project.

- Mathlib's `μH[2]` is the **unnormalized** Hausdorff measure.
- On the sup-norm plane `Fin 2 → ℝ` it equals Lebesgue area (`hausdorffMeasure_pi_real`).
- On Euclidean `ℂ`, and so on any Riemannian surface, it equals `(4/π) · area`. This is the
  planar isodiametric inequality.
- Hence the round hemisphere, with Riemannian area `2π`, has **`μH[2] = 8`**.

So the conjecture in Mathlib units is `8 ≤ μH[2] univ`. That is how `Basic.lean` states it,
after a units-hygiene fix replaced an earlier, weaker `2π ≤ μH[2]`.

| Quantity | Riemannian area | Mathlib `μH[2]` |
| :--- | :---: | :---: |
| Round hemisphere (conjectured optimum) | `2π ≈ 6.283` | `8` |
| Optimal pair calibration `14ζ(3)/π` | `5.357` | `6.820` |
| **Lipschitz-parametrized `n`-anchor limit** (§3.19) | `π³/6 ≈ 5.168` | **`2π²/3 ≈ 6.580`** |
| Lipschitz-parametrized 3-anchor bound (§3.18) | `4π³/27 ≈ 4.593` | `16π²/27 ≈ 5.849` |
| **Formal main theorem** | `π³/8 ≈ 3.876` | **`π²/2 ≈ 4.935`** |
| Single fundamental mode (`UniversalAreaBound`) | `1` | `4/π ≈ 1.273` |

---

## 3. Core formal theorems

Each theorem below is kernel-checked. The **Hypotheses** column says exactly what is
assumed beyond `IsometricFilling`.

| Module | Headline theorem | Statement | Hypotheses |
| :--- | :--- | :--- | :--- |
| `DiamondAreaBound` | `gromov_universal_pi_sq_div_two_bound` | `π²/2 ≤ μH[2] univ` | none |
| `UniversalAreaBound` | `gromov_universal_four_div_pi_bound` | `4/π ≤ μH[2] univ` | none (superseded) |
| `PuFullDiskBound` | `conformal_disk_two_pi_of_tail_inradius` | conformal disk area `≥ 2π` | radial tail-inradius condition |
| `CapExcessThreshold` | `gromov_eight_iff_mean_ball_add_deficit_ge_four` | `8 ≤ μH ↔ 4 ≤ mean ball + deficit` | `SFinite μH[2]`, `μH[2] univ ≠ ⊤` |
| `MultiShellAreaBound` | `two_band_breaks_four_div_pi_of_core_cover` | `4/π < μH[2] univ` | core-cover condition |
| `MultiShellAreaBound` | `three_band_annulus_decomposition` | exact 3-shell split; outer shell `≥ 320/(81π)` | none |
| `ConformalEightBound` | `muH_ge_eight_of_riemannian_area_ge_two_pi` | `8 ≤ μH[2] univ` | `PlanarIsodiametricInequality`, image area `≥ 2π` |
| `PlanarIsodiametric` | `diamond_sublevel_breaks_four_div_pi` | `π²/4 ≤ mean ball + totalCapDeficit` | `SFinite μH[2]`, `μH[2] univ ≠ ⊤` |
| `TopologicalDiskFilling` | `gromov_eight_iff_residual_surplus` | `8 ≤ μH ↔ π²/2 + (8 − π²/2) ≤ μH` | none |
| `ConformalDiskFilling` | `gromov_conjecture_for_conformal_disk` | `8 ≤ μH[2] univ` | tail-inradius condition, `(4/π)·conformalArea ≤ μH[2]` |
| `RadialIsodiametric` | `gromov_eight_of_lipschitz_area_eight_disk` | `8 ≤ μH[2] univ` | `1`-Lipschitz `ψ : M → ℂ` covering a disk of Lebesgue area `8` |
| `ConformalChartArea` | `gromov_eight_of_uniformized_conformal_disk` | `8 ≤ μH[2] univ` | `PlanarIsodiametricInequality`, `1`-Lipschitz chart with image area `≥ conformalArea`, ray tails |
| `PuCrofton` | `pu_inequality` | conformal area `≥ (2/π) L²` on `RP²` | every projective line has `ρ`-length `≥ L` |
| `PuCrofton` | `conformal_hemisphere_area_ge_two_pi` | conformal hemisphere area `≥ 2π` | great semicircles have `ρ`-length `≥ π` (the boundary condition) |
| `PuCrofton` | `conformal_hemisphere_rigidity` | area `2π` ⇒ `ρ = 1` a.e. | same |
| `IsodiametricPlane` | `planarIsodiametricInequality` | `(4/π)·volume s ≤ μH[2] s` on `ℂ` | none |
| `IsodiametricPlane` | `muH_ge_eight_of_lipschitz_area_ge_two_pi` | `8 ≤ μH[2] univ` | `1`-Lipschitz `φ : M → ℂ` with image area `≥ 2π` |

### 3.1 `UniversalAreaBound`: the `4/π` bound

- The Kuratowski embedding `x ↦ d(x, ι ·)` followed by the first Fourier coefficient gives
  a `1`-Lipschitz map `M → ℂ`.
- On the boundary, this map is a homeomorphism onto `sphere 0 (2/π)`
  (`fourierProjOneBoundaryHomeomorph`).
- By `no_boundary_retraction` and a radial-retraction argument (`DiskCovering`), the image
  of `M` covers `closedBall 0 (2/π)`.
- The covered disk has Lebesgue area `π(2/π)² = 4/π`. Since `volume ≤ μH[2]` on `ℂ`, this
  gives `4/π ≤ μH[2](M)`.

This was the first end-to-end unconditional bound. It was later superseded by `π`
(`SharpFirstMode`) and then `π²/2`.

### 3.2 `DiamondAreaBound`: the `π²/2` main theorem

1. The quarter-circle pair `q(x) = (d(x, ι 0), d(x, ι(π/2)))` is `1`-Lipschitz into the
   sup-norm plane, where `μH[2]` is Lebesgue area.
2. `q ∘ ι` maps the circle bijectively onto the boundary of the `L¹` diamond
   `|u − π/2| + |v − π/2| ≤ π/2`.
3. No-retraction then forces `q(M) ⊇ diamond`.
4. The diamond's area is `π²/2`, so `π²/2 ≤ μH[2](q(M)) ≤ μH[2](M)`.

`scripts/conjecture_discovery.py` found this anchor pair numerically before it was
formalized. By Busemann's isoperimetric inequality and the planar Mahler inequality,
`π²/2` is **optimal among all planar-target arguments**.

### 3.3 `PuFullDiskBound`: conformal `2π` calibration

Take a conformal disk metric `λ(r, θ)² |dz|²`. Suppose the angularly averaged distance from
radius `r` to the boundary is at least the hemisphere's:

`π/2 − 2 arctan r ≤ ∫_r^1 mean_θ λ(s, θ) ds`.

Then the conformal area `2π ∫₀¹ r · mean_θ λ² dr` is at least `2π`. The proof has three
steps:

- angular averaging never increases conformal area (`ConformalPuBound`, Cauchy–Schwarz);
- calibration against the stereographic hemisphere factor `2/(1+r²)`;
- one integration by parts with weight `w(r) = 2r/(1+r²)`, whose derivative is
  nonnegative on `[0, 1]`.

The tail hypothesis is **assumed**. It is not yet derived from the isometric boundary
condition.

### 3.4 `CapDeficitIdentity` / `CapExcessThreshold`: area-deficit conservation law

For `x ∈ M`, let `cap_x ⊆ S¹` be the boundary angles within distance `π/2` of `x`. Tonelli
double counting of the incidence set `{(x, θ) : d(x, ι θ) < π/2}` gives an *exact* identity:

```
μH[2](M) = 2 ∫ μH[2](B(ιθ, π/2)) dθ + 2 ∫ (1/2 − haar(cap_x)) dμH[2](x).
```

For finite-area fillings this becomes a real-valued conservation law. The conjecture is then
**equivalent** to

`4 ≤ mean_θ μH[2](B(ιθ, π/2)) + totalCapDeficit`.

The total area splits exactly into "boundary half-balls" plus a nonnegative "cap deficit".
On certified genus 0–2 metrics the deficit is 1–3 % of the area.

### 3.5 `MultiShellAreaBound`: core/annulus split beyond `4/π`

- Let `S₂` be the image of `M` under the first two odd Fourier modes `(f̂(1), f̂(3))` with
  the sup metric. Its area splits exactly into a core `{‖f̂(1)‖ ≤ 2/(9π)}` and an annulus.
- The annulus alone carries at least `320/(81π)` (via `MultiBandAreaBound`).
- Since `4/π = 320/(81π) + 4/(81π)`, the bound `4/π` is strictly beaten **if** the core
  carries more than `4/(81π)`.
- `two_band_breaks_four_div_pi_of_core_cover` reduces this to a covering condition: the
  `f̂(3)` image of the core contains a disk of radius `> 2/(9π)`, or that disk plus a set of
  positive measure (`…_of_core_patch`).
- `three_band_annulus_decomposition` gives the three-mode analogue in `Fin 3 → ℂ`. It
  proves the split `shell0 + shell1 + core2` exactly and the outer-shell bound
  `320/(81π)` unconditionally.

The covering condition is **not proved** for any filling. These theorems are reduction
criteria, not new unconditional bounds.

### 3.6 `ConformalEightBound`: from Riemannian `2π` to `μH[2] ≥ 8`

Mathlib lacks the planar isodiametric inequality, which is what fixes the `4/π` factor on
`ℂ`. The module therefore states it as a named proposition (a hypothesis, not an axiom). It is
now proved in `IsodiametricPlane` (§3.21):

```lean
def PlanarIsodiametricInequality : Prop :=
  ∀ s : Set ℂ, ENNReal.ofReal (4 / Real.pi) * volume s ≤ μH[2] s
```

- `muH_ge_eight_of_riemannian_area_ge_two_pi`: under that hypothesis, a `1`-Lipschitz
  `φ : M → ℂ` with image area `≥ 2π` gives `8 ≤ μH[2] univ`.
- `muH_ge_eight_of_sup_plane_area_ge_eight`: no hypothesis, but it needs image area `8` in
  the sup-norm plane.
- `conformal_disk_muH_ge_eight`: rescales §3.3 to `8 ≤ (4/π) · conformalArea λ`. This is
  an inequality between real numbers, not yet a measure statement about a metric space.

### 3.7 `PlanarIsodiametric`: disk normalization and the `π²/4` conservation bound

- `planarisodiametric_for_sublevel_disk` proves `(4/π) · volume(closedBall 0 R) = 4R²`.
  `disk_normalization_eq_supNorm_square` identifies this with the area of the sup-norm
  square `[-R, R]²` of the same diameter.
- This is a computation of the normalizing constant only. It does **not** establish
  `PlanarIsodiametricInequality`, even for disks. That would need `4R² ≤ μH[2](disk)` on
  Euclidean `ℂ`, and Mathlib only gives `volume ≤ μH[2]`.
- `diamond_sublevel_breaks_four_div_pi` feeds the unconditional `π²/2` theorem into the
  real conservation law of §3.4. For every finite-area `SFinite` filling,
  `π²/4 ≤ mean_θ μH[2](B(ιθ, π/2)) + totalCapDeficit`.
- The conjecture is the same inequality with `4` in place of `π²/4 ≈ 2.467`. This states
  exactly how far the formal bound is from the threshold in the conservation-law
  coordinates: `61.7 %`.

### 3.8 `TopologicalDiskFilling`: typeclass packaging and the residual gap

- `IsTopologicalFilling F` states the no-retraction condition as a typeclass.
  `topological_filling_area_ge_four_div_pi` derives `4/π ≤ μH[2] univ` from it by
  applying `gromov_universal_four_div_pi_bound`, which already uses
  `F.no_boundary_retraction`.
- `gromov_eight_iff_residual_surplus` rewrites the conjecture as
  `ofReal (π²/2) + ofReal (8 − π²/2) ≤ μH[2] univ`. This names the residual
  `8 − π²/2 ≈ 3.065` beyond the proved bound. It is a restatement, not new progress.

### 3.9 `ConformalDiskFilling`: end-to-end conditional `8` for conformal disks

- `gromov_conjecture_for_conformal_disk` chains `conformal_disk_muH_ge_eight` with the
  hypothesis `ofReal ((4/π)·conformalArea λ) ≤ μH[2] univ`, giving `8 ≤ μH[2] univ`.
- That hypothesis is the unproved part. It would follow from
  `PlanarIsodiametricInequality` and a `1`-Lipschitz chart realizing the conformal area.
  This is the same gap as in §3.6.
- `angularMean_tail_of_pointwise_ray_tail` shows that a tail bound on each ray implies the
  averaged tail condition. It swaps the integrals and integrates over `θ`.

### 3.10 `ConformalChartArea`: `h_area` from a chart and the isodiametric inequality

- `conformal_h_area_of_lipschitz_chart` derives the `h_area` hypothesis of §3.9 from
  `PlanarIsodiametricInequality` and a `1`-Lipschitz chart `ψ : M → ℂ` with
  `ofReal (conformalArea λ) ≤ volume (range ψ)`. The proof is the §3.6 chain
  `(4/π)·A ≤ (4/π)·volume(range ψ) ≤ μH[2](range ψ) ≤ μH[2] univ`.
- `gromov_eight_of_uniformized_conformal_disk` assembles §3.3, §3.9 and this lemma. Given
  the isodiametric inequality, such a chart and ray-tail bounds, it proves `8 ≤ μH[2] univ`.
- The remaining hypotheses are concrete, but none is discharged. Neither the isodiametric
  inequality nor the existence of a chart has been proved, even for genus 0.

### 3.11 `RadialIsodiametric`: charts of area `8` need no isodiametric hypothesis

- `planar_isodiametric_scale_closedBall`: `(4/π)·volume(closedBall z R) = 4R²` for every
  disk. This is the area of the sup-square of the same diameter.
- `gromov_eight_of_lipschitz_area_eight_disk`: a `1`-Lipschitz `ψ : M → ℂ` whose image
  contains the disk of radius `2√(2/π)` (Lebesgue area `8`) gives `8 ≤ μH[2] univ`, using
  only `volume ≤ μH[2]`.
- `gromov_eight_of_sup_square_chart`: the same conclusion from a `1`-Lipschitz map to the
  sup plane whose image contains `[-√2, √2]²`.
- These are unconditional implications, but the covering hypotheses ask for image area `8`.
  A Riemannian filling of area `2π` gives no such chart, so the conjecture is not reduced
  to anything already known.

### 3.12 `DiskToSquareContraction`: the `4/π` factor moves into the hypothesis

- `circumscribed_square_volume_eq_four_div_pi`: the sup-square `[-R, R]²` has area
  `4R² = (4/π)·λ(disk of radius R)`.
- `volume_le_hausdorffMeasure_two_complex` uses the coordinate map `ℂ → (Fin 2 → ℝ)`. That
  map sends a disk to the inscribed disk of a square, so it gives `volume ≤ μH[2]` and not
  the classical `(4/π)·volume = μH[2]`.
- `gromov_eight_of_radial_to_square_lipschitz` proves `8 ≤ μH[2] univ` from a `1`-Lipschitz
  map onto the square circumscribing the radius-`√2` disk. Its statement equals §3.11's
  sup-square theorem. The covering hypothesis needs image area `8`, not `2π`. So this does
  not remove the isodiametric gap; it relocates it to the existence of the map.

### 3.13 `SquareToDiskChart`: the explicit radial disk-to-square bijection

- `diskToSupSquare z = (‖z‖ / max |re z| |im z|) · (re z, im z)` satisfies
  `‖diskToSupSquare z‖_∞ = ‖z‖_2` for every `z` (`diskToSupSquare_norm_eq`).
- `supSquareToDisk` is its explicit two-sided inverse, packaged as `diskSupSquareEquiv`.
- `diskToSupSquare_image_closedBall`: the image of `closedBall (0 : ℂ) R` is exactly the
  sup-ball `[-R, R]²` for `R ≥ 0`.
- The map is radial but not `1`-Lipschitz, so it is a coordinate change, not an area
  bound. It is the natural candidate to compose with a chart when testing whether a
  filling admits a `1`-Lipschitz map onto the `√2` square of §3.12.

### 3.14 `BrouwerDiskFilling`: no retraction, and `π²/2` on every topological disk

- `no_retraction_closedBall_to_sphere`: the closed unit disk in `ℂ` does not retract onto
  its boundary circle. Mathlib lacks a `2`-dimensional Brouwer theorem; the proof uses
  `AddCircle.windingNumber` (winding `1` for the boundary loop, `0` for the constant loop)
  and simple connectivity of the convex disk.
- `no_retraction_of_disk_homeomorph` transports this along a homeomorphism
  `M ≃ₜ closedBall 0 1` that carries a continuous `ι` onto the boundary circle.
- `IsometricFilling.ofDiskHomeomorph` builds an `IsometricFilling` from an isometric
  boundary circle on a topological disk, proving the `no_boundary_retraction` field.
  `disk_filling_area_ge_pi_sq_div_two` then gives `π²/2 ≤ μH[2] univ` with no topological
  hypothesis beyond "homeomorphic to the disk".
- Caveat: `IsTopologicalFilling F` was already derivable from the structure field, so the
  earlier theorems were not conditional as stated. The new fact is that the field is true
  for disks. Fillings of higher genus still need their own no-retraction argument.

### 3.15 `HandleExcessBound`: collar plus handle core

- `hausdorffMeasure_handle_decomposition`: a measurable disjoint split `U ∪ H = univ` gives
  `μH[2] univ = μH[2] U + μH[2] H`.
- `gromov_eight_add_handle_excess`: `8 ≤ μH[2] U` and `c ≤ μH[2] H` give
  `8 + c ≤ μH[2] univ`, strictly above `8` when `c > 0`.
- `mean_ball_add_deficit_ge_of_handle_excess`: in the conservation law of §3.4 the same
  hypotheses give `4 + c/2 ≤ mean ball + cap deficit`.
- The collar bound is a hypothesis. These lemmas only fix how a collar bound and a
  handle-core area add up.

---

### 3.16 `CubeSectionProjection`: the sharp `9/4` cube-section inequality

- `cubeStrip_projection_sum_le`: for `|a|, |b| ≤ 1` and any `c`,
  `(1 + |a| + |b|) · λ{(x, y) ∈ [0,1]² : 0 ≤ a x + b y + c ≤ 1} ≤ 9/4`. The left side is the
  total area of the three coordinate projections of the plane `z = a x + b y + c` cut by the
  unit cube.
- Proof: reflections reduce to `a, b ≥ 0`. For `a + b > 1`, two corner triangles with legs inside
  the square lie outside the strip and have total area at least `(a + b - 1)² / (4ab)`. The rest
  is `(a + b - 2)² ≥ 0`.
- The constant is sharp (hexagonal section at `a = b = 1`, `c = -1/2`); the equality case is
  not formalized. This is step (a) of the `16π²/27` plan in `plans/sixteen_pi_sq_27.md`.

### 3.17 `ThreeAnchorRectangle`: the anchor-spacing generalization of the diamond

- `anchorRect_subset_range`: for anchors `a₀`, `a₀ + φ` with `0 < φ < π`, the pair map
  `(d(·, a₀), d(·, a₀ + φ))` covers the rectangle `{φ ≤ x + y ≤ 2π - φ, |x - y| ≤ φ}` of area
  `2φ(π - φ)`. The case `φ = π/2` is the quarter diamond.
- `threePointMap_proj_{01,12,20}_superset`: each coordinate-pair projection of the three-anchor
  map contains `anchorRect (2π/3)`, of area `4π²/9` (`hausdorffMeasure_two_anchorRect_twoThirds`).
- On its own `anchorRect_area_le` gives at most `π²/2` (at `φ = π/2`). The gain toward `16π²/27`
  needs the rectifiable inequality `μH[2](S) ≥ (4/9) Σ λ(π_ij S)`, steps (b)–(d) of the plan.

### 3.18 `LipschitzSixteenPiSq`: `16π²/27` without the area formula

- `LipschitzParamFilling` adds a compact domain `K ⊂ ℝ²` and a Lipschitz surjection
  `param : K → M` to `IsometricFilling`, and nothing else. It assumes no area formula.
- Key inequality `sum_volume_pairProj_le_hausdorff`: for `g : ℝ² → ℓ^∞_3` Lipschitz on compact
  `K`, `Σ_k λ(π_{k+1,k+2}(g K)) ≤ (9/4) · μH[2](g K)`. Applied to
  `g = threePointMap ∘ param`, together with `ThreeAnchorArea.le_volume_pairProj`, it gives
  `gromov_lipschitz_sixteen_pi_sq_div_27`.
- Proof of the key inequality, steps (c)–(d) of `plans/sixteen_pi_sq_27.md`. Mathlib already
  contains the needed decomposition, so no Jacobian integrals are needed.
  - **Pieces.** Rademacher gives a.e. differentiability.
    `exists_partition_approximatesLinearOn_of_hasFDerivWithinAt` then splits the
    differentiability set into disjoint measurable pieces on which `g` is `r(A)`-close to a
    linear `A`. The scale `r(A)` is chosen *good* (`exists_goodScale`):
    - each `π_k ∘ g` expands area by at most `|m_k(A)| + slack`
      (`addHaar_image_le_mul_of_det_lt`);
    - if the minors satisfy `S(A) = Σ|m_k| > η`, then `r‖u‖ ≤ η‖Au‖`.
  - **Nondegenerate pieces.** On these `g` is injective. For a cover `{E_n}`, the preimages
    `B_n` satisfy `‖A(x − y)‖ ≤ diam E_n / (1 − η)`, so `LinearImageProjection` gives
    `Σ_k λ(π_k g B_n) ≤ (9/4 + 60η) diam(E_n)²`. Taking the infimum in
    `hausdorffMeasure_apply` bounds the projections by `(9/4 + 60η) μH[2]`.
  - **Assembly.** Images of nondegenerate pieces are Borel (Lusin–Souslin). After
    disjointing them, `μH[2]` is additive. Degenerate pieces add `≤ 5η λ(K)`, and the null set
    adds nothing. Then let `η → 0`.
- **Non-vacuity** (`HemisphereWitness`). The closed upper unit hemisphere with the angle metric
  is a `LipschitzParamFilling`.
  - The metric's triangle inequality is `angle_le_angle_add_angle`.
  - Chord and arc are comparable, so the hemisphere is compact.
  - The boundary `(cos θ, sin θ, 0)` is an isometry.
  - Vertical projection is a homeomorphism onto the disk, so Brouwer gives
    `no_boundary_retraction`.
  - Spherical coordinates give the Lipschitz parametrization.
- **Bridge.** `LipschitzParamFilling.sum_volume_pairProj_range_le` proves, for every Lipschitz
  `f : M → ℓ^∞_3`, the combined projection inequality that `area_formula` was used for.
- Size: six modules (`LipschitzParamFilling`, `NearlyLinearPieceBound`, `LinearApproxPieces`,
  `PieceAreaLowerBound`, `LipschitzSixteenPiSq`, `HemisphereWitness`), about 1,200 lines.
  `#print axioms` gives only `propext`, `Classical.choice` and `Quot.sound`.

### 3.19 `NAnchorBound`: `2π²/3` via Brunn–Minkowski

- `BrunnMinkowskiPlane`: `(√λ(A) + √λ(B))² ≤ λ(A + B)` for nonempty compact `A, B ⊆ ℝ²`. Mathlib
  does not have this inequality. The proof uses slices, the layer-cake formula and AM–GM.
- `ZonotopeMinkowski`: the Steiner formula for zonotopes and Minkowski's inequality
  `λ(L) λ(Z) ≤ V(L, Z)²`. Together they give the sharp per-plane bound
  `(Σ_{i,j} |m_ij(A)|) λ(B) ≤ (n²/2) d²`.
- `NearlyLinearN`: `Σ_{i,j} λ(π_ij(g K)) ≤ (n²/2) μH[2](g K)` for Lipschitz `g : ℝ² → ℓ^∞_n`.
- `NAnchorBound`: `μH[2](M) ≥ (2π²/3)(1 - 1/n²)` for odd `n` (`gromov_lipschitz_nAnchor`). The
  limit is `gromov_lipschitz_two_pi_sq_div_three`: `μH[2](M) ≥ 2π²/3`.
- This explains the LP of §7. Its optimum at `n = 5, 7, 9` is exactly `(2π²/3)(1 - 1/n²)`, with
  uniform weights. So `2π²/3` is the ceiling of pair calibrations in `ℓ^∞`.
- About 1,600 lines in four modules. The axioms are only `propext`, `Classical.choice` and
  `Quot.sound`.

### 3.20 `PuCrofton`: Pu's inequality and the sharp `2π` for conformal hemispheres

The project's first use of **integral geometry**. Work in the affine (gnomonic) chart `ℂ` of
`RP²`, i.e. of the open hemisphere `z ↦ (re z, im z, 1)/√(1 + |z|²)`. Great semicircles joining
antipodal boundary points become the lines `ℓ(p, φ) = {e^{iφ}(p + iτ) : τ ∈ ℝ}`.

- **The model.**
  - The round speed along `ℓ(p, φ)` is `√(1+p²)/(1+p²+τ²)`, and every line has length `π`
    (`integral_speed`).
  - The round area density is `(1+|z|²)^{-3/2}`, with total `2π` (`roundMass_one`).
  - `cos_integral_speed` shows that the speed-length between two points of a line is their
    great-circle distance. `linePt_on_great_circle` shows the lines are great circles.
- **Crofton formula** (`crofton`). For measurable `ρ : ℂ → ℝ≥0∞`,
  `∫_{(0,π]} ∫_ℝ (1+p²)^{-3/2} · lineLength ρ p φ dp dφ = π ∫ ρ dA_round`.
  - For fixed `φ`, `(p, τ) ↦ e^{iφ}(p + iτ)` is a rotation. The kernel it produces averages over
    `φ` to `π · roundDensity`, because `∫₀^π dψ/(1 + a cos²ψ) = π/√(1+a)`. That integral uses the
    antiderivative `arccos(√(1+a) cos ψ / √(1 + a cos²ψ))` and periodicity.
  - Rotation invariance (`LinearIsometryEquiv.measurePreserving`), Tonelli and polar form finish
    the proof.
- **Pu's inequality** (`pu_inequality`). If every line has `ρ`-length `≥ L`, then
  `∫ ρ² dA_round ≥ (2/π) L²`. The proof: Crofton gives `∫ ρ dA_round ≥ 2L`, and the pointwise
  AM–GM bound `2tρ ≤ ρ² + t²` with `t = L/π` finishes it. This is Pu's constant on `RP²`.
- **The conjecture in the conformal class** (`conformal_hemisphere_area_ge_two_pi`). Antipodal
  boundary points at distance `π` force every great semicircle to have `ρ`-length `≥ π`, hence
  area `≥ 2π`. This replaces the unproved tail-inradius hypothesis of §3.3 and §3.9 by the
  boundary condition itself.
- **Stability and rigidity.** `conformal_hemisphere_stability` gives
  `area ≥ 2π + ∫ (ρ − 1)² dA_round`, using `ρ² + 1 = (ρ − 1)² + 2ρ`. Consequently
  `conformal_hemisphere_rigidity`: area `2π` forces `ρ = 1` a.e.
- **Bounded dilatation** (`quasiconformal_hemisphere_area`). Principal stretches
  `σmax ≤ K σmin` give area `≥ 2π/K`.
- **Scope.** This is the conformal class of the round hemisphere *with the standard boundary
  parametrization*.
  - Every Riemannian disk is conformal to the hemisphere, but the boundary correspondence need
    not commute with the antipodal map. Gromov's argument instead glues antipodal boundary
    points and uniformizes the resulting `RP²`, and Mathlib has no uniformization theorem.
    `pu_inequality` is precisely the analytic step that follows.
  - The statements concern the real conformal area. Passing to `8 ≤ μH[2]` of the induced
    metric space needs the lower half of the area formula.
- **Size and check.** About 700 lines. `#print axioms` gives `propext`, `Classical.choice` and
  `Quot.sound`. Independently, `scripts/pu_crofton_check.py` (quadrature) reproduces Crofton to
  `7.6e-15`, exact equality for `ρ = 1`, and Pu's ratio `≥ 1.224` on 20 random metrics.

### 3.21 `IsodiametricPlane`: the planar isodiametric inequality

- `volume_le_pi_div_four_mul_ediam_sq`: `λ(s) ≤ (π/4) diam(s)²` for every `s ⊆ ℂ`.
  - Replace `s` by its closure, of the same diameter. Translate a lowest point to `0`, so the
    set lies in the closed upper half plane.
  - In polar coordinates (`Complex.lintegral_comp_polarCoord_symm`, then Tonelli), the ray of
    angle `θ` contributes at most `a(θ)²/2`, where `a(θ)` is the largest radius on it. Rays with
    `θ < 0` contribute nothing.
  - Rays `θ` and `θ + π/2` meet at a right angle, so `a(θ)² + a(θ + π/2)² ≤ diam²`
    (`sSup_sq_add_sSup_sq_le`). Integrating over `θ ∈ [0, π/2)` gives `π diam²/4`.
- `planarIsodiametricInequality`: `PlanarIsodiametricInequality` holds. It follows via
  `Measure.le_mkMetric` with `(4/π) · volume`.
- Unconditional corollaries:
  - `muH_ge_eight_of_lipschitz_area_ge_two_pi`: a `1`-Lipschitz `φ : M → ℂ` with image area
    `≥ 2π` gives `8 ≤ μH[2]`.
  - `conformal_h_area_of_lipschitz_chart'` and `gromov_eight_of_uniformized_conformal_disk'`.
- Since `μH[2]` on `ℂ` is add-Haar (Mathlib), `μH[2] = c · volume` with `c ≥ 4/π`. The reverse
  bound `c ≤ 4/π` (Vitali) is not formalized.
- About 330 lines, standard axioms only.

### 3.22 `ConformalAreaFormula`, `StereographicPu`, `ConformalHemisphereFilling`: from `2π` to `8 ≤ μH[2]`

- `ConformalAreaFormula.area_lower_bound` gives `(4/π) ∫_U λ² ≤ μH[2] (Φ '' U)` for `Φ`
  continuous, injective and locally co-Lipschitz with continuous factor `λ > 0` on an open
  `U ⊆ ℂ`.
  - On a compact `K ⊆ U`: a Lebesgue number of the balls where `λ ≤ λ(z)/(1−ε)` and the
    co-Lipschitz bound holds. A positive minimum of `dist (Φ w₁) (Φ w₂)` on
    `{|w₁ − w₂| ≥ η}` gives uniform continuity of `Φ⁻¹`.
  - Small sets `s ⊆ M` then have preimage inside one ball. The isodiametric inequality and
    `Measure.le_mkMetric` bound the pushforward of `λ² dz|_K` by `(1−ε)^{-4} (π/4) μH[2]`.
  - `ε → 0` uses `ENNReal.le_of_forall_lt_one_mul_le`, and `U` is exhausted by compacts.
- `StereographicPu` relates the charts by `z = 2w/(1−|w|²)`.
  - Jacobian: `det = 4(1+|w|²)/(1−|w|²)³`, computed in the basis `1, i`. Times
    `roundDensity` this gives `4/(1+|w|²)²`. Hence `conformalArea (gnomonicFactor λ) = ∫_𝔻 λ²`.
  - Lines `ℓ(p, φ)` become curves with `|curve'| = speed · (1+|curve|²)/2`. The algebraic core
    is `p²τ² + (s+1+p²)² = (1+p²)(1+s)²` with `s² = 1+p²+τ²`. The curves end at
    `e^{i(φ ± π/2)}`.
- `ConformalHemisphereFilling.eight_le_muH_of_conformal_hemisphere`: for `F : IsometricFilling M`
  and `Φ` continuous on the closed disk, injective and metrically conformal with factor `λ`
  (continuous, `> 0`) on `𝔻`, with `Φ(e^{iθ}) = ι θ`, we get `8 ≤ μH[2] univ`.
  - `dist_le_integral_of_speed`, a metric mean value inequality via
    `image_le_of_liminf_slope_right_le_deriv_boundary`, bounds `dist(Φγ(−T), Φγ(T))` by the
    `λ`-length. Letting `T → ∞` and using `dist (ι(φ−π/2)) (ι(φ+π/2)) = π` gives
    `lineLength ≥ π`. Then `conformal_hemisphere_area_ge_two_pi` applies.
- **Remaining hypotheses.** A global conformal parametrization by the closed disk with the
  *standard* boundary map `θ ↦ ι θ` (surjectivity of `Φ` is not needed). For a general
  Riemannian disk this needs uniformization with an antipodally compatible boundary map, or
  Gromov's `RP²` gluing. Neither is in Mathlib. The upper area formula, and hence a `μH[2]`
  rigidity statement, is not formalized.
- About 290 + 430 + 270 lines, standard axioms only.

## 4. Key mathematical and numerical findings

### 4.1 The `8` vs `2π` normalization

Several early statements compared `μH[2]` bounds directly with `2π`. These include the
original conjecture statement and ratios such as "`π / 2π`". Because `μH[2] = (4/π)·area` on
Riemannian surfaces, such comparisons understate the target by a factor of `4/π`.

The repository now states the conjecture as `8 ≤ μH[2]`, and every numerical table is in one
declared unit. In consistent units the main theorem reaches **`0.617`** of the conjectured
value, not the `0.785` that a naive comparison suggests.

### 4.2 The `4π²/9` vs `16π²/27` rectifiability obstruction

With three equidistant anchors, `q₃ : M → L^∞_3` sends `∂M` to a space curve `γ₃`.

- Each coordinate-pair projection of `γ₃` bounds a rectangle of area `4π²/9 ≈ 4.386`. This
  is *below* `π²/2`.
- For arbitrary sets, summing the three projections gains nothing. A cube attains
  `∑ λ(πᵢⱼ S) = 3 μH[2](S)`, so the bound stays `4π²/9`. **With the current abstract
  `IsometricFilling`, no Lean theorem strictly above `π²/2` is possible along this route.**
- For 2-rectifiable images, the sup-norm density of a plane is at least the projection
  density, `(4/9)‖n‖₁`. Equality holds on the diagonal plane, whose section is a hexagon.
  This gives `μH[2] ≥ 16π²/27 ≈ 5.849`, which is 18.5 % above `π²/2` and within 2.4 % of the
  numerical `L^∞_3` ceiling `5.993`.
- A semi-infinite LP over pair calibrations (`discover_extremal_bound.py`) reproduces
  `16π²/27` at `n = 3`. With 300 rounds it rises to `6.528` at `n = 11` (§7).
- Formalizing this route needs a rectifiability field and the area formula in normed
  spaces, neither of which is in Mathlib yet.

The obstruction is therefore structural, not technical. Beating `π²/2` requires more
information about `M` than "compact metric space with no retraction".

### 4.3 `L^∞_n` multi-anchor asymptotics: `a + b/n → 8`

The minimal sup-norm area of disks bounded by the `n`-anchor curve `γ_n` caps what any
`n`-anchor argument can prove. Its numerical estimates ("ceilings") are upper bounds.

| odd `n` | 3 | 5 | 7 | 9 | 11 | 13 | 15 |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| ceiling, overnight 4-ring mesh | 6.001 | 6.855 | 7.248 | 7.464 | 7.602 | 7.702 | 7.772 |
| ceiling, earlier 12-ring mesh | 5.993 | 6.809 | — | — | — | — | — |

- Earlier finer meshes (`m = 3…8` effective anchors) fit `a + b/m` with `a = 8.03`.
- The overnight odd-`n` sweep fits `a + b/n` with `a = 8.21` (all `n`) and `a = 8.23`
  (`n ≥ 7`, residual `0.002`). A `1/n²` model fits badly.
- Every `n ≥ 5` ceiling exceeds `14ζ(3)/π ↦ 6.820`.

**Reading.** The limit is consistent with **`8`**, the hemisphere's `μH[2]`. The hemisphere
is itself an isometric filling, so the true limit is at most `8`. The overshoot to `8.2`
comes from the coarse meshes and from all 84 overnight runs hitting their 420 s cap. The
data do *not* point to `14ζ(3)/π`, the limit of optimal constant-coefficient pair
calibrations.

Ceilings are upper bounds. They show that `n`-anchor arguments are not ruled out from
reaching `8`. They prove nothing about `M`.

### 4.4 `k = 64` Steiner-certified genus 0–3 search

Discrete fillings are flat-triangle surfaces with 24 boundary vertices. They are optimized
by L-BFGS-B with exact subgradients plus subgradient kicks. Each final metric is
**certified**: the boundary isometry is checked on a Steiner graph with `k` subdivisions per
edge, at tolerance `1e-10`.

| genus | best `A/2π`, overnight (`k = 64`, 8 runs) | median | best `A/2π`, project (`k = 48`) |
| :---: | :---: | :---: | :---: |
| 0 | 1.0346 | 1.2561 | **1.0094** |
| 1 | 1.0629 | 1.2819 | **1.0431** |
| 2 | 1.1156 | 1.4269 | **1.0942** |
| 3 | **1.2562** | 1.7398 | — (adversarial hunt: 1.444) |

- **All 32 overnight runs are certified strictly feasible at `k = 64`.**
- No certified metric of any genus, in any run, came in below `A/2π = 1`.
- An adversarial hunt on genus 2/3 with necks, collars and shortcut balls (48 runs) also
  found nothing below 1 (48 planned runs, one stopped incomplete). Its starts did worse than the plain hemisphere start.
- The best values increase with genus. A fit gives `A/2π ≈ 1 + 0.076 g`. Genus 0 itself
  stops 1–3.5 % above its known optimum, and the gap grows with mesh size, so this trend
  most likely measures optimization difficulty, not a true handle penalty.
- Distance-sphere slice profiles show that pointwise slice hypotheses of the form
  `c sin t ≤ L(t)` fail at every genus. This rules out a natural coarea route to `8`.

### 4.5 High-resolution convergence: `N = 48`, `k = 64` and `N_b ≈ 192`

A primary run of 3 h 25 min (8 workers, `benchmarks/intense_four_hour_discovery.json`)
doubled the resolution of both searches. A shorter baseline run
(`intense_two_hour_discovery.json`) is kept for comparison.

| genus | best `A/2π`, `N_b = 48` (8 runs) | certified | project best (`N_b = 24`) |
| :---: | :---: | :---: | :---: |
| 0 | 1.0848 | 8/8 | **1.0094** |
| 1 | 1.1766 | 8/8 | **1.0431** |
| 2 | 1.2333 | 8/8 | **1.0942** |

| odd `n` | 3 | 5 | 7 | 9 | 11 | 13 | 15 | 17 | 19 |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `L^∞_n` ceiling, `N_b ≈ 192` | 6.001 | 6.868 | 7.251 | 7.468 | 7.618 | 7.707 | 7.786 | 7.853 | 7.881 |

- **Genus search.** All 24 metrics are certified strictly feasible on `k = 64`, and none is
  below `2π`. The finer mesh did *not* improve on the `N_b = 24` bests. Each iteration costs
  about 3× more, so the stage budget rather than the iteration cap was binding. Half the
  restores fell back to the certified start. The result is under-converged, not sharper.
- **`L^∞_n` ceilings.**
  - `n = 17` and `n = 19` extend the monotone rise toward `8`.
  - The fit `a + b/n` gives `a = 8.23` (all `n`) and `8.26` (`n ≥ 7`). Both are essentially
    unchanged from §4.3.
  - All 54 runs hit the 900 s cap.
  - With 4 rings, the doubled boundary leaves the ceilings slightly *above* the `N_b ≈ 96`
    values. The overshoot past `8` is therefore a resolution/budget artefact.
- **Conclusion.** The higher resolution confirms §4.3–4.4 qualitatively: there is no
  counterexample, and the anchor limit is consistent with `8`. It does not sharpen any
  number. That would need much longer runs, or warm starts from converged coarse metrics.

---

### 4.6 Midpoint-subdivision warm starts and proportional rings

`benchmarks/midpoint_subdivision_sprint.json`, 7057 s on 7 workers.

- **Warm starts at `N_b = 48`.** The best `N_b = 24` metrics are refined by exact 1-to-4
  midpoint subdivision, which keeps the same surface and area. They are then optimized on
  `k = 16` and certified on `k = 64`.

  | genus | coarse `N_b = 24` | certified `N_b = 48` (warm start) | previous `N_b = 48` |
  | :---: | :---: | :---: | :---: |
  | 0 | 1.0094 | **1.0139** | 1.0848 |
  | 1 | 1.0431 | **1.0459** | 1.1766 |
  | 2 | 1.0942 | **1.0959** | 1.2333 |

  - The `N_b = 48` numbers drop sharply, to within `0.2–0.5 %` of the coarse values, but none
    goes below them. The target `1.003` for genus 0 was not reached.
  - The refinement is *not* feasible for the 48-point problem as is. The new boundary
    midpoints carry new constraints (genus-0 violation `4.9e-3` on `k = 64`).
  - The main loss is the `k = 16 → k = 64` certification rescale: `0.8–1.3 %` in length.
    The penalized genus-0 optimum was `0.9990` on `k = 16`.
  - Only 6 trajectories completed, against 48 planned (3 jittered starts were infeasible).
    The `1e4` stage never ran for lack of budget. These metrics are under-converged.
  - The triangle-barrier weight was lowered for the 4×-finer mesh. The README lists every
    deviation.
- **Proportional rings for `L^∞_n`.** `R = 8` rings at `M ≈ 128` lower every ceiling
  (`n = 15`: `7.786 → 7.679`; `n = 3`: `6.001 → 5.997`). The `a + b/n` fit falls from
  `8.23–8.26` to `8.09–8.11`. So the radial-ring bottleneck accounted for more than half of
  the overshoot past `8`. Every run still hit its cap, so the remaining excess is consistent
  with under-convergence. A limit of exactly `8` is consistent with the data but not shown.

## 5. What is and is not established

**Established (kernel-checked, unconditional given `IsometricFilling`):**

- `μH[2](M) ≥ π²/2`, i.e. Riemannian area `≥ 0.617 · 2π`.
- The exact area = half-balls + cap-deficit identity (assuming only `SFinite`).
- Its real form with the `π²/2` input: `π²/4 ≤ mean ball + cap deficit` (finite area, `SFinite`).
- The exact two- and three-shell decompositions and the outer-shell bound `320/(81π)`.
- `μH[2](M) ≥ 2π²/3 ≈ 6.580` (area `≥ 0.822 · 2π`) for every `LipschitzParamFilling` (§3.19).
- `μH[2](M) ≥ 16π²/27 ≈ 5.849` (area `≥ 0.731 · 2π`) for every `LipschitzParamFilling`, i.e.
  every filling with a Lipschitz parametrization by a compact subset of `ℝ²` (§3.18). This
  class has no analytic hypothesis and contains the round hemisphere (`HemisphereWitness`).
- Pu's inequality for conformal metrics on `RP²`, and the **sharp** conjectured area `2π` for
  every conformal metric on the round hemisphere whose antipodal boundary points are at distance
  `π`, with stability and rigidity (§3.20). These concern the real conformal area, not `μH[2]`.
- The **sharp** bound `8 ≤ μH[2]` for every isometric filling of the circle by a disk with a
  continuous metric, conformal or not (`IvanovDiskBoundary.eight_le_muH_of_isometricFilling`).
  The metric has to be continuous up to the boundary in a chart by the closed unit disk, and the
  chart has to map the unit circle bijectively onto the boundary circle.
- The planar isodiametric inequality, i.e. `PlanarIsodiametricInequality` (§3.21).

**Established conditionally (hypothesis stated in the theorem):**

- `2π` for conformal disks under the tail-inradius condition. Superseded, for metrics
  conformal to the hemisphere with standard boundary, by §3.20, which needs no such condition.
- `4/π` strictly beaten under a core-cover condition.
- `μH[2] ≥ 8` from a `1`-Lipschitz map to `ℂ` with image area `2π`. The isodiametric
  hypothesis has been removed (§3.21); only the image-area hypothesis remains.
- `μH[2] ≥ 8` for conformal disks, given a `1`-Lipschitz chart with image area
  `≥ conformalArea λ` and ray-tail bounds. The isodiametric hypothesis has been removed.
- The conjecture is equivalent to `mean ball + deficit ≥ 4`.

**Not established:**

- The conjecture itself, for any genus, in the general `IsometricFilling` setting.
- Any bound above `π²/2` for general `IsometricFilling`s, which have no parametrization. §4.2
  shows the projection route cannot give one without rectifiability.
- The numerical findings in §4.3–§4.6 and §7. These are evidence, not proof.

---

## 6. Outlook

1. **Rectifiability.** Done for Lipschitz-parametrized fillings (§3.18), with the
   hemisphere as a witness. Still open: proving Kirchheim's `area_formula` field itself, which
   the projection route no longer needs.
2. **Planar isodiametric inequality.** Done (§3.21): `(4/π)·volume ≤ μH[2]` on `ℂ`. Still
   open: the reverse inequality, via Vitali covering, which would give `μH[2] = (4/π)·area`.
3. **Pu's theorem.** Done for the conformal class of the hemisphere with standard boundary
   (§3.20), with no tail hypothesis. Next steps:
   - transport `pu_inequality` to the stereographic disk model of §3.3;
   - prove the lower half of the area formula for conformal parametrizations, i.e. distances
     `≥ (1 − ε) ρ ·` round distance locally, plus the isodiametric inequality. This turns the
     conformal `2π` into `8 ≤ μH[2]` for the induced metric space.
   - On this route the general disk case needs uniformization of `RP²`. The Ivanov route proves
     the disk case without it, as `8 ≤ μH[2]`, for every metric that is continuous up to the
     boundary (`IvanovDiskBoundary.eight_le_muH_of_isometricFilling`).
4. **Core covering.** Proving the `f̂(3)` covering condition of §3.5 would give the first
   unconditional improvement of the Fourier-mode route.
5. **Numerics.** Run finer `L^∞_n` meshes to convergence to pin the limit at `8`. Give
   genus `≥ 2` searches larger budgets to separate optimizer gaps from true handle costs.

---

## 7. 24-Hour Marathon Discovery & Formalization Synthesis

The marathon added three kernel-checked modules and ran a checkpointed numerical campaign. The
campaign used 56 jobs, 21 h 27 min wall clock (29 Nov 17:46 UTC – 30 Nov 15:13 UTC) and
60.2 job-hours. A rerun of the 12 killed jobs (30 Nov 15:29–23:51 UTC, 73.4 job-hours in
total over 68 attempts) completed all 56. Lean builds and Python compute never overlapped.

### Formal results (Milestones 1–3)

All three modules pass with **0 `sorry`, 0 `admit`, 0 custom axioms**. `#print axioms` reports only
`propext`, `Classical.choice` and `Quot.sound`.

| Module | Headline declarations | What it proves |
| :--- | :--- | :--- |
| `SquareToDiskChart` | `diskToSupSquare`, `diskToSupSquare_norm_eq`, `diskToSupSquare_surjOn_closedBall`, `supSquareToDisk`, `diskSupSquareEquiv` | An explicit radial bijection `ℂ ≃ (Fin 2 → ℝ)` with `‖diskToSupSquare z‖∞ = ‖z‖₂`. It maps `closedBall 0 R` onto the sup-norm square of radius `R`. |
| `BrouwerDiskFilling` | `no_retraction_closedBall_to_sphere`, `isTopologicalFilling_of_disk_homeomorph`, `disk_filling_area_ge_pi_sq_div_two` | The closed unit disk does not retract onto its boundary circle. The proof uses winding numbers of `AddCircle` lifts, since Mathlib has no 2-D Brouwer theorem. Every filling homeomorphic to the disk is a topological filling, so it satisfies `π²/2 ≤ μH[2]`. |
| `HandleExcessBound` | `hausdorffMeasure_handle_decomposition`, `gromov_eight_add_handle_excess`, `mean_ball_add_deficit_ge_of_handle_excess` | Area splits additively into a collar `U` and a measurable handle core `H`. `8 ≤ μH[2] U` and `c ≤ μH[2] H` give `8 + c ≤ μH[2] univ`, which equals `4 + c/2 ≤ mean ball + cap deficit`. |

**Scope.** `IsometricFilling` already carries a `no_boundary_retraction` field, so on that class
`IsTopologicalFilling` is immediate. The new content is that the hypothesis holds for every
disk-homeomorphic surface. The collar bound `8 ≤ μH[2] U` in `HandleExcessBound` is an assumption:
it is Gromov's bound restricted to the collar.

### Numerical campaign (Milestone 4)

Script: `scripts/marathon_24h_systolic_engine.py`, using the vectorized area in
`scripts/fast_linf_area.py`. Data: `benchmarks/marathon_24h_discovery.jsonl` (one record per job),
`benchmarks/marathon_24h_summary.json` and `benchmarks/marathon_24h_discovery.log`.

- **Runtime setup.** Each job ran in its own process with a hard wall-clock cap (A: 2400 s,
  B: 3600 s). There were at most 3 workers and 1 Part B job at a time, with single-threaded BLAS.
  Peak process-tree RSS was 1.84 GB (including the rerun), under the 3.5 GB limit.
- **Area check.** The vectorized area agrees with the reference `surface_muh` to within
  `6e-9`, and to within `1e-13` on most meshes. Every reported area is re-evaluated with the
  reference code.

**Part A — `L^∞_n` ceilings at `R = 12` rings and `M ≈ 192` boundary points.** Each value is an
upper bound on the minimal discrete `μH[2]` of an `n`-anchor filling. Lower is better, and the
hemisphere has `8`.

| `n` | 3 | 5 | 7 | 9 | 11 | 13 | 15 | 17 | 19 | 21 |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| ceiling (`R = 12`) | **5.9926** | **6.8079** | **7.1572** | **7.3519** | **7.4770** | **7.5626** | **7.6284** | 7.6784 | 7.7214 | 7.7547 |
| median of restarts | 5.9949 | 6.8138 | 7.1646 | 7.3620 | 7.4892 | 7.5812 | 7.6500 | 7.6963 | 7.7450 | 7.7676 |
| previous ceiling (`R = 8`) | 5.997 | 6.8204 | 7.1822 | 7.3865 | 7.5178 | 7.6106 | 7.6788 | — | — | — |

| fit | limit `a` | `b` | max residual |
| :--- | :---: | :---: | :---: |
| `a + b/n`, all 10 points | **8.040** | −6.153 | 0.0080 |
| `a + b/n`, `n ≥ 7` | 8.048 | −6.258 | 0.0048 |
| `a + b/n`, `n ≥ 11` | 8.058 | −6.421 | 0.0025 |
| `a + b/n²`, all points | 7.648 | −15.87 | 0.21 (rejected) |

- **Ceilings.** Every ceiling from `n = 3` to `n = 15` is below the previous `R = 8` value.
- **Fit.** The `a + b/n` extrapolation falls from `8.09` to `8.04`, within `0.5 %` of the
  hemisphere value `8`. The `1/n²` model fits far worse.
- **Caveat.** The fitted limit rises slightly as small `n` are dropped. Restarts for `n ≥ 7` all
  stopped at their time budget, so the large-`n` ceilings are the least converged. A limit of
  exactly `8` is consistent with the data but not shown.

**Part B — certified genus 0–3 metrics.** The pipeline:
1. Train on the `k = 32` Steiner graph.
2. Certify on `k = 64` with strict feasibility tolerance `1e-10`, using barrier weight `1e-2/16`.
3. Warm-start genus 0–2 from the 1-to-4 midpoint subdivision of the best `N_b = 24` metric
   (`N_b = 48`).
4. Run genus 3 at `N_b = 24`.

| genus | `N_b` | previous best certified | **marathon best** (`A / 2π`) | median certified | certified / 4 |
| :---: | :---: | :---: | :---: | :---: | :---: |
| 0 | 48 | 1.0139 (`N_b = 48`), 1.0094 (`N_b = 24`) | **1.00537** | 1.0061 | 4 |
| 1 | 48 | 1.0459 (`N_b = 48`), 1.0431 (`N_b = 24`) | **1.03642** | 1.0381 | 4 |
| 2 | 48 | 1.0959 (`N_b = 48`), 1.0942 (`N_b = 24`) | **1.08629** | 1.0886 | 4 |
| 3 | 24 | 1.2562 | **1.19127** | 1.1943 | 4 |

- **Below the coarse values.** For the first time the `N_b = 48` metrics go below the coarse
  `N_b = 24` values, by 0.4 %, 0.6 % and 0.7 % for genus 0, 1 and 2.
- **Genus-0 target.** The target was `A < 1.005 · 2π`. It was **missed by `3.7e-4`**: the best
  value is `1.00537`.
- **Certification losses.** The `k = 32 → k = 64` rescale cost only `0.16–0.26 %` in length.
  That is down from `0.8–1.3 %` with the `k = 16` training graph.
- **Feasibility.** Every certified metric is strictly feasible, with `k = 64` violation below
  `6e-14`. All areas stay above `2π`.

**Handle excess.** Excess over the best genus-0 value, `A_min(g)/2π − A_min(0)/2π`:

| `g` | 1 | 2 | 3 |
| :---: | :---: | :---: | :---: |
| excess | 0.0311 | 0.0809 | 0.1859 (at the coarser `N_b = 24`) |

A linear fit gives `A_min(g)/2π ≈ 0.989 + 0.061 g`. The increments grow: `0.031`, `0.050`, `0.105`.
Genus 3 is inflated by its coarser mesh. These are areas of the best metrics the optimizer found.
They are upper bounds on the infimum for each genus, not lower bounds, so the "excess" measures
optimizer behaviour and does not prove that a handle costs area.

**Job outcomes.** The first pass finished 44 of 56 jobs; 12 were killed at their cap, and a
killed job writes no area.
- **First-pass kills.** Three (A `n = 9` and `n = 11` restart 1, B genus 1 trajectory 1) were
  caused by the host suspending from 22:27 to 05:54 UTC: `caffeinate -i` does not block lid-close
  sleep, and wall time across the suspension counted against the cap. Three more Part A restarts
  (`n = 17` and `n = 21` restart 2, `n = 21` restart 3) and six Part B trajectories (genus 2 and 3
  at jitter `0.002`, every genus at jitter `0.006`) hit their cap.
- **Rerun.** `--rerun-killed` reran exactly those 12 with longer caps (A: 3600 s, B: 5400 s) and a
  monotonic-clock watchdog that excludes host sleep. All 12 finished (`jobs_recovered_by_rerun =
  12`). The Part A restarts again stopped at their time budget, but two of them lowered the
  ceiling: `n = 17` to `7.6784` and `n = 21` to `7.7547`. The seven Part B trajectories certified
  at `1.00593` (g0), `1.03961`, `1.04849` (g1), `1.08878`, `1.08844` (g2), `1.19405`, `1.19447` (g3).
  None beat the first-pass bests, so the best-per-genus column is unchanged; the medians now use
  all 4 trajectories. Log: `benchmarks/marathon_24h_rerun.log`.
- **Outlier.** One certified genus-0 trajectory (jitter `0.012`) ended at `1.183`. It is a poor
  local optimum and is included in the medians above.

**Takeaways.**
1. The `L^∞_n` route keeps pointing to `8`, the hemisphere value, as the limit. It moved from
   `8.09` to `8.04` with finer rings.
2. Longer warm-started optimization lowers every genus value by 0.8–5 %. Genus 0 is now 0.54 %
   above `2π`, with no metric found below it.
3. The handle excess is positive and growing in every run so far. This is consistent with the
   conjecture, and is evidence, not proof.

### Extended campaign, stage 1: rectifiable pair-calibration LP

`scripts/extended_campaign.py --stage lp` reran the pair-calibration LP from
`discover_extremal_bound.projection_bound` with odd `n` (no antipodal pairs drop out), up to 300
cutting-plane rounds (previously 60), and a 5 h cap per job. Run: 1 Dec 00:12–02:15 UTC, 5 jobs,
all `ok`, peak process-tree RSS 230 MB. Log: `benchmarks/extended_lp.log`; records:
`benchmarks/extended_lp.jsonl`; summary: `benchmarks/extended_lp_summary.json`.

| `n` | rounds | converged | final ratio | best single pair | rectifiable bound | `/ 8` |
|---:|---:|:---:|---:|---:|---:|---:|
| 3  | 21  | yes | 1.0000001 | 4.3865 | **5.8487** (= 16π²/27 to 1e-7) | 0.731 |
| 5  | 89  | yes | 1.0000000 | 4.7374 | **6.3165** | 0.790 |
| 7  | 288 | yes | 1.0000001 | 4.8341 | **6.4455** | 0.806 |
| 9  | 300 | no  | 1.00023   | 4.8739 | **6.4981** | 0.812 |
| 11 | 300 | no  | 1.00128   | 4.8940 | **6.5283** | 0.816 |

- **The earlier "peak at `n = 5`" was an artefact of too few rounds.** With converged or nearly
  converged LPs the bound keeps rising with `n`: `5.849 → 6.317 → 6.446 → 6.498 → 6.528`.
- **Rows `n = 9, 11` are valid but conservative.** The plane search still found a violation of
  `0.02 %` and `0.13 %`; the weights are rescaled by that ratio, so the reported value is the LP
  value divided by the worst ratio found. The true LP optima are slightly higher.
- **Increments shrink fast:** `+0.468, +0.129, +0.053, +0.030`. The values are consistent with a
  limit near `6.6`, still below `14ζ(3)/π ≈ 6.820` and well below `8`. Pair projections alone
  cannot reach the conjecture.
- **Status.** These are numerical certificates with a heuristic (Nelder–Mead) search for the
  worst plane, not proofs. Only `n = 3` (`16π²/27`) has a paper proof, which is the target of
  `plans/sixteen_pi_sq_27.md`. A Lean `n = 5` analogue would need the same rectifiable machinery
  plus a 10-weight calibration, and would give `≈ 6.316`.

### Extended campaign, stage 2: genus 3 at `N_b = 48` and first genus-4 data

`scripts/extended_campaign.py --stage genus`: 8 jobs, one genus process at a time, all `ok`, all
4 + 4 trajectories Steiner-certified at `k = 64` (violation `< 6e-14`, strictly feasible). Peak
process-tree RSS 2.0 GB. Run: 1 Dec 02:15 UTC – 2 Dec 03:09 UTC. The runner was killed with its
Claude session at about 04:40 UTC on 1 Dec while trajectory 1 was in progress (nothing was
recorded for it); it was resumed at 13:52 UTC and reran that trajectory from scratch. Log:
`benchmarks/extended_genus.log`; records: `benchmarks/extended_genus.jsonl`; summary:
`benchmarks/extended_genus_summary.json`.

| task | start | trajectories `A/2π` (certified) | best | previous best |
| :--- | :--- | :--- | ---: | ---: |
| genus 3, `N_b = 48` | 1-to-4 subdivision of the `N_b = 24` record, `A/2π = 1.19773` | 1.20778, 1.20778, 1.21031, 1.20778 | 1.20778 | **1.19127** (`N_b = 24`) |
| genus 4, `N_b = 24` | hemisphere profile, `A/2π = 3.79–5.60` | 1.21310, 1.71995, 2.26484, 1.69617 | **1.21310** | none (first data) |

- **Genus 3 got worse, not better.** The subdivided start must be rescaled by `c = 1.00274` to
  be feasible on the finer graph, which costs `0.55 %` (`1.19127 → 1.19773`). Training at
  `k = 32` reached `1.1967–1.2030`, but every penalty stage hit its time budget, and the `k = 64`
  certification rescale (`1.0043–1.0054`) undid the gain. In two trajectories the certified
  candidate was the start itself.
- **The jitters did nothing for genus 3.** Jitters `0.002, 0.006, 0.012` had no feasible scale
  on the refined start, so trajectories 1–3 fell back to the exact start; three of the four
  results are identical. The `N_b = 24` record `1.19127` stands.
- **Genus 4 is far from converged.** Each run started from the hemisphere profile at
  `A/2π ≈ 3.8–5.6`, and every stage timed out while still descending. The spread
  (`1.21–2.26`) is optimizer noise. The best value, `1.2131`, is an upper bound on the genus-4
  infimum, `0.0218` above the genus-3 record; this is too unconverged to read as a handle cost.
- **What it says.** No metric below `2π` was found. A finer mesh needs a longer budget than
  2.5 h before it beats the coarse record; future refinement runs should certify on the coarse
  graph first and refine only with a budget that lets the penalty stages finish.

### Adversarial half-ball hunt (correction to `d9ea0bc`)

`scripts/adversarial_ball_hunt.py` minimizes the mean half-ball area `mean_i Area(B(b_i, π/2))`
on the certified `n_b = 24` genus 0–2 metrics. All results are certified at `k = 48`. The
commit message of `d9ea0bc` says "no filling found below π", which is too strong. Genus 0 ends at
`0.99898π` (it started at `0.99978π`). That is within Steiner discretization, since Steiner
ball areas are underestimates, so it is not a counterexample. Genus 1 and 2 end at `1.0035π` and
`1.0188π`. As a side effect, the hunt found a certified genus-2 metric with `A/2π = 1.04845`,
below the earlier `1.09417`. Details are in the README section "Adversarial Half-Ball Hunt".

### Extended campaign, stage 3: `L^∞_n` up to `n = 29`, genus 0 at `N_b = 96`, adversarial starts

`scripts/extended_campaign.py --stage long`: 31 jobs, all `ok`, peak process-tree RSS 2.9 GB.
Run: 2 Dec 03:09 UTC – 3 Dec 18:42 UTC. The runner was killed with its Claude session twice
(about 03:15 UTC on 2 Dec and about 15:40 UTC on 3 Dec); each time the in-progress jobs were lost
and rerun from scratch on resume, and no recorded job was affected. Log:
`benchmarks/extended_long.log`; records: `benchmarks/extended_long.jsonl`; summary:
`benchmarks/extended_long_summary.json`.

**`L^∞_n` ceilings** (`R = 16` rings, `M ≈ 232–272` boundary points, 4 restarts, 3 h each):

| `n` | 13 | 17 | 21 | 25 | 29 |
| :--- | :---: | :---: | :---: | :---: | :---: |
| ceiling (`R = 16`) | **7.5542** | **7.6658** | **7.7369** | **7.7881** | **7.8239** |
| median of restarts | 7.5615 | 7.6765 | 7.7494 | 7.8022 | 7.8390 |
| previous ceiling (`R = 12`) | 7.5626 | 7.6784 | 7.7547 | — | — |

| fit `a + b/n` | limit `a` | `b` | max residual |
| :--- | :---: | :---: | :---: |
| the 5 `R = 16` points | **8.042** | −6.357 | 0.0020 |
| best ceiling at every odd `n ≤ 21` plus 25, 29 (12 points, mixed `R`) | 8.033 | −6.123 | 0.0110 |
| same, `n ≥ 13` (7 points) | 8.040 | −6.269 | 0.0109 |

- The finer rings lower every overlapping ceiling by `0.008–0.018`, and the two new points
  `n = 25, 29` sit on the same `a + b/n` curve. The limit stays at `8.03–8.04`, so the
  extrapolation still points to the hemisphere value `8`. Ceilings are upper bounds on the
  `L^∞_n` filling area; the extrapolation is evidence, not a proof.

**Genus 0 at `N_b = 96`.** The memory probe found that the `k = 64` graph fits (2.2 GB peak,
38.8 M segments), so the four trajectories ran on an exact 1-to-4 subdivision of the best
`N_b = 48` metric. Unlike genus 3, no rescale was needed (scale `1.0`).

| trajectory (jitter) | 0 (0) | 1 (0.002) | 2 (0.006) | 3 (0.012) |
| :--- | :---: | :---: | :---: | :---: |
| start `A/2π` | 1.00537 | 1.01060 | 1.03761 | 1.14333 |
| certified `A/2π` | **1.00537** | 1.00971 | 1.02696 | 1.11267 |

Training at `k = 32` reached `1.00297` on trajectory 0, but both penalty stages hit their time
budget and the restore step returned the start, so the certified value equals the record
`1.00537` (unchanged). The jittered trajectories improved on their own starts but not on the
record. No genus-0 metric below `2π` was found.

**Adversarial starts** (`N_b = 48`, one trajectory each, all certified):

| start | genus 2: start → `A/2π` | genus 3: start → `A/2π` |
| :--- | :---: | :---: |
| neck | 2.707 → **1.4556** | 4.604 → **2.3698** |
| collar | 3.316 → 1.8801 | 6.929 → 3.3267 |
| shortcut | 2.930 → 2.4465 | 5.003 → 4.9414 |

All six stayed far above the genus records (`1.08629`, `1.19127`) and far above `2π`. Every
penalty stage timed out while still descending, so these are not converged; but none of the
deliberately bad starts found a lower-area basin. The hunt found no counterexample.

---

### Higher genus (g = 2, 3, 4): conformal-factor search and `HigherGenusFilling`

**Numerics** (`scripts/higher_genus_teichmuller_systole.py`,
`benchmarks/genus_2_3_4_teichmuller.json`). Piecewise-flat fillings with at least 400 vertices.
Variables: an interior-vertex discrete conformal factor over a hemisphere-profile base.
Optimizer: L-BFGS-B with Steiner-Dijkstra distance subgradients and penalties 1e2 to 1e4.
Certification: k = 16 Steiner graph plus the exact corner-cut bound. One restart per genus,
150 iterations per stage.

| g | V | n_b | certified area / 2π |
| :---: | :---: | :---: | :---: |
| 2 | 419 | 72 | 2.320 |
| 3 | 417 | 40 | 2.384 |
| 4 | 439 | 16 | 2.731 |

These numbers are upper bounds for a restricted model: one triangulation and one conformal
class. They are **not** the infimum `A_inf(g)`. They are well above the 1.0–1.2 · 2π that the
edge-length searches in §4.4–4.5 reach. No hyperelliptic symmetry was imposed. No counterexample
was found.

**Lean** (`GromovFillingArea/HigherGenusFilling.lean`, PASS, 0 warnings): Euler-characteristic
bookkeeping for cutting the g handles (`eulerChar_cut_handles`). The pants count `2g − 1`.
Riemann–Hurwitz for the hyperelliptic quotient (`χ = 1`, a disk). The quotient pseudometric of
an isometric involution (`invDist_triangle`) and its boundary lower bound. The handle-neck
dichotomy with an assumed collar inequality (`handle_neck_dichotomy`).

**Negative finding.** The hyperelliptic involution acts on `∂M` as the half-turn. So the quotient
disk fills a circle of length π, not 2π. Lifting the genus-0 bound gives only `Area(M) ≥ π`
(`hyperelliptic_lift_area`, `hyperelliptic_lift_short`). The quotient argument alone does not
prove 2π for hyperelliptic fillings. The pinching branch of the dichotomy is not formalized.

## Appendix: reproducing

```bash
lake build                                                   # full library (74 targets)
python3 scripts/verify_and_log.py GromovFillingArea GromovFillingArea.lean claude-app
.venv/bin/python3 scripts/overnight_systolic_discovery.py --workers 7 --linf-timeout 420
.venv/bin/python3 scripts/intense_two_hour_discovery.py --workers 8 --genus-restarts 8 \
    --genus-stage-budget 2100 --restore-timeout 300 --confirm-timeout 600 \
    --linf-restarts 6 --linf-timeout 900 --out benchmarks/intense_four_hour_discovery.json
.venv/bin/python3 scripts/midpoint_subdivision_sprint.py --workers 7 --trajectories 3 \
    --linf-restarts 2 --cert-slots 2
caffeinate -i .venv/bin/python3 scripts/marathon_24h_systolic_engine.py  # resumable
```

Data: `benchmarks/results.jsonl` (verification telemetry),
`benchmarks/linf_multi_point.json`, `benchmarks/extremal_bound_discovery.json`,
`benchmarks/counterexample_hunt_g2_g3.json`, `benchmarks/overnight_systolic_discovery.json`
`benchmarks/intense_{two,four}_hour_discovery.json`,
`benchmarks/midpoint_subdivision_sprint.json` and
`benchmarks/marathon_24h_{discovery.jsonl,summary.json}`.

---

## Teichmüller genus 0–7 scaffold (`TeichmullerGenusInduction`, 2026-12-11)

**Status: genus 0 proved; genus 1–7 conditional. This does not prove the conjecture for g ≥ 1.**

- `gromov_filling_genus_0`: the sharp `2π` bound for conformal metrics on the round hemisphere with
  the standard boundary parametrization. It is `PuCrofton`'s theorem, and it is unconditional.
- Proved lemmas: pants combinatorics (`2g−1` pants, `3g−2` cuffs, `dim T_{g,1} = 6g−4`), collar lemma
  bounds `0 < collarArea ℓ ≤ 4`, `collarModulus ℓ > 0`, thick–thin dichotomy, and the extremal-length
  inequality `arcMass² ≤ area · energy` (Cauchy–Schwarz) for `TeichmullerFilling g X`.
- `gromov_filling_genus_1` … `gromov_filling_genus_7` assume `DMReducible`. A `DMReducible` filling
  is either Pu-calibrated (its arc family has extremal-length constant `≤ π/2`), or it reduces by a
  lossless cut-and-cap to lower genus. The proof is structural induction. Both the calibration and
  the surgery are **hypotheses**. The calibration is the open content for `g ≥ 2`, and the genus-1
  case of BCIK is not formalized.
- Numerics: `scripts/teichmuller_genus_0_to_7.py` → `benchmarks/teichmuller_g0_to_g7.json` covers
  exact FN and collar data and DM sweeps for `g = 0..7`. Explicit hemisphere-plus-pinched-handle fillings
  give `A_inf(g) ≤ 2π(1 + 2·10⁻⁵)`, and the surplus goes to `0` as the cuffs pinch. These are **upper** bounds.
  `A_inf(g) ≥ 2π` is not, and cannot be, verified by finite sampling.

## Jenkins–Strebel cylinder decompositions (`JenkinsStrebelFilling`, 2026-12-11)

**Lean (`GromovFillingArea/JenkinsStrebelFilling.lean`, PASS, 0 sorry/axiom/warnings).**
`JenkinsStrebel.Decomposition M μ ι`: finitely many disjoint flat cylinders, each the
measure-preserving image of `(0,L_j)×(0,h_j)`, with a null critical graph. Proved:
`rect_area_ge` (Fubini + Cauchy–Schwarz on one cylinder: trajectory length `≥ ℓ` ⇒
`Area_ρ ≥ ℓ²h/L`), `rect_area_eq_iff` (equality ⇔ `ρ = ℓ/L` a.e.), `area_eq`
(`Area_{|q|} = ∑ L_j h_j`), `extremal_area` (`(∑ ℓ_j h_j)² ≤ Area_ρ · ∑ L_j h_j`),
`conformal_comparison` (normalisation `ℓ_j = L_j` ⇒ `Area_{|q|} ≤ Area_ρ`) and
`area_ge_hemisphere` (plus `Area_{|q|} ≥ 2π` ⇒ `PuCrofton.conformalArea 1 ≤ Area_ρ`).
`rectDecomposition` shows the structure is non-vacuous.

**Not a proof of the conjecture.** The normalisation "every horizontal trajectory of `C_j` has
`ρ`-length `≥ L_j`" is a hypothesis; it does not follow from `d_ρ ≥ d_{S¹}` on the boundary.
The round hemisphere is `ρ²|q|` for `q = -(dz/z)²` (Mercator, `ρ = sech y`), and its
trajectories have length `2π sech y < 2π` (`mercator_trajectory_short`), so the extremal case
lies outside the hypotheses. No `|q|` metric is round (flat vs. curvature 1), so no flat
Jenkins–Strebel filling has area exactly `2π`.

**Numerics (`scripts/jenkins_strebel_extremals.py` → `benchmarks/jenkins_strebel_extremals.json`).**
(A) Single-cylinder fillings `S¹_{2π}×[0,h]` glued onto a one-face ribbon graph: the filling
condition is exactly `4h² ≥ max (θ−D)(2π−θ−D)`, so `E(q) = 2πh*` (grid + Lipschitz bracket).
Best areas found: genus 0: 9.3052 (3-star, matches the exact `2√2π²/3`), genus 1: 9.8687,
genus 2: 9.4619, genus 3: 9.8467, genus 4: 9.8465. All are far above `2π ≈ 6.2832`; genus ≥ 1
uses only vertices of valence ≥ 3, and the search is random-sampled, so it is not exhaustive.
(B) Terraced, pleated multi-cylinder disks (a Dijkstra model, not a certificate): area falls
from 8.554 (2 levels) to 7.032 (16 levels, ratio 1.119), always above `2π`. This fits the
hemisphere being a limit of flat Jenkins–Strebel fillings that is never attained.

## Urysohn width (`UrysohnWidth`, `UrysohnFilling`, `UrysohnStar`, …, 2026-12-12)

**Definitions (`UrysohnWidth`, PASS).** `fibreWidth f = sup_y diam f⁻¹(y)`;
`widthInto X Y = inf` over continuous `f : X → Y`; `urysohnWidth k X = inf` over continuous maps
to finite geometric simplicial complexes `K ⊂ ℝ^N` (Mathlib `Geometry.SimplicialComplex`) whose
faces have `≤ k + 1` vertices. Basic lemmas: `UW_l ≤ UW_k` for `k ≤ l`; expanding maps
(`c·d ≤ d∘φ`) give `c·UW_k(X) ≤ UW_k(X')`, which covers scaling and isometric embeddings (the
naive "monotone under 1-Lipschitz maps" is false, since a space can collapse to a point);
`UW_k ≤ diam`; `UW_0 = diam` for connected spaces.

**Headline theorems (`UrysohnSummary`, PASS).** `filling_width_bounds F` and
`hemisphere_width_spectrum` collect the results below into one statement each.

**Lower bounds for every isometric filling `M` of `S¹_{2π}`** (these use only the isometric
boundary):

| Target | Bound | Module | Sharp? |
| :--- | :--- | :--- | :--- |
| `ℝ`, or anything injecting continuously into `ℝ` (e.g. complexes in `ℝ¹`) | `π` | `UrysohnFilling` | yes: `widthInto Hemi ℝ = π` |
| finite discrete (`UW_0`) | `π` | `UrysohnFilling` | yes: `UW_0(Hemi) = π` |
| any star tree (abstract; concrete `N`-pod `Pod N ⊂ ℝ^N`) | `2π/3` | `UrysohnStar`, `UrysohnStarPod` | yes: `widthInto Hemi (Pod 3) = 2π/3` |
| any **connected-Helly** target (three pairwise-meeting connected sets share a point) | `2π/3` | `UrysohnTree` | yes (tripod) |
| **every finite tree** (straight edges in a real inner product space, `IsTreeSet`) | `2π/3` | `UrysohnTreeWedge`, `UrysohnTreeSet` | yes (tripod) |

* Real Borsuk–Ulam on `S¹` (`exists_antipodal_eq`) gives the `π` bounds.
* The star bound uses a long zero-free arc plus the universal-chord IVT.
* The tree bound (`UrysohnTree`): the images of the three closed thirds of `S¹` are connected
  and pairwise meet, so by Helly they share a point. That point's fibre meets all three thirds,
  and any such three points include a pair at distance `≥ 2π/3`. A circle is not Helly, which
  matches the fact that cycle-graph targets defeat every boundary-only bound.
* Finite trees are Helly (`UrysohnTreeSet`): induction over attaching segments at single points,
  via the wedge lemma (`UrysohnTreeWedge`: Helly survives one-point unions of closed pieces
  with retractions). Helly also holds for `ℝ` and `Pod N`; the circle is not Helly.
* A discrete Borsuk–Ulam on `ℤ/2m` and a coarse version for `ε`-nets (`UrysohnCoarse`) are
  the Menger-side counterparts.

**Hemisphere (`UrysohnHemisphere`, `UrysohnHemisphereComplex`, PASS).** An explicit tripod map,
with boundary meridians at azimuths `π/3, π, 5π/3`, gives `widthInto Hemi (Pod 3) = 2π/3`. Its
realization in a geometric star complex in `ℝ⁴` gives **`UW_1(Hemi) ≤ 2π/3 < π = UW_0(Hemi)`**.
`UrysohnTreeComplex` (PASS) defines `treeWidth k X`, the Urysohn width over connected-Helly
(tree) complexes, so `UW_k ≤ treeWidth k`. It proves `treeWidth k M ≥ 2π/3` for every filling
and the sharp value **`treeWidth 1 Hemi = 2π/3`**; the star complex is Helly because it injects
into `Pod 3`.
`UrysohnPodClassification` (PASS) proves `widthInto Hemi (Pod 2) = π` and
`widthInto Hemi (Pod N) = 2π/3` for all `N ≥ 3`. `UrysohnTree.not_connectedHelly_circle` (PASS)
shows the circle is not Helly.

**Topology enters: covering maps (`UrysohnCover`, `UrysohnHemisphereCircle`, PASS).** For
simply connected, locally path-connected fillings, every map `f : M → Y` lifts through a
surjective covering `E → Y` (Mathlib `IsCoveringMap.existsUnique_continuousMap_lifts`), and
lifting only shrinks fibres. Hence:
* `fibreWidth f ≥ 2π/3` when `E` is connected-Helly;
* `fibreWidth f ≥ π` when `E` injects into `ℝ`.

The hemisphere is simply connected and locally path-connected (transported from the disk), so
**`widthInto Hemi S¹ = π`**. This is a width bound for a target with a cycle, which no
boundary-only argument can give. For a finite graph `Y`, the universal-cover tree plus the
Helly property of trees would give the full `UW_1(D) ≥ 2π/3` for disk fillings (open item 2).

**Area link.**
* `DiscreteCoarea` (PASS) proves the finite layer-cake/coarea identity, the discrete Eilenberg
  inequality, and the graph coarea formula `Σ_e (Δφ)⁺ = Σ_t outCut{φ ≤ t}`, which links level
  sets to `MengerEdgeDisjoint.outCut`. It also proves `k·(b − a) ≤ Σ_e (Δφ)⁺` when every
  separating cut has `≥ k` edges.
* `UrysohnCoarea` (PASS) proves that a connected set has `μH[1] ≥` the distance between any two
  of its points, and the width-based bound `∫ ℓ ≤ C·μH[2]`. **Hypotheses:** the continuous coarea
  inequality (not in Mathlib) and connected fibre pieces. Both are assumptions, exactly as in
  `SliceCoareaBound`.

**Open (not proved).**
1. ~~Helly for finite trees~~: done for straight-edge tree sets (`UrysohnTreeSet`). Infinite
   trees (universal covers of graphs) remain open.
2. A genuine `UW_1(M) ≥ c` over all 1-complexes. Boundary-only arguments cannot give this,
   because a cycle-graph target has small boundary fibres; the filling topology must enter.
   For **simply connected** fillings, `UrysohnCover` reduces this to two missing facts: that
   the universal cover of a finite graph is a tree, and Helly for that (infinite) tree. Together they
   would give `UW_1(D) ≥ 2π/3`, hence `UW_1(Hemi) = 2π/3`. Neither fact is in Mathlib.
3. Turning width into area. Width–volume inequalities (Gromov; Guth;
   Liokumovich–Lishak–Nabutovsky–Rotman) give `UW_1 ≤ C·√area` for surfaces. Combined with
   (2), they yield only `area ≥ (c/C)²`; this is not expected to approach `2π` and is not
   pursued here.

**Numerics (`scripts/urysohn_width_numerics.py` → `benchmarks/urysohn_width.json`).**
Round hemisphere, great-circle metric; fibres estimated by binning map values. The run below
uses bin `0.004`, 30 000 interior and 1 440 boundary samples, under `memguard` (3 GB).

| Map | Estimated width | Exact / Lean |
| :--- | :---: | :--- |
| polar angle `H → ℝ` | `3.1416` | `= π` (`widthInto Hemi ℝ = π`) |
| distance to a boundary point | `3.1416` | `≥ π` (Lean) |
| `N`-pod, `N = 3` (tripod) | `2.1008` (bin `0.01`: `2.1124`) | `= 2π/3 ≈ 2.0944` (Lean) |
| `N`-pod, `N = 5, 7` | `2.518`, `2.700` | `2π⌊N/2⌋/N` (meridian endpoints) |
| `N`-pod, `N` even | `3.1416` | opposite meridians are antipodal |
| PL coarea of the polar angle (6 180-vertex mesh) | `∫ length = 6.2801` vs PL area `6.2816` | coarea = area exactly for `|∇f| = 1` |
| integer graph coarea identity (`DiscreteCoarea`) | `18066 = 18066` | proved |

The binned estimates overshoot the true fibre width by `O(bin)` and converge to `2π/3`.
The `N`-pod rows use the symmetric `N`-sector map, which is worse than the tripod for
`N ≠ 3`. Lean shows `widthInto Hemi (Pod N) = 2π/3` for every `N ≥ 3`, by using only three of
the legs (`UrysohnPodClassification`). No numerics were run on the `benchmarks/` discrete
fillings: their meshes are regenerated from seeds and not stored, so this is left open.

## Cyclic symmetry reduction, genus 0–10 (`CyclicSymmetricFilling`, 2026-12-12)

**Question.** Can Lie-group or finite symmetry (hyperelliptic, Hurwitz-type, `PSL(2,ℝ)`
uniformization) prove `FillingArea ≥ 2π` genus by genus?

**Answer: not by itself.**
- Invariant metrics under `PSL(2,ℝ)` are closed hyperbolic surfaces, not isometric fillings.
- A finite isometry group acting on a filling reduces to a quotient orbifold.
- A `ℤ/n` action that rotates the boundary has a quotient whose boundary has length `2π/n`.
  Lifting the genus-0 bound then gives only `Area ≥ 2π/n`. This lift *assumes* the genus-0
  bound for disks with cone points, which is not known.

**Lean (verified, 0 sorry, 0 warnings):** `riemannHurwitz_cyclic`, `iterate_boundary`,
`orbit_boundary_lower`, `cyclic_lift_area`, `cyclic_lift_short` (`2π/n < 2π` for `n ≥ 2`),
and `cyclic_two_eq_pi`, which recovers the hyperelliptic `π` bound.

**Numerics** (`scripts/cyclic_symmetric_fillings.py`, `benchmarks/cyclic_symmetric_fillings.json`):
- The script enumerates every Riemann–Hurwitz-admissible, realizable `ℤ/n` signature that
  acts freely on the boundary.
- Counts for `g = 1..10`: 4, 8, 14, 20, 19, 33, 37, 36, 52, 64 signatures.
- The largest order is exactly `n = 4g + 2` in every genus 1–10, the Wiman bound, with
  quotient a disk with cone points `(2, 2g+1)`.
- The best symmetric lift bound in every genus is `π = 2π · ½`, from `n = 2`.

Symmetry therefore shrinks the search space for candidate minimizers. A lower bound still has
to come from a factor-`n` sharper inequality on the quotient orbifold, and that remains open.

## Chen–Li–Zhong route for Riemannian-parametrized fillings (2026-12-12)

Goal: `μH[2] ≥ 56ζ(3)/π²` (Riemannian `14ζ(3)/π`), by discharging the `jacobian` and `coverage`
fields of `FourierJordanData`. Plan and status: `plans/clz_unconditional_route.md`.

**Proved (no extra hypotheses).** The `jacobian` side, for any Lipschitz parametrization with a
measurable metric frame:

| Module | Content |
|---|---|
| `FourierJacobianPointwise`, `OddEnergyHalf`, `FourierGradientEnergy` | pointwise algebra `Σⱼ\|J₂Gⱼ\| ≤ ½Σ(‖pₖ‖²+‖qₖ‖²)`; odd modes carry ≤ half the Parseval energy |
| `ParamAeDifferentiable`, `FourierCoeffLineDeriv`, `FourierCoeffLipschitz` | Rademacher on `E×ℝ` + Fubini; line derivative of Fourier coefficients (differentiation under the integral) |
| `FourierGradientJacobian`, `FourierFrameJacobian` | a.e. `Σⱼ\|J₂Gⱼ\| ≤ 1` (Euclidean) and in a frame `S x` (Riemannian) |
| `FourierJacobianIntegral` | `Σⱼ ∫_D \|J₂Gⱼ\| ≤ ∫_D ρ` for `ρ ≥ 1/\|det S\|` |

**Assumed (fields of the classes).** `RiemannianParamFilling.area_formula`
(`(4/π)∫_dom dens ≤ μH[2](M)`, Kirchheim; true for compact Riemannian surfaces) and
`RiemannianCLZFilling.coverage` (Lemma 3.4, degree + multiplicity area formula). The metric
description (`dens_spec`, `grad_le`) is also part of the class.

**Result.** `RiemannianCLZFilling.hausdorff_bound`: `56ζ(3)/π² ≤ μH[2](M) ` (≈ 6.82 vs. the
unconditional `2π²/3 ≈ 6.58`), conditional on the two fields above.

**Negative finding.** Numerics (`scripts/clz_norm_fourier_test.py`,
`benchmarks/clz_norm_fourier_test.json`) show the odd-mode Jacobian estimate is exact for the
Euclidean norm but exceeds the bound by 0.5–6% for ℓᵖ/ℓ^∞ norms, so the route does not extend
to general `LipschitzParamFilling`.

**Not done.** Proving `coverage` (needs a multiplicity area formula and winding/degree theory;
Mathlib has only `addHaar_image_le_lintegral_abs_det_fderiv`) and `area_formula`.

## Bing metrization layers and disjoint packing (`BingMetrizationBound`, 2026-12-12)

Verified (`[PASS]`, 0 warnings, no `sorry`/`axiom`):

* `IsDiscreteLayer B ε` (pairwise `ε`-separated layer, `ε > 0`) and
  `IsDiscreteLayer.pairwise_disjoint`.
* Stars `star x G = St(x, G)`, `mem_star_comm`, and `StarRefines`.
* The Frink/Bing chain pseudometric `chainDist G` of a sequence of covers: infimum over
  finite chains of step weights, a step `x → y` costing `2⁻ⁿ` when `y ∈ St(x, G n)`.
  Proved: `chainDist_comm`, `chainDist_triangle`, `chainDist_self` (when each `G n`
  covers), the dyadic bound `chainDist_le_of_mem_star`, and the structure
  `toPseudoMetric`.
* Disjoint layer packing `sum_measure_le_of_disjoint` and the boundary packing bound
  `card_mul_le_measure`: if the boundary maps into the filling with no shortcuts and
  `N` boundary points are pairwise `2r`-separated, the interior `r`-balls are disjoint,
  so `N · c ≤ Area(M)` whenever each ball has area `≥ c`.

Limit: this reduces area lower bounds to lower bounds on the area of interior balls,
which is the hard part of the conjecture; it does not by itself give `2π`.

## Loewner torus and 4-point branched covers (`LoewnerTorusBound`, `BranchedTorusFilling`, 2026-12-12)

**Lattices (fully proved).** A lattice `ℤv₁ + ℤv₂` is encoded by its Gram form
`Q(m,n) = A m² + 2B mn + C n²`.
- `exists_gauss_reduced`: Lagrange–Gauss reduction. A shortest vector exists (finite-box
  argument), it is primitive, Bézout extends it to a unimodular basis, and rounding gives
  `Q(p) ≤ Q(q)`, `|⟪p,q⟫| ≤ Q(p)/2`.
- `hermite_two`: `AC − B² ≥ (3/4) s⁴` (γ₂ = 2/√3).
- `loewner_flat_torus`: `Area(ℝ²/Λ) ≥ (√3/2) sys₁²`; `hexagonal_systole`/`hexagonal_area`
  give equality.

**Conformal averaging (fully proved).** `conformal_loewner`: a metric `f² g₀` on a flat torus
whose loops parallel to a shortest vector have length `≥ L` has area `≥ (√3/2) L²`.
`rectangular_loewner`: on a rectangular torus, loop families of lengths `≥ L₁, L₂` force
`Area ≥ L₁ L₂`. Cauchy–Schwarz and Fubini on `[0,1]²` are proved as well.

**Filling geometry.** `dist_opposite_arcs` / `filling_dist_opposite_arcs` (proved): with
branch points `0, π/2, π, 3π/2`, the arcs `[π/2, π]` and `[3π/2, 2π]` are `≥ π/2` apart in
any isometric filling. The branched-cover construction (doubling, the double cover over four
boundary points, uniformization, loop topology) is **not** formalized. It enters as the
fields of `BranchedTorusModel` / `RectBranchedTorusModel`, with lifted area `4·Area(M)`
(not `2·Area(M)`). Conditional results:
- hexagonal: `Area(M) ≥ √3π²/8 ≈ 2.137`;
- rectangular: `Area(M) ≥ π²/4 ≈ 2.467`. The torus is rectangular because the boundary
  circle is the fixed set of the doubling reflection.

Disk fillings already satisfy `2π` (Gromov via Pu), and genus 1 by this route is
Bangert–Croke–Ivanov–Katz (2005). So these bounds are infrastructure, not new results.

**Numerics** (`scripts/loewner_systolic_attack.py`, `benchmarks/loewner_systolic_results.json`).
The bound `4A ≥ max(L₁²ρ, L₂²/ρ)` is computed with `L₁ = 2min(a₁,a₃)`, `L₂ = 2min(a₂,a₄)`
and `ρ = K(1−λ)/K(λ)`, where `λ` is the cross-ratio of the branch points' conformal positions.
- Hemisphere, best quadruple: `3.962`, at arcs `(152.6°, 27.4°, 152.6°, 27.4°)`.
- Searching boundary correspondences to weaken the bound (3 Fourier modes, local search)
  never went below the identity's `3.957` on the grid. This is a conjecture that the
  method is limited to about 3.96, not a proof.
- The method saturates far below `2π`: averaging 4-point branched tori alone cannot reach
  the conjecture.
- Not done: genus ≥ 1 Albanese/Jacobian bounds and cyclic ℤ/k covers. The ℤ/k covers
  have genus > 1, where Loewner's inequality does not apply.

## Ivanov disk route: sharp `2π` for disk models from shortest-path fans (2026-12-22)

`IvanovGeodesicFan.two_pi_le_area_of_geodesics` (headline (4) since 2026-12-25, standard axioms
only): for a metric `‖A(z)·‖` on the unit disk with invertible frame, positive a.e., Lipschitz
functions `f n i` with circle-distance boundary values, and a.e. a `GeodesicFan` (paths from the
point to `n` equally spaced boundary points, with unit initial velocity, along which `f n i`
drops at unit speed, with dual norm `≤ 1`), the area `∫ det A · (1 - r) ≥ 2π`. The paths may run
along the boundary circle. Only paths with different initial velocities have to be disjoint, and
`disjoint_of_rate` proves this where the `f n i` are differentiable and change at most at unit
rate along every path, as distance functions do. The former analytic hypothesis `hgrad` is
derived from the fan (`hgrad_of_fan`).

The round hemisphere meets all of these hypotheses, with area exactly `2π`
(`IvanovHemisphere.two_pi_attained`, 2026-12-25, standard axioms only), so they are consistent
and the bound is attained. In the stereographic chart the frame is `2/(1 + |z|²) · id`, the
`f n i` are great-circle distances (`distTo_eq_dist` identifies them with the metric of
`Hemisphere.Hemi`), and the paths are great-circle arcs (`hemisphere_fan`).

The initial velocities of the paths need not be assumed. Where the metric is continuous and
`f n i` is differentiable with dual norm `≤ 1`, a Lipschitz path of speed at most one along which
`f n i` drops at unit rate has a right derivative at its start, of length one
(`exists_velocity_of_continuousAt`). `fan_of_speed` builds the fan from paths without velocities
or disjointness.

The dual-norm condition need not be assumed either. It holds where the metric is continuous and
`f n i` is differentiable, if `f n i` changes along short segments at most by their length
(`dual_of_continuousAt`). `fan_of_shortest` puts these together: it builds the fan at a point from
shortest paths to the boundary points and functions that change along every Lipschitz curve at
most by its length, as distance functions do.

The distance functions and their boundary values need not be assumed either.
`IvanovDiskDistance` (2026-12-25, standard axioms only) defines the distance `diskDist A` of a
metric that is continuous on the closed disk, as the infimum of the lengths of Lipschitz curves.
It changes along every curve at most by the length of the curve (`IsCurve.abs_diskDist_sub_le`).
If the boundary circle has speed at most one and antipodal boundary points are at least `π` apart,
then any two boundary points are as far apart as on the circle (`diskDist_circle`). This gives
`two_pi_le_area_of_shortest_paths`: the area of such a metric is at least `2π`, if every point of
the open disk is joined to every boundary point by a shortest path in the closed disk.

Shortest paths exist for every such metric (`IvanovShortestPaths.exists_shortest_path`, 2026-12-25,
standard axioms only). Curves whose lengths tend to the distance, parametrised by length, have a
pointwise limit, and the limit has speed at most one. So the bound needs no assumption on paths.
`IvanovShortestPaths.two_pi_le_area`: **a metric that is continuous on the closed unit disk, with
boundary speed at most one and antipodal boundary points at least `π` apart, has area at least
`2π`.** The metric need not be conformal to the round one, and no uniformization is used. The
round hemisphere meets the hypotheses, with equality (checked in a scratch file, not in the
library).

The bound also holds in the form of the conjecture, for the Hausdorff measure
(`IvanovDiskHausdorff` and `IvanovDiskBoundary`, 2026-12-25, standard axioms only). **Let `M` be an
isometric filling of the circle with a chart by the closed unit disk in which the distance is, to
first order, a continuous metric. If the chart maps the unit circle bijectively onto the boundary
circle of `M`, then `8 ≤ μH[2](M)`** (`IvanovDiskBoundary.eight_le_muH_of_isometricFilling`). The
closed unit disk with the distance `diskDist A` is such a filling, if its boundary is isometric to
the circle (`DiskSpace.filling`, `DiskSpace.eight_le_muH`, `eight_le_muH_of_diskSpace`), and so is
the round hemisphere (`hemi_isDiskChart`).

This takes two more steps. First, `(4/π) ∫ |det A| ≤ μH[2]` (`lintegral_det_le_muH`): on small
pieces the inverse of the chart, followed by `A(z)`, is `(1 + ε)`-Lipschitz. Second, the chart is
changed so that it runs along the boundary by arc length. The angle `τ(s)` of the boundary point at
arc length `s` is a `C¹` function whose derivative has no zeros (`hasDerivAt_angle`), and a twist
`w ↦ w e^{i k(w)}` of the disk maps `e^{is}` to `e^{iτ(s)}`. The frame `A` need not be positive,
because rotations and a reflection make it positive without changing lengths
(`exists_positive_frame`).

This is a known theorem: Gromov derived it from Pu's inequality, and the proof here follows Ivanov.
So it is formal infrastructure, not a new result. The metric is given in the chart by a frame,
`|u| = ‖A(w) u‖`, for example the positive square root of the metric tensor, and it has to be
continuous up to the boundary. That every smooth Riemannian disk has such a chart is standard, but
not in Lean. Fillings of higher genus are not covered. Headline (4) is still the version with the
fans as a hypothesis; the new theorems are in the audited list of milestones in
`verify/Headline.lean`.

The first version of headline (4), `IvanovAreaFromPaths.two_pi_le_area_of_paths`, is still in the
library. It asks for the unit-speed drop only near the point, but its `ShortestFan` needs fully
disjoint arcs inside the open disk. Shortest paths can violate that, for example on a spherical
cap larger than a hemisphere (paper argument in `plans/ivanov_disk_route.md`).
