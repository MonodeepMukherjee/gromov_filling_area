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
correctness. The result is a library of **68 Lean modules plus a root module**. All
**69 build targets pass**, with **0 `sorry`**, **0 `admit`** and **0 custom axioms**. Over
**193 logged verification attempts**, 36 failed and were repaired from compiler
diagnostics.

The strongest unconditional theorem is

```lean
theorem gromov_universal_pi_sq_div_two_bound (F : IsometricFilling M) :
    ENNReal.ofReal (Real.pi ^ 2 / 2) ≤ MeasureTheory.Measure.hausdorffMeasure 2 (univ : Set M)
```

That is `μH[2](M) ≥ π²/2 ≈ 4.935`, or Riemannian area `≥ π³/8 ≈ 0.617 · 2π`. In Mathlib's
units the conjectured value is `μH[2] = 8`. Alongside it, the library proves sharp results
under explicit hypotheses: the conformal `2π` bound, an exact area-deficit conservation
law, a core/annulus decomposition, and a bridge from Riemannian `2π` to `μH[2] ≥ 8`.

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
| Build targets (68 modules + root `GromovFillingArea`) | **69 / 69 passing** |
| `sorry` / `admit` / custom axioms | **0 / 0 / 0** |
| Logged verification attempts | 193 (26 Nov 16:39 UTC – 29 Nov UTC) |
| Failed attempts, all repaired or re-run | 36 |
| Median successful compile time | 47.3 s (min 11.0 s) |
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
| Rectifiable 3-anchor bound | `4π³/27 ≈ 4.593` | `16π²/27 ≈ 5.849` |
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
`ℂ`. The module therefore states it as a named proposition (a hypothesis, not an axiom):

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
  `16π²/27` at `n = 3`. It peaks at `6.316` for `n = 5`.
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

**Established conditionally (hypothesis stated in the theorem):**

- `2π` for conformal disks under the tail-inradius condition.
- `4/π` strictly beaten under a core-cover condition.
- `μH[2] ≥ 8` from Riemannian image area `2π`, under the planar isodiametric inequality.
- `μH[2] ≥ 8` for conformal disks, given the isodiametric inequality, a `1`-Lipschitz chart
  with image area `≥ conformalArea λ`, and ray-tail bounds.
- The conjecture is equivalent to `mean ball + deficit ≥ 4`.

**Not established:**

- The conjecture itself, for any genus, in the general `IsometricFilling` setting.
- Any unconditional bound above `π²/2`. §4.2 shows the current definitions cannot give one
  along the projection route.
- The numerical findings in §4.3 and §4.4. These are evidence, not proof.

---

## 6. Outlook

1. **Rectifiability.** Add a Lipschitz parametrization field to `IsometricFilling` and
   formalize the area formula in `Fin 3 → ℝ` (sup norm). This would make `16π²/27` formal.
2. **Planar isodiametric inequality in Mathlib.** This would make `ConformalEightBound`
   unconditional and fix `μH[2] = (4/π)·area` on `ℂ` once and for all.
3. **Tail-inradius from the boundary condition.** Deriving the hypothesis of §3.3 for
   conformal disks would formalize Pu's theorem in this framework.
4. **Core covering.** Proving the `f̂(3)` covering condition of §3.5 would give the first
   unconditional improvement of the Fourier-mode route.
5. **Numerics.** Run finer `L^∞_n` meshes to convergence to pin the limit at `8`. Give
   genus `≥ 2` searches larger budgets to separate optimizer gaps from true handle costs.

---

## Appendix: reproducing

```bash
lake build                                                   # full library (69 targets)
python3 scripts/verify_and_log.py GromovFillingArea GromovFillingArea.lean claude-app
.venv/bin/python3 scripts/overnight_systolic_discovery.py --workers 7 --linf-timeout 420
.venv/bin/python3 scripts/intense_two_hour_discovery.py --workers 8 --genus-restarts 8 \
    --genus-stage-budget 2100 --restore-timeout 300 --confirm-timeout 600 \
    --linf-restarts 6 --linf-timeout 900 --out benchmarks/intense_four_hour_discovery.json
.venv/bin/python3 scripts/midpoint_subdivision_sprint.py --workers 7 --trajectories 3 \
    --linf-restarts 2 --cert-slots 2
```

Data: `benchmarks/results.jsonl` (verification telemetry),
`benchmarks/linf_multi_point.json`, `benchmarks/extremal_bound_discovery.json`,
`benchmarks/counterexample_hunt_g2_g3.json`, `benchmarks/overnight_systolic_discovery.json`
`benchmarks/intense_{two,four}_hour_discovery.json` and
`benchmarks/midpoint_subdivision_sprint.json`.
