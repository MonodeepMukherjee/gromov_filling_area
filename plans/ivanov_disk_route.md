# Route F: the disk case `2π ≤ Area` via distance-function 1-forms (Ivanov)

Status (2026-12-25): done. `8 ≤ μH[2]` is proved in Lean for every isometric filling by a disk with a
metric that is continuous up to the boundary (`IvanovDiskBoundary.eight_le_muH_of_isometricFilling`);
see the last entries of the log below. Listed as route F in `breakthrough_routes_2026-12.md`.

Status (2026-12-13): PDF checked in full (see "PDF check" below); step 8 done in Lean.

## Where the repo stands
- `BrouwerDiskFilling`: for a filling homeomorphic to the closed disk, the no-retraction
  property is proved, and gives `disk_filling_area_ge_four_div_pi` and
  `disk_filling_area_ge_pi_sq_div_two`. These are below the sharp `2π`.
- `CLZUnconditional`: `14ζ(3)/π` (Riemannian) for all genera.
- `TannakianBarrier`: holonomy and Chern–Weil flux cannot give `2π` without assuming it.
- `scripts/clz_gap_hemisphere.py`: on the hemisphere, the CLZ coverage step is tight and all of
  the `1 - 14ζ(3)/(2π²) ≈ 14.7%` loss is in the pointwise frame step, concentrated near the
  boundary (`docs/figures/clz_gap_hemisphere.png`). A sharp disk argument therefore has to
  replace the frame inequality, not the coverage step.

## Idea
For boundary points `p(θ)`, the functions `f_θ = d(·, p(θ))` are 1-Lipschitz, so the 1-forms
`df_θ` have norm at most 1 a.e. Pairing them, `|df_a ∧ df_b| ≤ 1` pointwise. Stokes on the disk
then turns integrals of `df_a ∧ df_b` into boundary terms that only depend on the boundary
distances `|a - b|`. Ivanov's proof for 2-disks chooses the pairing measure using the cyclic
order of the boundary, so that the averaged pointwise inequality is sharp on the hemisphere.

## Milestones (each a separate, small module)
1. Read the source (Ivanov, "On two-dimensional minimal fillings", St. Petersburg Math. J. 13
   (2002); and his Finsler-disk paper) and write the exact statement chain here before
   writing any Lean. Do not trust the sketch above for constants.
2. Pointwise: `|det(u, v)| ≤ ‖u‖ ‖v‖` for covectors of 1-Lipschitz functions, a.e., on a
   Lipschitz-parametrized disk (reuse the `ApproxFDerivGeneral` Jacobian machinery).
3. Boundary term: `∫_M df_a ∧ df_b` in terms of boundary data, via the area formula plus a
   degree argument (reuse `FourierCoverage*`, `BoundaryWinding`).
4. The averaging measure over pairs `(a, b)` and the identity that makes it sharp.
5. Assemble `2π ≤ Area` for `IsometricFilling` homeomorphic to the closed disk.

Milestone 1 is the gate: if the chain needs smoothness the repo cannot supply, record that
here first.

## Milestone 1: statement chain (done 2026-12-13)
Source: S. Ivanov, "Filling minimality of Finslerian 2-discs", arXiv:0910.2257, Proc. Steklov
273 (2011) 176-190. Read verbatim from the arXiv HTML through Remark 3.5. Sections 3.6-5 come
from a summary and are marked [S]; check them against the PDF before using them in Lean.
The 2002 paper (St. Petersburg Math. J. 13, 17-25) proves Thm 1 only for a convex boundary,
and the 2011 paper calls its Finsler part "too sketchy", so the 2011 paper is the reference.

Setting: metric φ on D. Area is Holmes-Thompson, `(1/π)∫|B*_x|`; for a Riemannian φ this is
the ordinary area. φ is C² off 0 and strictly convex (for the Legendre map). φ0 has
*minimal geodesics*: every geodesic is a shortest path. No convex boundary or no-conjugate-point
hypothesis is needed.

1. Def 2.4: f is forward 1-Lipschitz if `f y - f x ≤ d(x,y)`. Then `φ*(d_x f) ≤ 1` a.e.
   (Rademacher). Example: `d(p,·)`.
2. Lemma 2.2 (needs minimal geodesics and Jordan): at an interior x, the direction to each
   y ≠ x is unique.
3. Lemma 2.3: those directions to boundary points p₁,p₂,p₃ have the same cyclic order as the
   pᵢ on ∂D.
4. Lemma 2.6 / Cor 2.7: `d_x d(p,·) = L(direction x→p)`, with L the Legendre map.
5. Def 3.1: `f = (f₁..fₙ)` is cyclic if every `d_x fᵢ ∈ B*_x` and the differentials are
   positively cyclically ordered. Ex 3.2: `fᵢ = d(pᵢ,·)` for cyclically ordered pᵢ.
6. Def 3.3: `I(f) = (1/2π)∫_D Σᵢ dfᵢ ∧ dfᵢ₊₁`, indices mod n.
7. Lemma 3.4 + Remark 3.5 (Stokes): `I(f) = (1/2π)∫_∂D Σ fᵢ dfᵢ₊₁` depends only on `f|∂D`.
8. [checked, see PDF check] Prop 3.7, pointwise: `Σ ξᵢ∧ξᵢ₊₁ = 2·area(polygon ξ₁..ξₙ) ≤ 2|B*|` for cyclic ξᵢ in
   B*. Integrated, this gives `I(f) ≤ vol_ht`. For a Riemannian metric `|B*| = π`, so the
   pointwise bound is `Σ det(ξᵢ,ξᵢ₊₁) ≤ 2π`, the area of an inscribed polygon. This is the
   sharp step that replaces CLZ's lossy frame inequality.
9. [CORRECTED below] Prop 3.8: if φ0 has minimal geodesics, equally spaced boundary points give
   `I(f) ≥ vol_ht(φ0) - ε`, with an O(1/n) error (Sec 4 states `2π(1-2/n)` for the Pu
   case; constant unverified).
10. [checked] Sec 5, any filling φ with boundary distances ≥ those of φ0 (φ0 = hemisphere):
    `f_p(x) = sup_q (d_φ0(p,q) - d_φ(x,q))` is forward 1-Lipschitz for φ, and on ∂D
    `f_p = d_φ0(p,·)` (Lemma 5.1). Lemmas 5.3-5.5 say `(f_{p_i})` is cyclic for φ; this is
    a combinatorial fact about six points on a circle. Then
    `vol(φ) ≥ I_φ(f) = I_φ0(f0) ≥ vol(φ0) - ε`.
    With φ0 = hemisphere: every disk filling has area ≥ 2π.

## Map to repo modules
| Step | Repo | Status |
|---|---|---|
| 1 a.e. differentiability, `‖df‖ ≤ 1` | Mathlib Rademacher (`LipschitzWith.ae_differentiableAt`), `ApproxFDerivGeneral` | partial: needs a Lipschitz chart of the filling |
| 2-4 geodesic directions, Legendre map | none | MISSING; only needed for φ0 = hemisphere (explicit, can be computed directly) |
| 5, 10 cyclicity of `f_p` for an arbitrary filling | none | MISSING; the hard combinatorial core (Lemmas 5.3-5.5) |
| 6-7 Stokes for Lipschitz maps on the disk | `FourierCoverage*` (area formula), `BoundaryWinding` (degree) | partial: `∫ dfᵢ∧dfᵢ₊₁` = signed area of `(fᵢ,fᵢ₊₁)` = winding integral; degree route as in milestone 3 |
| 8 inscribed polygon ≤ 2π | `IvanovPolygonBound.sum_det_cyclic_le_two_pi` | DONE 2026-12-13 (norm ≤ 1 covectors) |
| 9 hemisphere computation | `scripts/clz_gap_hemisphere.py` (numerics only) | MISSING in Lean; explicit trigonometry |
| 10 regularity | repo fillings are `IsometricFilling` (metric spaces) | GAP: Ivanov needs a C² strictly convex Finsler φ. For a merely metric filling, we need a Lipschitz disk parametrization and the HT area = Hausdorff area comparison. `disk_filling_area_ge_pi_sq_div_two` faces the same issue. |

## Feasibility verdict
- The chain is sound and sharp (2π) for Riemannian or Finsler C² disks, with no
  minimal-geodesics hypothesis on the competitor (step 10). It is FEASIBLE in Lean in pieces.
- Easy: milestone 2 = step 8 (the inscribed polygon area ≤ 2π for cyclically ordered unit
  covectors), and the identity `∫ dfᵢ∧dfᵢ₊₁` = boundary term via degree (milestone 3).
- Hard: (a) cyclicity of the `f_p`, a 6-point combinatorial lemma plus the a.e.
  differential of a sup (Lemma 5.3); (b) the regularity bridge from `IsometricFilling` to a
  Lipschitz-parametrized disk where Rademacher and the area formula apply.
- Milestone 2 below should be restated as step 8, not as `|det(u,v)| ≤ ‖u‖‖v‖`; that bound
  only gives π per pair and is not sharp. Before any Lean, read §3.6-5 of the PDF to confirm
  the [S] items.


## PDF check (2026-12-13, full text of arXiv:0910.2257 v-latest, 16 pp.)
All of §2.2-5 read verbatim. Corrections and confirmations to the chain above:

- Step 5 (Def 3.1): the condition is `d_x fᵢ ∈ U*_x` (unit sphere, `φ*(dfᵢ) = 1`), not just
  `B*_x`; cyclicity is the triple condition "for i<j<k with dfᵢ,dfⱼ,dfₖ distinct, the triple
  is positively ordered". Ex 3.2 uses Cor 2.7 + Lemma 2.3.
- Step 8 CONFIRMED, via Lemma 3.6: for cyclic f, `Σ dfᵢ∧dfᵢ₊₁ = 2|conv{dfᵢ}|` pointwise, so
  `I(f) = (1/π)∫|conv{dfᵢ}| ≤ vol_ht`. The proof also handles coincident covectors: after
  removing repeats, either they are distinct and form an inscribed convex polygon, or they
  alternate between two points `w₁,w₂` (n even) and the sum is 0.
  GAP for Lean: `sum_det_cyclic_le_two_pi` assumes a monotone angle lift with total turn
  2π. Still needed: "triple-cyclic unit covectors ⇒ (monotone lift, total 2π) or the
  alternating case (sum = 0)". This is Lemma 3.6's combinatorics; elementary.
- Step 9 CORRECTED: Prop 3.8 uses a countable dense set of boundary points and monotone
  convergence (Levy), with no rate. It needs φ0 to have minimal geodesics.
- Step 10 CONFIRMED: Lemmas 5.1, 5.3, 5.4, 5.5 as summarized; 5.5 has a short algebraic
  proof with `[abc] ∈ {±1}` and the identities (5.3)-(5.7), after a perturbation making all
  six points distinct.

### Major finding: §4 is a shorter route that skips §5 and Prop 3.8
§4 proves directly: if φ is a reversible Finsler metric on D with `L(∂D) = 2π` and every
boundary distance realized by a boundary arc (i.e. D is an isometric filling of the
circle of length 2π), then `vol_ht(D, φ) ≥ 2π`. Proof:
1. pᵢ equally spaced (arcs of length 2π/n), `fᵢ = d_φ(pᵢ, ·)`; f is cyclic by Ex 3.2.
   Ex 3.2 needs only Cor 2.7 and Lemma 2.3, and Lemma 2.3 needs only that the directions
   are unique and distinct (Cor 2.7 gives this at differentiability points) plus disk
   topology. NO minimal-geodesics hypothesis on φ.
2. `f|∂D` is the circle distance, so each `Iᵢ = ∫ dfᵢ∧dfᵢ₊₁` is the area of the rectangle
   traced by `(fᵢ, fᵢ₊₁)` on ∂D: vertices `(0,2π/n), (2π/n,0), (π,π-2π/n), (π-2π/n,π)`,
   area `2·(2π/n)·(π-2π/n)`. Hence `I(f) = 2π(1-2/n)` (CONFIRMED).
3. Prop 3.7: `vol_ht ≥ 2π(1-2/n)`; let n → ∞.
This is exactly the repo's disk target, so the hard combinatorics (Lemmas 5.3-5.5) and the
hemisphere computation (step 9) are NOT needed.

### Revised milestones (route F via §4)
- M2 DONE: `IvanovPolygonBound` (angle-lift form).
- M2b DONE 2026-12-13: `IvanovPolygon.sum_det_cyclic_unit_le_two_pi` (only triples through
  index 0 needed; alternating case included; potential-function proof, no case analysis).
- M3a DONE 2026-12-13: `IvanovBoundary.boundary_term_eq` (rectangle term 2ε(π-ε)) and
  `ivanov_I_eq` (I = 2π(1-2/n)).
- M3b smooth case DONE 2026-12-13: `IvanovBox.integral_jac_congr_boundary` (Lemma 3.4 for
  C² maps on a box). Lipschitz approximation: step A (`LipschitzMollify`, pre-existing) and
  step B DONE 2026-12-13 (`LipschitzMollify.fderiv_moll_apply`: D(φ⋆f)v = φ⋆(Df v)). Step C
  DONE 2026-12-13 (`LipschitzMollify.ae_tendsto_jac_mollk`: the `hae` hypothesis of
  `GreenBox.integral_jac_eq_of_tendsto`). Step D 1D core
  DONE 2026-12-13 (`EdgeLimit.tendsto_edge`: ∫ u_k w_k' → ∫ u w' under uniform convergence,
  uniform Lipschitz). Lift DONE:
  `GreenLipschitz.integral_jac_eq_bdryLip` = Green's theorem on a box for Lipschitz maps
  (M3b on a box complete). Open: box → disk.
- M3b (original): for Lipschitz `F = (fᵢ, fᵢ₊₁)` on the disk, `∫ det dF` = signed area
  of `F(∂D)`; and the rectangle area `2·(2π/n)(π-2π/n)` for the circle-distance loop.
- M4a DONE 2026-12-13: `IvanovGradient` (Lemma 2.6 / Cor 2.7 at a point, inner-product
  tangent space: `d_x f = ±⟪v,·⟫`, direction unique). M4b metric half DONE 2026-12-13: `IvanovSplice.meet_only_at_start` (shortest
  paths with distinct unique directions meet only at x). M4b topological half BLOCKED:
  disjoint arcs leave x in boundary order needs a Jordan curve theorem (not in Mathlib/repo).
- M4 (original): at a differentiability point, `d_x fᵢ`
  is the unit covector of the unique direction to pᵢ, and directions follow boundary order.
- M5: the regularity bridge (step 10 of the table), unchanged and still the main GAP.

## 2026-12-18: route F assembled end to end (conditional on M4b + M5)
- `IvanovPeriodicBoundary.boundary_term_shift`: periodic circle distance `cdist`; the rectangle
  term `2ε(π-ε)` holds for every pair `a, a+ε` (not only `0, ε`).
- `IvanovPolarAssembly.ivanov_polar_bound`: polar box `[0,2π]×[0,1]` (r=0 boundary, r=1 centre).
  Green for Lipschitz maps + side-edge cancellation (periodic in θ) + constant centre edge ⇒
  `∫∫ det D(fᵢ,fᵢ₊₁) = 2ε(π-ε)`; with `Σ det ≤ 2πρ` a.e. ⇒ `2π(1-2/n) ≤ ∫_box ρ`.
- `IvanovPolarDisk`: Cauchy–Binet `jac = det A · det(wᵢ,wᵢ₊₁)` for frame covectors
  `ξ(v) = ⟪w, Av⟫`, polygon bound ⇒ pointwise step; structure `CyclicFamily n ρ`;
  `two_pi_le_area`: cyclic families for all n ≥ 2 ⇒ `2π ≤ ∫ ρ`. All PASS, 0 sorry.
- Remaining to make it unconditional for Riemannian disks: produce a `CyclicFamily` from
  `fᵢ = d(pᵢ,·)` in a Lipschitz polar chart: unit gradient a.e. (M4a, done pointwise),
  cyclic order of directions (M4b, Jordan), and the chart itself (M5).

## 2026-12-20: M4b topological half DONE (no Jordan curve theorem)
- `PlanarCrossing.crossing`: left→right and bottom→top paths in `[-1,1]²` meet (from
  `no_retraction_closedBall_to_sphere` via a slit/Tietze argument); `meet_of_swap`: two
  left→right paths whose vertical order swaps meet.
- `PlanarStripOrder.strip_order`: in log coordinates, disjoint curves from `Re = -∞`
  (heights ψ₁ < ψ₂) to `Re = 0` end in the same order.
- `PlanarArcOrder.arc_order`: disjoint injective arcs from the centre of the unit disk to its
  boundary, with continuous logs whose `Im → ψᵢ`, ψ increasing within one turn ⇒ lifted
  boundary angles increase within one turn. All PASS, 0 sorry.
- Left for `CyclicFamily`: (i) existence of the continuous log with `Im → ψ` from a unique
  initial direction; (ii) moving a general interior point x to 0 (Möbius in the chart, or
  restate around x); (iii) M5 chart; (iv) assemble α and the frame covectors.
- 2026-12-20: item (i) DONE: `PlanarArcLog.exists_log` (slit-plane log near 0 + path lifting via
  `isCoveringMap_exp`), `arc_order_of_dir`: arcs with initial directions `γ/‖γ‖ → e^{iψ}`,
  `γ → 0`, ψ increasing within a turn ⇒ ∃ logs with boundary angles in the same cyclic order.
- 2026-12-20: item (ii) DONE. `PlanarDirOrder.dir_order`: boundary order ⇒ direction order
  (representatives ψ'₀ ≤ … ≤ ψ'ₙ₋₁ ≤ ψ'₀ + 2π, the α data of `CyclicFamily`) at the centre.
  `PlanarMobius.dir_order_at`: same for arcs from any interior point x (Möbius `mob x`,
  boundary lift `bdry x` strictly increasing with `bdry (θ+2π) = bdry θ + 2π`).
  Left: M5 chart; assemble `CyclicFamily` (α = ψ' - ψ'₀, frame covectors from M4a).
- 2026-12-20: M5 part 1 DONE: `IvanovPolarChart` — `chart (θ,r) = (1-r)e^{iθ}` is 2-Lipschitz,
  box → unit disk; `CyclicFamily.ofChart` builds the 4 structural fields from K-Lipschitz
  `fᵢ : ℂ → ℝ` with circle-distance boundary values. Left for an unconditional result:
  (a) the a.e. `cyclic` field (needs Rademacher a.e. differentiability + M4a gradients +
  `dir_order_at`); (b) for general metric fillings, a Lipschitz disk parametrization
  (Lytchak–Wenger-type, research-level); for a Riemannian metric on the disk it is the identity.
- 2026-12-20: cyclic field, step 1 DONE: `IvanovFrameGradient.fderiv_eq_frame` — for metric
  `g_z = ‖A·‖²`, dual g-norm ≤ 1 and unit-speed decrease along g-unit v ⇒ `d_z f u = -⟪Av, Au⟫`.
  Next: (2) frame A with det > 0 keeps the cyclic order of directions (lift of arg (A e^{iψ})
  strictly increasing; e.g. QR: rotation × upper-triangular); (3) pull back through
  `IvanovPolarChart.chart` (box frame = A ∘ D chart, ρ = det) and assemble the `cyclic` field
  with Rademacher a.e. differentiability.
- 2026-12-20: cyclic field step 2 DONE: `IvanovFrameOrder.frame_order` — positive frame A (⟪Au,u⟫>0) keeps cyclic order; angle map Φ strictly increasing, Φ(ψ+2π)=Φψ+2π.
- 2026-12-21: cyclic assembly steps 1–3 DONE (`IvanovCyclicAssembly`): chart partials
  `(1-r)ie^{iθ}`, `-e^{iθ}`, Jacobian `1-r`; `frame_pullback`; `det_pos_of_isPositive`;
  `frame_unit` (A v = e^{iΦψ}); `cyclic_at`: per-point existential of `CyclicFamily.cyclic` with
  ρ = det A·(1-r). Left (step 4): the a.e. statement — Rademacher for fᵢ, and as hypotheses on
  the Riemannian model: measurable positive frame A(z), shortest paths from a.e. z to pᵢ with
  initial directions (feeding `fderiv_eq_frame` + `dir_order_at`).
- 2026-12-21: step 4 DONE (`IvanovCyclicAE`): chart pulls null sets back to null sets
  (inverse `z ↦ (arg(-z)+π, 1-‖z‖)` + `addHaar_image_eq_zero_of_differentiableOn...`);
  Rademacher through the chart; `two_pi_le_area_of_frames`: 2π ≤ ∫_box det A(chart x)(1-r)
  for disk models, given (a) Lipschitz fᵢ with circle-distance boundary values, (b) positive
  frame a.e., (c) a.e. ordered frame-gradient form (`hgrad`), (d) integrability.
  Remaining: derive `hgrad` from shortest-path data via `fderiv_eq_frame` + `frame_unit` +
  `dir_order_at` (bridging unit-speed geodesic param to the (0,1]-arc param), and model fᵢ as
  Riemannian distance functions.
- 2026-12-22: `hgrad` DERIVED from shortest-path data. `IvanovGradFromPaths`:
  `tendsto_dir_of_hasDerivWithinAt` (one-sided velocity v ≠ 0 ⇒ directions → v/‖v‖),
  `tendsto_comp_mul` (rescaling t ↦ L t bridges unit-speed [0,L] to the (0,1] arc parameter),
  `frame_grad_at` (`fderiv_eq_frame` + `frame_unit`), `hgrad_at` (+ `dir_order_at`, ψ = arg v).
  `IvanovAreaFromPaths`: `ShortestFan n A f z` bundles the fan data; `two_pi_le_area_of_paths`
  replaces `hgrad` by a.e. fans; `norm_fderiv_comp_symm_le` gives the fan's dual-norm field
  from a local 1-Lipschitz bound of f ∘ A⁻¹. Headline (4) in `verify/Headline.lean`. PASS.
  Remaining (genuinely open in the formalization): construct `ShortestFan` for a Riemannian
  disk — existence of shortest paths (Hopf–Rinow on the compact disk), their disjointness
  away from z (non-crossing of minimizers) and hitting the boundary only at the endpoint,
  unit-speed decrease of d(pᵢ,·) along them, the local frame-Lipschitz bound, and choosing
  pᵢ = e^{iθᵢ} so `f n i = d(pᵢ,·)` has the circle-distance boundary values (needs the
  isometric-boundary hypothesis of the filling).
- 2026-12-25 (paper argument, not in Lean): **minimisers do not satisfy the fan hypotheses in
  general.** Take the spherical cap of angular radius ρ ∈ (π/2, π) on the sphere of radius 1/sin ρ.
  It is an isometric filling: between antipodal rim points the only candidates are the rim (length π)
  and the meridian (2ρ/sin ρ > π). From z near the rim, the short great circle to a far rim point
  leaves the cap and the long one is longer than π, so the minimiser reaches the rim and follows it.
  For n ≥ 5 two targets then share a segment, so `disjoint` and `inside` both fail. The theorems
  stand: `ShortestFan` / `GeodesicFan` only ask for unit-rate decrease of `f` (near z for
  `ShortestFan`), so other arcs may work. Easier: relax the fan. (a) `dir_order_at` without `hin`
  (arcs may run along the rim; shrink by 1/(1+ε) and add radial ends). (b) `disjoint` only between
  arcs with different initial velocities. Do these before building minimisers.
- 2026-12-25: (a) done: `PlanarMobius.dir_order_at_closed` (`PlanarMobiusRim`) is `dir_order_at`
  without `hin`. `IvanovGeodesicFan.hgrad_of_fan` uses it: `GeodesicFan.inside` is now `‖γ‖ ≤ 1`
  and `‖z‖ < 1` is the field `mem_ball`, so `two_pi_le_area_of_geodesics` allows paths along the
  rim. Still open-disk only: `ShortestFan` / `hgrad_at`.
- 2026-12-25: (b) done: `dir_order`, `dir_order_at` and `dir_order_at_closed` ask only arcs with
  different initial directions to be disjoint; arcs with the same direction are ordered by comparing
  both with a third one (`PlanarDirOrder.order_of_dir_ne`). `GeodesicFan.disjoint` now only concerns
  `v i ≠ v j`. For minimisers it is automatic where the `fᵢ` are differentiable: if every `fᵢ` changes
  at most at unit rate along every `γⱼ`, paths `i` and `j` meet at equal parameters, so `fᵢ` drops at
  unit rate along `γⱼ` too and `fderiv_eq_frame` gives `v i = v j`
  (`IvanovGeodesicFan.disjoint_of_rate`).
- 2026-12-25: headline (4) is now `IvanovGeodesicFan.two_pi_le_area_of_geodesics`;
  `two_pi_le_area_of_paths` (`ShortestFan`) stays in the library. Left for a Riemannian disk: build
  the `GeodesicFan` a.e., i.e. existence of shortest paths to the `pᵢ` with a unit initial velocity,
  and `fᵢ = d(pᵢ, ·)` with its circle-distance boundary values.
- 2026-12-25: first example for headline (4): `IvanovHemisphere`. The round hemisphere in the
  stereographic chart (`frame z = 2/(1+|z|²)·id`, `f n i` = great-circle distance to `pᵢ`, paths =
  great-circle arcs) meets every hypothesis at every point of the open disk, and its area integral is
  exactly `2π` (`two_pi_attained`). `disjoint` comes from `disjoint_of_rate`, whose rate condition is
  the triangle inequality for angles (`rate_arc`). It says nothing about other metrics: the fan of a
  general Riemannian disk is still to be built.
- 2026-12-25: **initial velocities are automatic** (`IvanovGeodesicFan`, new section). `exists_velocity`:
  if `f` is differentiable at `z` with dual norm `≤ 1` and drops at unit rate along a curve with
  `‖A (γ t - z)‖ ≤ (1 + o(1)) t`, the curve has a right derivative `v` at its start and `‖A v‖ = 1`.
  (The difference quotients nearly maximise a functional of norm `≤ 1`, so they converge by strict
  convexity.) `speed_of_continuousAt`: a Lipschitz curve with `‖A(γ t) γ'(t)‖ ≤ 1` a.e. satisfies the
  speed bound where `A` is continuous (FTC for Lipschitz functions). `fan_of_speed`: a `GeodesicFan`
  without `v`, `hasDeriv`, `unit`, `disjoint`. Tested on the flat disk and on a great circle of the
  hemisphere (scratch files, not in the library).
  Left for a Riemannian disk: (a) existence of shortest paths to the `pᵢ` in the closed disk;
  (b) `fᵢ = d(pᵢ, ·)` with its circle-distance boundary values; (c) `dual` for a metric that varies:
  `norm_fderiv_comp_symm_le` needs an exact `1`-Lipschitz bound in the frame of `z`, a distance
  function only has `|f w - f z| ≤ (1 + o(1)) ‖A (w - z)‖`.
- 2026-12-25: (c) done: **the dual norm is automatic** (`IvanovGeodesicFan`, new section).
  `dual_of_lip`: the first-order bound `|f w - f z| ≤ (1 + ε) ‖A (w - z)‖` near `z`, for every
  `ε > 0`, gives dual norm `≤ 1`. `lip_of_continuousAt`: this bound holds where the metric is
  continuous, if `f` changes along short segments from `z` at most by their length.
  `dual_of_continuousAt` combines the two. `fan_of_shortest`: a `GeodesicFan` from Lipschitz paths of
  speed `≤ 1` a.e. that reach `pᵢ` in time `fᵢ z`, where `fᵢ pᵢ = 0` and `fᵢ` changes along every
  Lipschitz curve in the closed disk at most by its length; no `v`, `dec`, `disjoint` or `dual`.
  Tested in scratch files: `fan_of_shortest` on the flat disk for every `n` (straight segments), and
  `dual_of_continuousAt` on the hemisphere (non-constant metric).
  Left for a Riemannian disk: (a) and (b) above. For (b), `fᵢ = d(pᵢ, ·)` with `d` the infimum of
  lengths should give the length bound directly, and its circle-distance boundary values are the
  hypothesis that the boundary has no shortcuts. (a) needs compactness (Arzelà–Ascoli) and lower
  semicontinuity of length.
- 2026-12-25: (b) done: **distance functions and their boundary values** (`IvanovDiskDistance`, new
  module). `diskDist A p q` is the infimum of `∫ ‖A(η) η'‖` over Lipschitz curves `η` from `p` to `q`
  in the closed disk, for `A` continuous there. It is symmetric, satisfies the triangle inequality
  (curves are reversed and joined) and lies between two multiples of the Euclidean distance.
  `IsCurve.abs_diskDist_sub_le` is the length bound `hlen` of `fan_of_shortest`. `diskDist_circle`: if
  the boundary has speed `≤ 1` and antipodal boundary points have distance `≥ π`, then
  `d(e^{iα}, e^{iβ}) = cdist (β - α)`. `IsCurve.abs_sub_le_len`: a function that changes at unit rate
  to first order at every point changes along a curve at most by its length; this is the way to bound
  `diskDist` from below for a concrete metric. `two_pi_le_area_of_shortest_paths`:
  `2π ≤ ∫ det A · (1 - r)` from these assumptions and the existence of shortest paths (`hshort`).
  Tested in scratch files: `diskDist` is the Euclidean distance for the flat metric. On the hemisphere
  it is the great-circle distance to the boundary points, and every hypothesis of
  `two_pi_le_area_of_shortest_paths` holds.
  Left for a metric that is continuous on the closed disk: only (a), the hypothesis `hshort`. Paper
  argument, not in Lean: take curves from `z` to `p` of length at most `d + 1/k`, `d = d(p, z)`, and
  parametrise them by length (for every `s`, choose a time at which the length so far is `s`). They
  are `1`-Lipschitz for `diskDist`, hence uniformly Lipschitz for the Euclidean distance
  (`exists_mul_norm_sub_le_diskDist`). Arzelà–Ascoli gives a limit curve on `[0, d]` from `z` to `p`
  that is `1`-Lipschitz for `diskDist`. Its speed is `≤ 1` a.e., because
  `‖A z (w - z)‖ ≤ (1 + o(1)) d(z, w)` as `w → z`.
- 2026-12-25: (a) done: **shortest paths exist** (`IvanovShortestPaths`, new module), so the disk case
  is unconditional for metrics that are continuous on the closed disk. `IsCurve.exists_param`: a curve
  of length `ℓ`, run through on `[0, ℓ]` by choosing for every `s` a time at which the length so far is
  `s`, is `1`-Lipschitz for `diskDist`. `exists_limit_curve`: pointwise limit along an ultrafilter of
  such curves with lengths `→ d` (this replaces Arzelà–Ascoli: `diskDist` is continuous, so the limit
  is again `1`-Lipschitz for it). `eventually_norm_le_diskDist`: `‖A z (w - z)‖ ≤ (1 + ε) d(z, w)` near
  `z`, from the function `w ↦ min ‖A z (w - z)‖ ρ`, whose rate is `≤ 1 + ε`. `speed_le_one`: hence speed
  `≤ 1`. `exists_shortest_path`, `exists_len_eq_diskDist` (the infimum is attained), and
  `two_pi_le_area`: `2π ≤ ∫ det A · (1 - r)` if `A` is continuous and positive on the closed disk, the
  boundary has speed `≤ 1`, and antipodal boundary points have distance `≥ π`. Tested in a scratch
  file: the hemisphere meets every hypothesis, with equality, and its shortest paths have the
  great-circle length.
  Not done: headline (4) is still the version with fans; the area as an ordinary integral
  `∫ z in ball 0 1, det A(z)`; the statement `8 ≤ μH[2]` for an `IsometricFilling` that is a
  Riemannian disk (needs the area formula for a continuous metric in the plane).
- 2026-12-25: **`8 ≤ μH[2]` for disks** (`IvanovDiskHausdorff`, new module).
  `det_mul_volume_le_muH`: if a linear map `L` satisfies `‖L (w₁ - w₂)‖ ≤ K d(Φ w₁, Φ w₂)` on `T`, then
  `(4/π) |det L| vol(T) ≤ K² μH[2](Φ T)`, because `L ∘ Φ⁻¹` is `K`-Lipschitz and `μH[2] = (4/π) vol` on
  `ℂ`. `lintegral_det_le_muH`: hence `(4/π) ∫_U |det A| ≤ μH[2](Φ U)`, with `K = 1 + ε` on small pieces
  and a countable disjoint cover. `lintegral_box`: the integral over `[0, 2π] × [0, 1]` with weight
  `1 - r` is the ordinary integral over the disk. `exists_positive_frame`: a continuous frame can be
  made positive by rotations and a reflection, so `two_pi_le_lintegral_det` no longer asks for
  `IsPositive`. `IsDiskChart A Φ`: the distance of `M` is `‖A(z) ·‖` to first order at every `z` of the
  closed disk, for two points near `z`. `IsDiskChart.eight_le_muH_of_arclength`: if `ι` is an isometric
  circle in `M` and `Φ (e^{iθ}) = ι θ`, then `8 ≤ μH[2](M)`. `DiskSpace`: the disk with the distance
  `diskDist A` is an example (`DiskSpace.filling`, `DiskSpace.eight_le_muH`), and so is the round
  hemisphere (`hemi_isDiskChart`). Tested in a scratch file on a stretched hemisphere that is not
  conformal.
  Left: a chart that runs along the boundary at another speed.
- 2026-12-25: **any speed along the boundary** (`IvanovDiskBoundary`, new module).
  `eight_le_muH_of_isometricFilling`: an `IsometricFilling` with a disk chart that maps the unit circle
  bijectively onto the boundary circle has `8 ≤ μH[2]`. `exists_angle`: lift of the boundary circle
  through the covering `ℝ → Circle`, `Φ (e^{iτ(s)}) = ι(s)`. `injective_angle`: `τ` has no local extrema,
  so it is monotone; `angle_add_two_pi`: `τ(s + 2π) = τ(s) + 2π`. `hasDerivAt_angle`: `τ' = 1 / speed`,
  from the first-order metric alone. `twist k w = w e^{i k(w)}` with `k = spread m`, `m(s) = τ(s) - s`,
  cut off near the centre: `C¹`, injective, and its derivative is invertible, because the derivative of
  `k` along circles is a multiple in `[0, 1]` of `m' > -1`. `isDiskChart_comp`: `Φ ∘ twist k` is a disk
  chart, and it runs along the boundary by arc length. Tested in a scratch file on a chart of the
  hemisphere with boundary speed `1 + cos(s) / 2`.
  Not done: headline (4) is still the version with fans; the upper bound `μH[2] ≤ 8` for the round
  hemisphere; that a smooth Riemannian disk has a chart by the closed unit disk (standard).
