<div align="center">

# Gromov's Filling Area Conjecture in Lean 4
### An LLM prover, the Lean kernel as the only judge, and an open problem in systolic geometry

[![Lean CI](https://github.com/MonodeepMukherjee/gromov_filling_area/actions/workflows/lean_action_ci.yml/badge.svg)](https://github.com/MonodeepMukherjee/gromov_filling_area/actions/workflows/lean_action_ci.yml)
![Lean](https://img.shields.io/badge/Lean-v4.36.0-blue)
![sorry](https://img.shields.io/badge/sorry-0-brightgreen)
![axioms](https://img.shields.io/badge/custom%20axioms-0-brightgreen)
![License](https://img.shields.io/badge/license-Apache%202.0-lightgrey)

**~93k lines of kernel-checked Lean · ~4,100 theorems · 280 modules ·
1,039 logged kernel checks in 13 working days · 0 `sorry` · 0 custom axioms**

</div>

**The problem.** Gromov (1983): every filling of a circle of length `2π` by a surface whose
distances never shortcut the circle has area at least `2π`, the area of the round hemisphere.
It is known for genus 0 and 1 and open in general. **This repository does not prove it.** It
proves new partial results, maps where current proof methods stop working, and records how
an LLM agent produced all of it under a compiler-in-the-loop protocol.

## Results

In Mathlib's unnormalized Hausdorff measure `μH[2]` the round hemisphere has `μH[2] = 8`, so
the conjecture reads `8 ≤ μH[2](M)`.

| Bound on `μH[2](M)` | Value | Class of fillings | Lean theorem |
| :--- | ---: | :--- | :--- |
| `π²/2` | 4.93 | **every** isometric filling | `gromov_universal_pi_sq_div_two_bound` |
| `2π²/3` | 6.58 | Lipschitz-parametrized | `NAnchor.gromov_lipschitz_two_pi_sq_div_three` |
| `56ζ(3)/π²` | 6.82 | injective Lipschitz param. + Nash-type embedding | `FourierJordan.clz_hausdorff_bound` |
| `8` (sharp) | 8.00 | conformal to the round disk (Pu) | `ConformalHemisphereFilling.eight_le_muH_of_conformal_hemisphere` |
| conjectured | 8.00 | every filling | open |

**Note on the hypothesis.** `IsometricFilling M` (in
[`Basic.lean`](GromovFillingArea/Basic.lean)) is a *compact metric space* with an isometric copy
of the circle and no retraction onto it. No surface structure is assumed, so the `π²/2` bound
applies to more spaces than Gromov's surfaces. The `π²/2`, `2π²/3` and sharp `8` statements are restated in full in
[`verify/Headline.lean`](verify/Headline.lean).

**A map of the barrier.** Finding where proofs fail matters as much as the bounds. LP and
Fourier computations show that every argument using a *constant calibration* is capped at
**`56ζ(3)/π² ≈ 6.82`**. Under extra embedding hypotheses that value is proved as a lower bound
(row 3 above), and `n`-anchor `ℓ^∞` arguments stay below `8` for `n ≤ 11`. Closing the gap from 6.58 to 8 needs
non-constant calibrations or topology. The bound-to-barrier table is in
[`docs/FULL_REPORT.md`](docs/FULL_REPORT.md#at-a-glance).

<img src="docs/assets/barrier-map.svg" alt="Proved lower bounds against numerical ceilings of
anchor-map and constant-calibration arguments, below the conjectured value 8" width="100%">

## How it was built

Every proof was written by Claude working in a fixed loop: **edit a `.lean` file → build that
module → read the kernel's errors → repair.** A proof counts as done only when the kernel
accepts it with no `sorry`. The protocol in [`CLAUDE.md`](CLAUDE.md) bans `axiom` and `admit`
and requires a logged build after every edit. Each check is appended to
[`benchmarks/results.jsonl`](benchmarks/results.jsonl) with its error output, so the agent's
full trial-and-error history is public data.

Numerics drive the formalization. Calibrations, anchor placements and barrier constants were
found by LP and optimization in Python first, and then proved. The `π²/2` two-point calibration
was found this way.

**What the log shows** (`python3 scripts/loop_stats.py`):

| | |
| :--- | :--- |
| Kernel checks logged | 1,039 over 13 working days (2026-11-26 to 2026-12-12) |
| Modules brought to a clean pass | 266 of 269 |
| Passed on the first build | 49 % of modules |
| Builds to first clean pass | median 2, 90th percentile 4, worst 7 |
| Kernel time | median 40 s per check, 42.5 h total |

Why failed builds failed, by first error. The logged error output is truncated, so these
counts are approximate:

| Failure | Share |
| :--- | ---: |
| Heartbeat or recursion timeout | 36 % |
| Unknown or renamed identifier (often Mathlib API drift) | 11 % |
| Automation gave up (`simp`, `linarith`, `omega`, `positivity`) | 10 % |
| Type mismatch | 7 % |
| Rewrite failed or motive not type-correct | 6 % |
| Unsolved goals | 6 % |
| Style linter | 6 % |
| Other or unparsed | 18 % |

The largest single cause is elaboration cost, not wrong mathematics. Hallucinated or renamed
lemma names come next. Most failures are fixed within one or two rebuilds once the kernel's
message is fed back. The full architecture write-up is in
[`docs/FULL_REPORT.md`](docs/FULL_REPORT.md#neuro-symbolic-architecture).

## Verify it yourself

```bash
lake exe cache get              # prebuilt Mathlib
scripts/verify_headline.sh      # build the headline modules and audit their axioms
```

The script elaborates [`verify/Headline.lean`](verify/Headline.lean), which restates each
headline theorem in full and closes it with the library proof. It passes only if every
`#print axioms` lists exactly `propext`, `Classical.choice` and `Quot.sound`. Run `lake build`
to check the whole library.

## More

- [`docs/FULL_REPORT.md`](docs/FULL_REPORT.md): the full research log, covering all bounds, the
  declaration index, numerical campaigns, counterexample searches and the roadmap.
- [`REPORT.md`](REPORT.md): the benchmark report generated from the verification log.
- [`scripts/`](scripts): the verification harness, numerics and figure generation.
- Citation: [`CITATION.cff`](CITATION.cff). License: Apache 2.0.
