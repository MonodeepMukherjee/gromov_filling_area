# Four weeks of an LLM prover against an open problem: what worked, what broke, what I learned

*Monodeep Mukherjee · December 2026 · repository: Lean 4.36 + Mathlib*

**TL;DR.** I put an LLM (Claude) in a loop with the Lean 4 kernel and aimed it at Gromov's
Filling Area Conjecture, which has been open for 40 years. The conjecture is **not** solved.
The output is:

- a 442-module, 106k-line library with zero `sorry` and zero custom axioms;
- a ladder of machine-checked lower bounds:
  - 62% of the conjectured constant for *every* filling;
  - 82–85% for parametrized fillings;
  - 100% on the conformal class of the hemisphere;
- 1,342 logged kernel verifications, which tell us how an LLM prover actually fails.

This note covers the engineering, the failure data, and the judgment calls.

---

## 1. Why this problem

I wanted a problem with four properties:

1. it is **genuinely open**, so the model cannot have memorized a proof;
2. it is **short to state**, so a reader can check that the formal statement says what the
   mathematics says;
3. it has **partial results with a continuous score** (a fraction of the sharp constant), so
   progress is measurable rather than all-or-nothing;
4. it touches **a lot of Mathlib**: measure theory, Hausdorff measure, metric geometry, complex
   analysis, Fourier series, and topology. That stress-tests a prover across many domains.

Gromov's conjecture fits all four. A compact surface bounding a circle of length $2\pi$, with no
interior shortcuts, should have area at least $2\pi$. Genus 0 and 1 are known. Genus $\ge 2$
is open.

## 2. The loop

```
numerics ──propose route/constant──▶ LLM prover ──edit .lean──▶ verify_and_log.py ──▶ results.jsonl
                                        ▲                              │
                                        └──── PASS / FAIL + error ─────┘
```

- **One judge.** [`scripts/verify_and_log.py`](../scripts/verify_and_log.py) builds the edited
  module after *every* edit and appends a JSON record. The record holds the module, whether it
  passed, whether it used `sorry`, the compile time and the error text. The log is the ground
  truth for every number below.
- **Policy as code.** [`CLAUDE.md`](../CLAUDE.md) forbids `sorry`, `admit` and `axiom`, caps
  line length, and requires splitting hard steps into small helper lemmas. CI enforces the
  same rules in [`scripts/check_no_sorry.sh`](../scripts/check_no_sorry.sh).
- **Persistent memory of failure modes.** Mathlib renames lemmas frequently. Every time a name
  cost a failed build, the fix went into a memory file that the prover reads in later sessions.
  This works like a cheap retrieval layer over the error distribution (see §4).
- **Numerics before proofs.** Before formalizing a route, a Python search estimated the best
  constant that route could reach. Routes that could not beat the current bound were dropped
  without being formalized.

## 3. Results

| Bound on $\mu H^2(M)$ (conjecture: 8) | Class of fillings | % of sharp |
| :--- | :--- | :-: |
| $\pi^2/2$ | **every** isometric filling, all genera, no smoothness | 62% |
| $16\pi^2/27$ | Lipschitz-parametrized | 73% |
| $2\pi^2/3$ | Lipschitz-parametrized (Brunn–Minkowski over $N$ anchors) | 82% |
| $56\zeta(3)/\pi^2$ | Riemannian-parametrized, isometric embedding, boundary a product of squares in π₁ (Chen–Li–Zhong route) | 85% |
| $8$ | conformal to the round hemisphere (Pu via a Crofton formula), with stability and rigidity | 100% |

**Statement fidelity.** A formal proof is only worth as much as its statement. I wrote
[`verify/Headline.lean`](../verify/Headline.lean) for this. It restates every headline
theorem in full, closes each restatement with the library theorem, and runs
`#print axioms` on each. [`scripts/verify_headline.sh`](../scripts/verify_headline.sh) fails
unless every theorem depends only on `propext`, `Classical.choice` and `Quot.sound`, and CI
runs it on every push. The definition of `IsometricFilling` is deliberately *weaker* than
Gromov's hypotheses: it requires a compact metric space and an isometric circle that is not a
retract, with no surface or smoothness assumption. So the universal bound holds for a strictly
larger class than the conjecture asks about.

## 4. How the prover actually fails

![agent loop](readme/agent_loop.png)

Data: [`benchmarks/agent_loop_stats.json`](../benchmarks/agent_loop_stats.json), produced by
[`scripts/analyze_agent_loop.py`](../scripts/analyze_agent_loop.py).

| Metric | Value |
| :--- | :-: |
| kernel verifications | 1,342 (822 pass / 520 fail) |
| modules attempted / proved | 392 / 385 |
| pass on the first kernel check | **57%** |
| pass within 3 checks | **92%** |
| worst case | 7 checks |
| median compile time | 39 s |

What the failure classes say:

1. **`sorry` left in place (31%).** These are mostly deliberate. The prover writes the
   statement skeleton first, gets the build to pass with holes, and then fills them. The
   kernel log shows these as failures because the gate counts `sorry` as a failure. This is
   the right behaviour, because the gate never lets a hole through.
2. **Goal-shape mismatch (17%).** This covers `rw` not finding the pattern, `unsolved goals`,
   and similar. The model's idea of the goal after a tactic differs from Lean's actual goal.
   This is the biggest *reasoning* failure, and it is what interactive goal-state feedback
   (LSP, `lean-repl`) would most directly fix.
3. **Hallucinated or renamed API (13%).** These are lemma names from an older Mathlib, such as
   `mul_le_mul_left'` or `EMetric.diam`. They are cheap to fix, and the API-quirks memory file
   pushed them down over time.
4. **Type and elaboration errors (9%)** and **closing-tactic failures (6%)**, where `linarith`,
   `positivity` or `simp` made no progress. These usually mean a missing intermediate lemma,
   which is the case for splitting the step up.
5. **Timeouts (3%).** These were concentrated in `decide +kernel` certificates. The fix was a
   rule: use raw `Nat` operations, with no list appends and no large literals.
6. **Truncated log / infra (22%).** The error tail was cut off before the real error, or the
   failure was in a dependency. **Lesson:** log the *first* error, not the last 2 kB. A good
   training signal needs the root cause.

## 5. Judgment calls (routes I killed)

Most of the value was in deciding what *not* to prove:

- **Boundary-potential methods** (McShane–Whitney, Kantorovich $W_1$) are capped at
  $\pi^2/2$. I proved the ceiling as a theorem and stopped.
- **The CLZ Fourier route** needs a pointwise Jacobian estimate. Numerics showed that the
  estimate is exact for Euclidean norms but fails by 0.5–6% for $\ell^p$ and $\ell^\infty$
  norms. So I restricted the theorem to Riemannian parametrizations instead of chasing a
  false general statement.
- **The Lovász Local Lemma for collar tubes** fails because its hypothesis
  $e\,p\,(d+1) \le 1$ never holds in the 45-minute sweep, so the route is dead.
- **Composing tilted projections with integer $\Gamma$** gave no gain in an LP experiment, so
  it was never formalized.
- **Adversarial searches** over genus 0–8 (7-hour and 100-hour runs) never found a filling
  below $2\pi$. Multi-anchor $L^\infty_n$ ceilings extrapolate to 8. This is evidence for the
  conjecture, and it set the targets above.

## 6. Engineering under constraints

Everything ran on an **8 GB laptop**, alongside several concurrent agent sessions in one
checkout:

- [`scripts/memguard.py`](../scripts/memguard.py) kills a job's whole process tree above a
  memory cap. I wrote it after two kernel panics caused by numerics jobs.
- A flock-based build queue stops concurrent Lean builds from thrashing.
- Certified `decide +kernel` campaigns are split into resumable slices that survive restarts.
- Dense quadratic matrices are processed in blocks.

## 7. What I would do next

1. **Goal-state feedback in the loop.** Replace build-only feedback with `lean-repl` goal
   states. That targets the largest reasoning failure class (17%).
2. **Root-cause logging.** Log the first error with its goal context. That turns the 22%
   "infra" bucket into usable signal.
3. **A benchmark.** Package the 385 proved modules as statement and proof pairs at several
   difficulties, to evaluate other provers on research-level geometry *outside* the usual
   competition-math distribution.
4. **The mathematics.** The `CyclicFamily` is now built from distance functions for disks with a
   continuous Riemannian metric in a global Lipschitz chart
   (`IvanovDisk.RiemannianDisk.two_pi_le_area`). Still open in the formalization: the existence
   of shortest paths (assumed), the equality of the chart integral $\int \det A$ with
   Hausdorff area, and disks without such a chart.

---

*Reproduce the numbers:*

```bash
.venv/bin/python3 scripts/analyze_agent_loop.py
```

```bash
bash scripts/verify_headline.sh
```
