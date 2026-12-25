# Neuro-Symbolic Prover Protocol (Gromov's Filling Area Conjecture)

## Mandatory Compiler-in-the-Loop Rule
After EVERY edit to any `.lean` file, you MUST run:
`python3 scripts/verify_and_log.py <ModuleName> <FilePath> claude-app`
(For example: `python3 scripts/verify_and_log.py GromovFillingArea.Kuratowski GromovFillingArea/Kuratowski.lean claude-app`)

Do NOT stop until the script prints `[PASS]` with zero errors and zero `sorry` warnings.

## Strict Formalization Rules
1. Keep the `module` keyword at the top and wrap declarations in `@[expose] public section`.
2. NEVER introduce `axiom` or `admit`.
3. Keep every line under 100 characters to pass Mathlib style linters.
4. Decompose hard differential/metric geometry steps into small, reusable helper lemmas.

## Project Map
- `GromovFillingArea/`: Lean 4 library (Lean and Mathlib v4.36.0). Import every new module in
  `GromovFillingArea.lean`.
- `verify/Headline.lean`: headline theorems with all hypotheses shown.
  `bash scripts/verify_headline.sh` audits them and rewrites `logs/headline_audit.log`.
- Before proposing a route read `plans/`, `visualizations/*/README.md` and `REPORT.md` §5.
- `CertifiedZustBoxesN6M025` and `CertifiedZustBoxesN8M05` need 11–13 GB: not on the 8 GB host.

## Mathematical Conventions
- `μH[2] = (4/π)·Area` on Riemannian surfaces: the conjecture is `8 ≤ μH[2] univ` (area `2π`).
- `GromovFillingAreaConjecture` (`Basic.lean`) ranges over every compact metric filling, not only
  orientable surfaces (`is_orientable_surface` is an arbitrary `Prop`), so it is stronger than
  Gromov's conjecture. Its lower bounds apply to Gromov's; a counterexample to it need not.
- A circle boundary has no shortcuts if antipodal points stay `π` apart (triangle inequality).

## RAM Budget (8 GB host — two kernel panics on 2026-12-05 from numerics jobs)
1. Run every long numerics job (Python, `wallenum`, campaigns) under the watchdog:
   `python3 scripts/memguard.py --max-gb 3 -- .venv/bin/python3 scripts/<job>.py ...`
   It kills the whole process tree above the cap or when system free memory falls below 8%.
2. Use `--workers 2` at most, and only one numerics job at a time beside a Lean build.
3. Never materialize a dense (points x planes) or similar quadratic matrix in one piece;
   process it in blocks (see `worst()` in `scripts/discover_nonplanar_calibration.py`).
4. In Lean scratch files import specific Mathlib modules, never `import Mathlib`.
