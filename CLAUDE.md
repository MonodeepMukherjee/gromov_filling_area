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

## RAM Budget (8 GB host — two kernel panics on 2026-12-05 from numerics jobs)
1. Run every long numerics job (Python, `wallenum`, campaigns) under the watchdog:
   `python3 scripts/memguard.py --max-gb 3 -- .venv/bin/python3 scripts/<job>.py ...`
   It kills the whole process tree above the cap or when system free memory falls below 8%.
2. Use `--workers 2` at most, and only one numerics job at a time beside a Lean build.
3. Never materialize a dense (points x planes) or similar quadratic matrix in one piece;
   process it in blocks (see `worst()` in `scripts/discover_nonplanar_calibration.py`).
4. In Lean scratch files import specific Mathlib modules, never `import Mathlib`.
