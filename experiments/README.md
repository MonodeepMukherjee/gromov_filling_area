# Experiments

Numerical attacks (`run_*.py`), their figure renderers (`render_*.py`) and early Lean
code generators (`create_lean_*.py`). Run them **from the repository root**, under the
memory watchdog, e.g.

```bash
python3 scripts/memguard.py --max-gb 3 -- .venv/bin/python3 experiments/run_7hr_adversarial_search.py
```

Write-ups of each run are in [`docs/reports/`](../docs/reports); figures land in `visuals/`.
