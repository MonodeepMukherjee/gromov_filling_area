#!/bin/bash
# 20-hour autonomous "proof-carrying numerics" campaign.
# Idea (new in this repo): every numeric calibration bound so far (Zust LP, saddle sweeps,
# discrete FAC) is floating-point only. Each round the agent takes a finished LP/dual
# solution, rationalises the dual, re-verifies it in exact Fraction arithmetic, emits a
# Lean module whose theorem is closed by norm_num/linarith/decide on those rationals, and
# compiles it with scripts/verify_and_log.py. Numerics thus become kernel-checked lemmas.
# Usage:  nohup caffeinate -dimsu bash scripts/run_certified_20h.sh > benchmarks/certified_20h.log 2>&1 &
cd "$(dirname "$0")/.." || exit 1
END=$(( $(date +%s) + 20*3600 ))
ROUND=0
read -r -d '' MISSION <<'EOF'
You are in the gromov_filling_area repo. Follow CLAUDE.md strictly (compiler-in-the-loop after
every .lean edit, no axiom/admit/sorry, lines < 100 chars, RAM budget, memguard, one numerics
job at a time, workers<=2). Another numerics job may already be running: do not start a second.
Other sessions share this checkout: only create NEW files, plus one import line each in
GromovFillingArea.lean; never rewrite existing modules; do not git commit.

MISSION: proof-carrying numerics. Read benchmarks/ (zust_*.log, discrete_fac_exact_*.json,
saddle/gp calibration JSONs) and scripts/zust_linf_lp.py, zust_linf_cutting.py.
1. Pick the strongest not-yet-certified numeric bound (start with the smallest Zust LP, e.g.
   n=3 or 4 coarse mesh, or an exact discrete_fac_exact result).
2. Write/extend scripts/certify_exact.py: solve with HiGHS, rationalise dual with
   fractions.Fraction (limit_denominator), repair feasibility exactly, verify every constraint
   in exact arithmetic, and emit GromovFillingArea/Certified<Name>.lean with a theorem
   (e.g. an explicit rational lower bound) proved by norm_num / linarith / decide.
3. Verify with: python3 scripts/verify_and_log.py <Module> <File> claude-app until [PASS].
4. Append a one-paragraph result to benchmarks/certified_log.md (bound, mesh, what is proved,
   what remains float-only). Then try the next larger instance or a different bound.
Work for as long as you productively can this round; leave the tree compiling.
EOF
while [ "$(date +%s)" -lt "$END" ]; do
  ROUND=$((ROUND+1)); echo "=== round $ROUND $(date)"
  perl -e 'alarm 10800; exec @ARGV' -- claude -p "$MISSION" --model claude-opus-5-5 --permission-mode acceptEdits \
    --allowedTools "Bash(python3 scripts/*)" "Bash(.venv/bin/python3 scripts/*)" \
      "Bash(lake *)" "Bash(git status*)" "Bash(git diff*)" "Bash(ls*)" "Bash(cat*)" \
      "Read" "Write" "Edit" "Glob" "Grep" \
    2>&1 | tail -40
  sleep 60
done
echo "=== finished $(date)"
