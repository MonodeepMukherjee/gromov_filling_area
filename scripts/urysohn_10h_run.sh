#!/bin/zsh
# 10-hour unattended Claude run: Urysohn-width route toward Gromov's Filling Area Conjecture.
# Mac-safe: caffeinate (no sleep), hard 10h timeout, RAM rules from CLAUDE.md, logs to logs/.
set -u
cd "$(dirname "$0")/.."
mkdir -p logs
STAMP=$(date +%Y%m%d_%H%M)
LOG="logs/urysohn_10h_${STAMP}.log"

PROMPT=$(cat <<'EOF'
You have ~10 hours, unattended. Follow CLAUDE.md exactly (verify_and_log.py after every .lean
edit, no axiom/admit/sorry, <100-char lines, module + @[expose] public section, memguard.py
--max-gb 3 and --workers 2 for every numerics job, one numerics job at a time, never
`import Mathlib`). Read MEMORY notes on build-lock queue and concurrent sessions first:
check `ps` before builds and do not touch files other sessions are editing.

GOAL: use Urysohn width to strengthen the FAC programme.
Background: UW_{k}(X) = inf over continuous maps f: X -> k-dim complex of sup fibre diameter.
Key facts: Gromov/Guth/Liokumovich-Lishak-Nabutovsky-Rotman: UW_{n-1}(M^n) <= c_n vol^{1/n};
for a filling (D, g) of the circle of length 2pi with boundary-distance non-decreasing,
UW_1(D) small forces area lower bounds via coarea on fibres of f: D -> tree; Gromov's
filling radius FillRad <= UW_{n-1}/2 style bounds; the hemisphere has UW_1 = pi/2-ish fibres.

Plan (do in order, commit nothing, write progress to plans/urysohn_width_plan.md hourly):
1. Survey repo (REPORT.md, GromovFillingArea.lean imports, RadialIsothermal, Menger*,
   JenkinsStrebel*) and write plans/urysohn_width_plan.md: which existing results a
   Urysohn-width lemma would feed (e.g. a width lower bound from boundary distance-
   preservation, then area >= width-based coarea bound).
2. New module GromovFillingArea/UrysohnWidth.lean: define Urysohn 1-width for compact metric
   spaces (maps to finite metric graphs / trees via Mathlib SimpleGraph or a simple
   combinatorial structure), prove basic lemmas: monotone under 1-Lipschitz maps,
   UW_0 = diameter bound, UW_k <= UW_{k-1}, scaling. Small helper lemmas, verify each.
3. Key target: for a filling D of S^1 (length 2pi) with distance non-decreasing on boundary,
   prove UW_1(D) >= c > 0 (antipodal boundary points must lie in different fibres or a fibre
   has diameter >= pi... formalize the discrete/Menger version first, reusing
   MengerDiscreteFAC / MengerMetricBridge).
4. Numerics (under memguard): scripts/urysohn_width_numerics.py estimating UW_1 for the
   discrete fillings in benchmarks/ and the hemisphere; save benchmarks/urysohn_width.json.
5. Area link: coarea/fibre-length inequality area >= ∫ length of fibres; state carefully,
   prove the discrete version if the continuous one is out of reach.
6. Update REPORT.md with a short Urysohn-width section (honest: what is proved vs numeric).
Prefer fully verified small results over ambitious sorried ones. If stuck >45 min on a lemma,
record it in the plan as an open item and move on. End with a summary of [PASS] modules.
EOF
)

caffeinate -dimsu gtimeout --signal=INT --kill-after=120 10h \
  claude -p "$PROMPT" \
    --model claude-opus-5-5 \
    --permission-mode acceptEdits \
    --allowedTools "Read Edit Write Glob Grep Bash(python3:*) Bash(.venv/bin/python3:*) \
Bash(lake:*) Bash(git status:*) Bash(git diff:*) Bash(ps:*) Bash(ls:*) Bash(cat:*) \
Bash(grep:*) Bash(head:*) Bash(tail:*) Bash(wc:*) Bash(mkdir:*)" \
    --output-format stream-json --verbose < /dev/null \
  2>&1 | tee "$LOG"
echo "Finished. Log: $LOG"
