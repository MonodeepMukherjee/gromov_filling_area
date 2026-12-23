#!/usr/bin/env bash
# Runs once when the dev container is created: Lean toolchain, Python venv, Mathlib cache.
set -euo pipefail
cd "$(dirname "$0")/.."

# elan reads the Lean version from `lean-toolchain`, so no version is repeated here.
export PATH="$HOME/.elan/bin:$PATH"
if ! command -v elan >/dev/null; then
  curl --retry 3 -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh \
    -o /tmp/elan-init.sh
  sh /tmp/elan-init.sh -y --default-toolchain none
  rm -f /tmp/elan-init.sh
fi
lake --version   # installs the pinned toolchain on first use

# The README and CLAUDE.md call `.venv/bin/python3`.
python3 -m venv .venv
.venv/bin/python3 -m pip install --quiet --upgrade pip
.venv/bin/python3 -m pip install --quiet -r requirements.txt

lake exe cache get
echo "Ready. Try: bash scripts/verify_headline.sh"
