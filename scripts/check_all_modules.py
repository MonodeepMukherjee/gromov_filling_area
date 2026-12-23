#!/usr/bin/env python3
"""Cover every `.lean` file of the library, including ones GromovFillingArea.lean omits.

    python3 scripts/check_all_modules.py --list      # modules to check, for `lake build`
    python3 scripts/check_all_modules.py --orphans   # modules the root does not reach
    python3 scripts/check_all_modules.py --audit     # axiom audit (build the modules first)

The audit fails if any constant of any module, private ones included, depends on an axiom
other than propext, Classical.choice and Quot.sound. Modules are audited together where
possible. Files the root never imports may declare the same name twice, which Lean rejects
within one environment, so a batch that fails to import is split in half and retried.

Modules in UNVERIFIED are neither built nor audited. Every audit prints them, and fails if
the root starts to import one.
"""

from __future__ import annotations

import argparse
import re
import subprocess
import sys
import tempfile
from pathlib import Path

REPO = Path(__file__).resolve().parent.parent
ROOT = "GromovFillingArea"
IMPORT_RE = re.compile(r"^\s*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?(\S+)", re.M)

# Not kernel-verified: one monolithic `decide +kernel` each, too heavy for a 16 GB CI runner.
# See benchmarks/certified_log.md and scripts/build_n10_queue.sh.
UNVERIFIED = {
    f"{ROOT}.CertifiedZustBoxesN6M025": "superseded by CertifiedZustFastN6M025",
    f"{ROOT}.CertifiedZustBoxesN8M05": "superseded by CertifiedZustFastN8M05",
    f"{ROOT}.CertifiedZustN8Grid18": "generated from Python, never verified",
}

AUDIT = """import Lean.Util.CollectAxioms
import Lean.Elab.Command
{imports}
open Lean Elab Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for m in [{names}] do
    let some idx := env.getModuleIdx? m | throwError "AUDIT_NO_MODULE {{m}}"
    let mut n := 0
    for c in env.header.moduleData[idx.toNat]!.constNames do
      n := n + 1
      let bad := (← liftCoreM (Lean.collectAxioms c)).filter (!allowed.contains ·)
      unless bad.isEmpty do
        IO.println s!"AUDIT_BAD {{m}}: {{c}} uses {{bad.toList}}"
    IO.println s!"AUDIT_OK {{m}} {{n}}"
"""


def modules() -> dict[str, Path]:
    files = [REPO / f"{ROOT}.lean", *sorted((REPO / ROOT).rglob("*.lean"))]
    return {".".join(f.relative_to(REPO).with_suffix("").parts): f for f in files}


def orphans(mods: dict[str, Path]) -> list[str]:
    seen, stack = set(), [ROOT]
    while stack:
        m = stack.pop()
        if m in mods and m not in seen:
            seen.add(m)
            stack += IMPORT_RE.findall(mods[m].read_text(encoding="utf-8"))
    return [m for m in mods if m not in seen]


def audit(batch: list[str]) -> tuple[int, list[str]]:
    """Return (constants checked, problems) for `batch`."""
    src = AUDIT.format(imports="\n".join(f"import {m}" for m in batch),
                       names=", ".join(f"`{m}" for m in batch))
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "Audit.lean"
        path.write_text(src, encoding="utf-8")
        proc = subprocess.run(["lake", "env", "lean", str(path)], cwd=REPO,
                              capture_output=True, text=True)
    out = proc.stdout + proc.stderr
    done = dict(re.findall(r"^AUDIT_OK (\S+) (\d+)$", out, re.M))
    if proc.returncode == 0 and set(done) == set(batch):
        return sum(map(int, done.values())), re.findall(r"^AUDIT_BAD (.*)$", out, re.M)
    if len(batch) == 1:
        return 0, [f"{batch[0]}: audit did not complete\n{out[-1500:]}"]
    half = len(batch) // 2
    print(f"[SPLIT] {len(batch)} modules cannot be audited together: "
          f"{out.strip().splitlines()[0][:200] if out.strip() else 'no output'}", flush=True)
    (n1, p1), (n2, p2) = audit(batch[:half]), audit(batch[half:])
    return n1 + n2, p1 + p2


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    mode = ap.add_mutually_exclusive_group(required=True)
    for flag in ("--list", "--orphans", "--audit"):
        mode.add_argument(flag, action="store_true")
    args = ap.parse_args()
    mods = modules()
    loose = orphans(mods)
    if args.list:
        print(" ".join(m for m in mods if m not in UNVERIFIED))
        return 0
    if args.orphans:
        print("\n".join(loose))
        return 0
    total, problems = 0, []
    for m, why in UNVERIFIED.items():
        print(f"[UNVERIFIED] {m}: {why}")
        if m not in loose:
            problems.append(f"{m}: listed as UNVERIFIED but missing or imported by the library")
    checked = [m for m in mods if m not in UNVERIFIED]
    for batch in ([m for m in checked if m not in loose], [m for m in checked if m in loose]):
        if batch:
            n, p = audit(batch)
            total, problems = total + n, problems + p
    for p in problems:
        print(f"[FAIL] {p}")
    if problems:
        return 1
    print(f"[PASS] {len(checked)} of {len(mods)} modules, {total} constants: standard axioms "
          f"only. {len(loose)} modules are not reached from {ROOT}.lean.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
