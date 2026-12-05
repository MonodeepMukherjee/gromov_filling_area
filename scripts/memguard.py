#!/usr/bin/env python3
"""Run a command under a RAM watchdog so it cannot panic this 8 GB Mac.

macOS ignores ``ulimit -v``, and two numerics workers at ~5 GB each caused the kernel
panics (watchdog timeouts) of 2026-12-05 21:43 and 22:30. This wrapper polls the
command's whole process tree and kills it (SIGTERM, then SIGKILL) when either

* the tree's total resident memory exceeds ``--max-gb`` (default 3), or
* the system's available memory (``kern.memorystatus_level``, in percent) drops below
  ``--min-free-pct`` (default 8) for two polls in a row.

No dependencies beyond the standard library and ``ps``/``sysctl``.

    python3 scripts/memguard.py --max-gb 3 -- .venv/bin/python3 scripts/foo.py --workers 2

Exit status: the command's own, or 137 when memguard killed it (reason on stderr).
"""

from __future__ import annotations

import argparse
import os
import signal
import subprocess
import sys
import time

KILLED = 137


def tree_rss_bytes(root: int) -> int:
    """Total RSS of ``root`` and all its descendants."""
    out = subprocess.run(["ps", "-axo", "pid=,ppid=,rss="], capture_output=True,
                         text=True).stdout
    kids: dict[int, list[int]] = {}
    rss: dict[int, int] = {}
    for line in out.splitlines():
        parts = line.split()
        if len(parts) != 3:
            continue
        pid, ppid, kb = map(int, parts)
        kids.setdefault(ppid, []).append(pid)
        rss[pid] = kb
    total, stack, seen = 0, [root], set()
    while stack:
        p = stack.pop()
        if p in seen:
            continue
        seen.add(p)
        total += rss.get(p, 0)
        stack.extend(kids.get(p, []))
    return total * 1024


def free_pct() -> int:
    """Percent of memory available to processes (100 = none used); 100 if unknown."""
    try:
        out = subprocess.run(["sysctl", "-n", "kern.memorystatus_level"],
                             capture_output=True, text=True).stdout
        return int(out.strip())
    except (OSError, ValueError):
        return 100


def kill_tree(proc: subprocess.Popen) -> None:
    try:
        os.killpg(proc.pid, signal.SIGTERM)
    except ProcessLookupError:
        return
    try:
        proc.wait(timeout=5)
    except subprocess.TimeoutExpired:
        try:
            os.killpg(proc.pid, signal.SIGKILL)
        except ProcessLookupError:
            pass
        proc.wait()


def run(cmd: list[str], max_gb: float, min_free: int, poll: float) -> int:
    limit = int(max_gb * (1 << 30))
    # Own process group, so the kill reaches worker pools and grandchildren too.
    proc = subprocess.Popen(cmd, start_new_session=True)
    low_polls = peak = 0
    try:
        while proc.poll() is None:
            time.sleep(poll)
            used = tree_rss_bytes(proc.pid)
            peak = max(peak, used)
            low_polls = low_polls + 1 if free_pct() < min_free else 0
            reason = None
            if used > limit:
                reason = f"process tree uses {used / 2**30:.2f} GB > --max-gb {max_gb}"
            elif low_polls >= 2:
                reason = f"system free memory below {min_free}%"
            if reason:
                print(f"[memguard] killing {cmd[0]}: {reason}", file=sys.stderr, flush=True)
                kill_tree(proc)
                return KILLED
    except KeyboardInterrupt:
        kill_tree(proc)
        raise
    if os.environ.get("MEMGUARD_VERBOSE"):
        print(f"[memguard] peak tree RSS {peak / 2**30:.2f} GB", file=sys.stderr)
    rc = proc.returncode
    return 128 - rc if rc < 0 else rc  # killed by signal N -> 128 + N


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--max-gb", type=float, default=3.0)
    ap.add_argument("--min-free-pct", type=int, default=8)
    ap.add_argument("--poll", type=float, default=1.0)
    ap.add_argument("cmd", nargs=argparse.REMAINDER)
    a = ap.parse_args()
    cmd = a.cmd[1:] if a.cmd[:1] == ["--"] else a.cmd
    if not cmd:
        ap.error("no command given")
    sys.exit(run(cmd, a.max_gb, a.min_free_pct, a.poll))


if __name__ == "__main__":
    main()
