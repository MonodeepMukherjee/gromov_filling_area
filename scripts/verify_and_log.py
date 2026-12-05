import fcntl, os, re, shutil, subprocess, sys, time, json
from datetime import datetime, timezone

# One `lake build` at a time on this machine: concurrent builds from several sessions (each
# Lean process maps Mathlib, ~2 GB) plus numerics drove the 8 GB host into a kernel panic on
# 2026-12-05. Every build through this script takes an exclusive lock and waits for it.
LOCK_PATH = os.path.join(".lake", "verify_and_log.lock")
# The build also runs under scripts/memguard.py, which kills it before it can exhaust RAM.
MEMGUARD = [sys.executable, os.path.join(os.path.dirname(os.path.abspath(__file__)),
                                         "memguard.py"), "--max-gb", "4", "--"]
# Resolve lake even when ~/.elan/bin is not on PATH (fresh shells after a reboot).
LAKE = shutil.which("lake") or os.path.expanduser("~/.elan/bin/lake")

# Lake prints `warning: path/File.lean:12:3: ...` (plain Lean: `path/File.lean:12:3: warning:
# ...`), also for warnings replayed from already-built dependencies; count each position once.
WARNING_RE = re.compile(r"^(?:warning: (\S+\.lean:\d+:\d+):|(\S+\.lean:\d+:\d+): warning:)",
                        re.MULTILINE)


class BuildLock:
    """Exclusive advisory lock (flock) held for the duration of one `lake build`."""

    def __enter__(self):
        os.makedirs(os.path.dirname(LOCK_PATH), exist_ok=True)
        self.f = open(LOCK_PATH, "a+")
        try:
            fcntl.flock(self.f, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError:
            print("[WAIT] another lake build holds the build lock; waiting for it",
                  file=sys.stderr, flush=True)
            fcntl.flock(self.f, fcntl.LOCK_EX)
        return self

    def __exit__(self, *exc):
        fcntl.flock(self.f, fcntl.LOCK_UN)
        self.f.close()


def count_warnings(out: str) -> int:
    return len({a or b for a, b in WARNING_RE.findall(out)})


def verify_record(module: str, file_path: str, model_tag: str = "claude-app"):
    """Build `module`, log to benchmarks/results.jsonl, return (record, output, returncode).

    Never exits; callers such as scripts/mcts_lean_prover.py use the full build output.
    Pass/fail is unchanged (errors or `sorry`); warnings are counted and reported only.
    """
    with BuildLock():
        t0 = time.time()
        proc = subprocess.run(MEMGUARD + [LAKE, "build", module], capture_output=True,
                              text=True)
        ms = round((time.time() - t0) * 1000, 1)
    out = (proc.stdout + "\n" + proc.stderr).strip()
    # Lean < 4.2x prints 'sorry'; newer toolchains print `sorry`.
    has_sorry = "declaration uses 'sorry'" in out or "declaration uses `sorry`" in out
    success = (proc.returncode == 0) and not has_sorry

    record = {
        "timestamp": datetime.now(timezone.utc).isoformat(),
        "model": model_tag,
        "module": module,
        "file": file_path,
        "success": success,
        "has_sorry": has_sorry,
        "warnings": count_warnings(out),
        "compile_ms": ms,
        "error_tail": "" if success else out[-800:]
    }
    with open("benchmarks/results.jsonl", "a") as f:
        f.write(json.dumps(record) + "\n")
    return record, out, proc.returncode


def verify(module: str, file_path: str, model_tag: str = "claude-app"):
    record, out, _ = verify_record(module, file_path, model_tag)
    success = record["success"]
    print(f"[{'PASS' if success else 'FAIL'}] {module} ({record['compile_ms']} ms, "
          f"{record['warnings']} warnings)")
    if not success:
        print(out)
        sys.exit(1)
    if record["warnings"]:
        print("\n".join(line for line in out.splitlines() if "warning:" in line))

if __name__ == "__main__":
    mod = sys.argv[1]
    fpath = sys.argv[2]
    tag = sys.argv[3] if len(sys.argv) > 3 else "claude-app"
    verify(mod, fpath, tag)
