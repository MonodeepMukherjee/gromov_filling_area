import fcntl, os, re, shutil, subprocess, sys, time, json
from datetime import datetime, timezone

# One `lake build` at a time on this machine: concurrent builds from several sessions (each
# Lean process maps Mathlib, ~2 GB) plus numerics drove the 8 GB host into a kernel panic on
# 2026-12-05. Every build through this script takes an exclusive lock and waits for it.
LOCK_PATH = os.path.join(".lake", "verify_and_log.lock")
# The build also runs under scripts/memguard.py, which kills it before it can exhaust RAM.
# The default cap is 5 GB, right for the 8 GB host. On a machine with more RAM, raise it for one run with
# VERIFY_MAX_GB=8 python3 scripts/verify_and_log.py ...
MAX_GB = os.environ.get("VERIFY_MAX_GB") or "5"
MEMGUARD = [sys.executable, os.path.join(os.path.dirname(os.path.abspath(__file__)),
                                         "memguard.py"), "--max-gb", MAX_GB, "--"]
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


def count_warnings(out: str, file_path: str = "") -> int:
    """Distinct warning positions, only in `file_path` when given (not replayed deps)."""
    target = os.path.normpath(file_path) if file_path else ""
    hits = {a or b for a, b in WARNING_RE.findall(out)}
    if target:
        hits = {h for h in hits if os.path.normpath(h.rsplit(":", 2)[0]).endswith(target)}
    return len(hits)


# ---------------------------------------------------------------------------------------
# Strict checks (on by default for every caller).
# 1. Axiom audit: every constant defined in the module may depend only on Lean's three
#    standard axioms. Catches `axiom`, `sorry` (sorryAx) inherited through imports,
#    `native_decide` (Lean.ofReduceBool) and macro-hidden `admit`.
# 2. Source rules from CLAUDE.md: `module` header, `@[expose] public section`, lines
#    under 100 chars, no `axiom`/`admit` tokens.
# 3. Module name must match the file path.
# ---------------------------------------------------------------------------------------
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
MAX_LINE = 100

AUDIT_TEMPLATE = """import {module}
import Lean.Util.CollectAxioms
import Lean.Elab.Command
open Lean Elab Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  let some idx := env.getModuleIdx? `{module} | throwError "AUDIT_NO_MODULE"
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut n : Nat := 0
  for c in env.header.moduleData[idx.toNat]!.constNames do
    n := n + 1
    let axs ← liftCoreM (Lean.collectAxioms c)
    let bad := axs.filter (fun a => !allowed.contains a)
    unless bad.isEmpty do
      logInfo m!"AUDIT_BAD {{c}} {{bad.toList}}"
  logInfo m!"AUDIT_OK {{n}}"
"""


def strip_comments(src: str) -> str:
    """Remove Lean block (nested) and line comments and string literals."""
    out, i, depth, n = [], 0, 0, len(src)
    while i < n:
        if src.startswith("/-", i):
            depth += 1; i += 2; continue
        if depth and src.startswith("-/", i):
            depth -= 1; i += 2; continue
        if depth:
            out.append("\n" if src[i] == "\n" else " "); i += 1; continue
        if src.startswith("--", i):
            j = src.find("\n", i)
            i = n if j < 0 else j
            continue
        if src[i] == '"':
            j = i + 1
            while j < n and src[j] != '"':
                j += 2 if src[j] == "\\" else 1
            out.append('""'); i = j + 1; continue
        out.append(src[i]); i += 1
    return "".join(out)


def source_issues(module: str, file_path: str) -> list:
    issues = []
    expected = module.replace(".", "/") + ".lean"
    if os.path.normpath(file_path) != os.path.normpath(expected):
        issues.append(f"module/file mismatch: {module} builds {expected}, not {file_path}")
    try:
        src = open(file_path, encoding="utf-8").read()
    except OSError as e:
        return issues + [f"cannot read {file_path}: {e}"]
    for k, line in enumerate(src.splitlines(), 1):
        if len(line) > MAX_LINE - 1:
            issues.append(f"{file_path}:{k}: line has {len(line)} chars (limit < {MAX_LINE})")
    code = strip_comments(src)
    first = next((l.strip() for l in code.splitlines() if l.strip()), "")
    if first != "module":
        issues.append(f"{file_path}: first command must be `module`, found `{first[:40]}`")
    # Import-only aggregator files (e.g. the root GromovFillingArea.lean) declare nothing,
    # so they need no exposed section.
    import_only = all(
        re.match(r"(module|(public\s+)?import\s)", l.strip())
        for l in code.splitlines() if l.strip()
    )
    if not import_only and not re.search(r"@\[expose\]\s+public\s+section", code):
        issues.append(f"{file_path}: missing `@[expose] public section`")
    for k, line in enumerate(code.splitlines(), 1):
        for tok in ("axiom", "admit"):
            if re.search(rf"(?<![\w.']){tok}(?![\w'])", line):
                issues.append(f"{file_path}:{k}: forbidden `{tok}`")
    return issues


def axiom_audit(module: str) -> tuple:
    """Return (issues, n_constants, raw_output). Caller must hold the build lock."""
    scratch = os.path.join(".lake", "axiom_audit", module.replace(".", "_") + ".lean")
    os.makedirs(os.path.dirname(scratch), exist_ok=True)
    with open(scratch, "w") as f:
        f.write(AUDIT_TEMPLATE.format(module=module))
    proc = subprocess.run(MEMGUARD + [LAKE, "env", "lean", scratch], capture_output=True,
                          text=True)
    out = (proc.stdout + "\n" + proc.stderr).strip()
    issues = [f"axiom audit: {m}" for m in re.findall(r"AUDIT_BAD (.*)", out)]
    ok = re.search(r"AUDIT_OK (\d+)", out)
    if proc.returncode != 0 or not ok:
        issues.append("axiom audit did not complete:\n" + out[-800:])
    return issues, int(ok.group(1)) if ok else 0, out


def git_head() -> str:
    try:
        return subprocess.run(["git", "rev-parse", "--short", "HEAD"], capture_output=True,
                              text=True).stdout.strip()
    except OSError:
        return ""


def verify_record(module: str, file_path: str, model_tag: str = "claude-app"):
    """Build `module`, log to benchmarks/results.jsonl, return (record, output, returncode).

    Never exits; callers such as scripts/mcts_lean_prover.py use the full build output.
    Fails on build errors, `sorry`, non-standard axioms, or CLAUDE.md source-rule
    violations; warnings (in the target file only) are counted and reported only.
    """
    src_issues = source_issues(module, file_path)
    audit_issues, n_consts = [], 0
    with BuildLock():
        t0 = time.time()
        proc = subprocess.run(MEMGUARD + [LAKE, "build", module], capture_output=True,
                              text=True)
        ms = round((time.time() - t0) * 1000, 1)
        if proc.returncode == 0:
            audit_issues, n_consts, _ = axiom_audit(module)
    out = (proc.stdout + "\n" + proc.stderr).strip()
    # Lean < 4.2x prints 'sorry'; newer toolchains print `sorry`.
    has_sorry = "declaration uses 'sorry'" in out or "declaration uses `sorry`" in out
    has_sorry = has_sorry or any("sorryAx" in i for i in audit_issues)
    issues = src_issues + audit_issues
    if issues:
        out += "\n\n[STRICT] " + "\n[STRICT] ".join(issues)
    success = (proc.returncode == 0) and not has_sorry and not issues

    record = {
        "timestamp": datetime.now(timezone.utc).isoformat(),
        "model": model_tag,
        "module": module,
        "file": file_path,
        "success": success,
        "has_sorry": has_sorry,
        "warnings": count_warnings(out, file_path),
        "compile_ms": ms,
        "commit": git_head(),
        "strict": {"source_issues": len(src_issues), "axiom_issues": len(audit_issues),
                   "constants_audited": n_consts},
        "error_tail": "" if success else out[-800:]
    }
    with open("benchmarks/results.jsonl", "a") as f:
        f.write(json.dumps(record) + "\n")
    return record, out, proc.returncode


def verify(module: str, file_path: str, model_tag: str = "claude-app"):
    record, out, _ = verify_record(module, file_path, model_tag)
    success = record["success"]
    print(f"[{'PASS' if success else 'FAIL'}] {module} ({record['compile_ms']} ms, "
          f"{record['warnings']} warnings, "
          f"{record['strict']['constants_audited']} constants axiom-audited)")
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
