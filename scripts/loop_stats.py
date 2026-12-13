"""Summarize the compiler-in-the-loop log (benchmarks/results.jsonl).

Every Lean edit in this repo was followed by a kernel check logged by
scripts/verify_and_log.py. This prints the statistics quoted in README.md.
"""
import collections
import json
import re
import statistics as st
import sys

PATTERNS = [
    ("unknown identifier / constant", r"[Uu]nknown (identifier|constant|tactic)|Invalid field|does not contain"),
    ("type mismatch", r"[Tt]ype mismatch|application type mismatch"),
    ("unsolved goals", r"unsolved goals"),
    ("rewrite / motive failure", r"rewrite. failed|motive is not type correct|did not find"),
    ("automation failed (simp, linarith, omega...)",
     r"simp.? made no progress|No goals|failed to prove positivity|linarith failed|positivity failed|omega could not|"
     r"nlinarith failed|failed to synthesize|decide failed"),
    ("heartbeat timeout", r"maxHeartbeats|heartbeats|deterministic\)? timeout|recursion depth"),
    ("syntax / parse", r"unexpected token|expected "),
    ("style linter", r"line length|linter"),
]


def first_error(tail):
    lines = [ln for ln in tail.splitlines()
             if "error:" in ln and "build failed" not in ln
             and "required targets" not in ln]
    # The logged tail is truncated; without an error line, classify the whole tail.
    return lines[0] if lines else tail


def main(path="benchmarks/results.jsonl"):
    runs = [json.loads(ln) for ln in open(path) if ln.strip()]
    ok = lambda r: r["success"] and not r.get("has_sorry")  # noqa: E731
    by_mod = collections.defaultdict(list)
    for r in runs:
        by_mod[r["module"]].append(r)
    tries = [next(i + 1 for i, r in enumerate(rs) if ok(r))
             for rs in by_mod.values() if any(ok(r) for r in rs)]
    days = collections.Counter(r["timestamp"][:10] for r in runs)
    secs = [r["compile_ms"] / 1000 for r in runs if r.get("compile_ms")]
    print(f"runs: {len(runs)}  ({runs[0]['timestamp'][:10]} .. {runs[-1]['timestamp'][:10]},"
          f" {len(days)} active days)")
    print(f"clean passes: {sum(map(ok, runs))} ({sum(map(ok, runs)) / len(runs):.0%})")
    print(f"modules: {len(by_mod)}, reached clean: {len(tries)}")
    print(f"tries to first clean pass: first try {sum(t == 1 for t in tries)}"
          f" ({sum(t == 1 for t in tries) / len(tries):.0%}), median {st.median(tries)},"
          f" p90 {sorted(tries)[int(0.9 * len(tries))]}, max {max(tries)}")
    print(f"kernel time: median {st.median(secs):.0f}s/run, total {sum(secs) / 3600:.1f}h")
    cats = collections.Counter()
    for r in runs:
        if r["success"]:
            continue
        e = first_error(r.get("error_tail", ""))
        cats[next((n for n, p in PATTERNS if re.search(p, e)), "other")] += 1
    total = sum(cats.values())
    print("first error of failed runs:")
    for n, c in cats.most_common():
        print(f"  {n:45s} {c:4d}  {c / total:.0%}")


if __name__ == "__main__":
    main(*sys.argv[1:])
