"""Analyse the LLM-prover / Lean-kernel loop from benchmarks/results.jsonl.

Outputs docs/readme/agent_loop.png and benchmarks/agent_loop_stats.json.
Run: .venv/bin/python3 scripts/analyze_agent_loop.py
"""
import collections
import json
import pathlib
import re

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt  # noqa: E402
import numpy as np  # noqa: E402

ROOT = pathlib.Path(__file__).resolve().parents[1]
OUT = ROOT / "docs" / "readme"

CATEGORIES = [  # (name, regex over the error tail), first match wins
    ("Hallucinated / renamed API",
     r"Unknown (identifier|constant)|Invalid field|unknown (tactic|namespace)|"
     r"does not contain|unknown attribute"),
    ("Timeout / recursion", r"\(deterministic\) timeout|maximum recursion"),
    ("Closing-tactic failure",
     r"linarith failed|omega could not|positivity|nlinarith|`simp` made no progress|"
     r"norm_num failed|`decide` (proved|failed)|ring failed|gcongr"),
    ("Rewrite / goal-shape mismatch",
     r"rewrite` failed|motive is not type correct|unsolved goals|No goals|"
     r"calc' step|Tactic `[a-zA-Z_]*` failed|Failed to rewrite|invalid `▸`"),
    ("Type / elaboration error",
     r"Type mismatch|type mismatch|Application type mismatch|failed to synthesize|"
     r"synthesize implicit|Function expected|stuck|typeclass"),
    ("Syntax / parse", r"unexpected token|expected '|unterminated"),
]


def classify(rec):
    raw = (rec.get("error_tail") or "").splitlines()
    if rec.get("has_sorry") or any(re.search(r"declaration uses .sorry", l) for l in raw):
        return "sorry left in proof"
    # only the text of error messages (an error line plus its two continuation lines)
    keep = [i for i, l in enumerate(raw) if "error" in l and "build failed" not in l]
    tail = "\n".join("\n".join(raw[i:i + 3]) for i in keep)
    for name, pat in CATEGORIES:
        if re.search(pat, tail):
            return name
    return "Log truncated / infra"


def main():
    recs = [json.loads(l) for l in open(ROOT / "benchmarks/results.jsonl") if l.strip()]
    recs.sort(key=lambda r: r["timestamp"])
    ok = [r["success"] and not r.get("has_sorry") for r in recs]
    cats = collections.Counter(classify(r) for r, g in zip(recs, ok) if not g)

    # attempts until first PASS, per module (only modules that eventually passed)
    attempts, first = collections.Counter(), {}
    for r, g in zip(recs, ok):
        m = r["module"]
        if m in first:
            continue
        attempts[m] += 1
        if g:
            first[m] = attempts[m]
    tries = np.array(list(first.values()))
    never = sorted(set(attempts) - set(first))

    stats = {
        "verifications": len(recs), "pass": int(sum(ok)), "fail": len(recs) - int(sum(ok)),
        "modules_attempted": len(attempts), "modules_proved": len(first),
        "first_try_pass_rate": round(float(np.mean(tries == 1)), 3),
        "pass_within_3": round(float(np.mean(tries <= 3)), 3),
        "median_attempts": float(np.median(tries)), "max_attempts": int(tries.max()),
        "failure_categories": dict(cats.most_common()),
        "median_compile_s": round(float(np.median(
            [r["compile_ms"] for r in recs if r.get("compile_ms")])) / 1e3, 1),
        "modules_never_passed_in_log": len(never),
    }
    (ROOT / "benchmarks/agent_loop_stats.json").write_text(json.dumps(stats, indent=2))
    print(json.dumps(stats, indent=2))

    plt.rcParams.update({"font.size": 10.5, "axes.spines.top": False,
                         "axes.spines.right": False, "figure.dpi": 160})
    fig, (a, b) = plt.subplots(1, 2, figsize=(12.5, 4.3),
                               gridspec_kw={"width_ratios": [1.25, 1]})
    names, vals = zip(*cats.most_common()[::-1])
    a.barh(names, vals, color="#c0392b", alpha=0.85)
    for y, v in enumerate(vals):
        a.text(v + 3, y, f"{v}  ({100 * v / sum(vals):.0f}%)", va="center", fontsize=9)
    a.set_title(f"Why {sum(vals)} kernel checks failed", loc="left", fontweight="bold")
    a.set_xlim(0, max(vals) * 1.25)

    hist = collections.Counter(np.minimum(tries, 10))
    xs = range(1, 11)
    b.bar(xs, [hist[x] for x in xs], color="#1f8a63")
    b.set_xticks(xs, [str(x) for x in range(1, 10)] + ["10+"])
    b.set_xlabel("kernel checks until a module first passes")
    b.set_title(f"{100 * stats['first_try_pass_rate']:.0f}% pass first try · "
                f"{100 * stats['pass_within_3']:.0f}% within 3", loc="left", fontweight="bold")
    fig.tight_layout()
    fig.savefig(OUT / "agent_loop.png", bbox_inches="tight", facecolor="white")
    print("wrote", OUT / "agent_loop.png")


if __name__ == "__main__":
    main()
