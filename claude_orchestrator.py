#!/usr/bin/env python3
"""Run src/siren_optimizer.py in a loop and ask `claude -p` for new settings when progress stalls.

Each round:

1. Run the optimizer with the current config. Results go to
   <workdir>/run_NNN/search_results.json, and the latest copy to <workdir>/search_results.json.
2. Read the result and score it by A_norm = Area * lambda^2, the scale-invariant feasible area.
3. If A_norm improved on the best valid run by more than --rel-tol, keep going. Otherwise count
   a stall. Runs are deterministic, so the next run uses a fresh seed. After --patience
   stalls in a row, consult the advisor:
     * ``claude``: ``claude -p`` with no tools (it cannot touch files or run commands), and a
       JSON schema that limits the answer to whitelisted hyperparameters and basis-term
       counts. Every value is validated and clamped to SPACE before use.
     * ``random``: a cost-free random perturbation of the same whitelist, for testing.
4. Append every run and every advisor decision to <workdir>/ledger.jsonl.

Stops on --max-runs, --max-claude-calls, --max-hours, a <workdir>/STOP file, the advisor
answering stop=true, or Ctrl-C.

Artifact guard. Disk fillings are settled: the hemisphere, with area 2 pi, is optimal
(Ivanov). Any A_norm < 2 pi therefore comes from the graph Dijkstra overestimating interior
geodesics, not from a better metric. Such runs are marked ``artifact``. They never count as
the best result or as an improvement, and the advisor is told so. Without this guard, a loop
that minimizes A_norm would reward coarse grids and high-frequency u that exploit the
discretization.

Usage:
    .venv/bin/python claude_orchestrator.py --max-runs 20 --patience 2
    .venv/bin/python claude_orchestrator.py --advisor random --max-runs 4 --steps 100   # no API
"""

from __future__ import annotations

import argparse
import json
import math
import random
import shutil
import subprocess
import sys
import time
from dataclasses import dataclass
from pathlib import Path

ROOT = Path(__file__).resolve().parent
OPTIMIZER = ROOT / "src" / "siren_optimizer.py"
TWO_PI = 2.0 * math.pi


# ---------------------------------------------------------------- search space

@dataclass(frozen=True)
class Knob:
    kind: type | tuple            # int, float, or a tuple of allowed strings
    lo: float | None = None
    hi: float | None = None
    log: bool = False             # sample on a log scale in the random advisor
    doc: str = ""


SPACE: dict[str, Knob] = {
    "n_grid": Knob(int, 16, 128, doc="lattice points per diameter; higher = less graph error"),
    "rho": Knob(float, 1.5, 4.0, doc="edge radius in lattice spacings; higher = more directions"),
    "n_sources": Knob(int, 8, 128, doc="boundary Dijkstra sources"),
    "hidden": Knob(int, 8, 256, doc="SIREN width"),
    "depth": Knob(int, 1, 6, doc="SIREN hidden layers"),
    "w0": Knob(float, 0.5, 60.0, log=True, doc="SIREN first-layer frequency"),
    "out_scale": Knob(float, 0.0, 0.5, doc="SIREN output init scale (0 = start at base)"),
    "base": Knob(("flat", "hemisphere"), doc="fixed base u0"),
    "radial_terms": Knob(int, 0, 12, doc="learnable a_k r^{2k}, k = 1..K"),
    "harmonic_terms": Knob(int, 0, 12, doc="learnable r^n (b cos n th + c sin n th), n = 1..N"),
    "steps": Knob(int, 50, 20000, log=True, doc="Adam steps"),
    "lr": Knob(float, 1e-5, 5e-2, log=True, doc="initial learning rate"),
    "lr_final": Knob(float, 1e-6, 1e-2, log=True, doc="final learning rate"),
    "mu0": Knob(float, 0.1, 1e3, log=True, doc="initial penalty weight"),
    "mu1": Knob(float, 10.0, 1e7, log=True, doc="final penalty weight"),
    "refresh": Knob(int, 1, 50, doc="Dijkstra path refresh period (steps)"),
    "seed": Knob(int, 0, 1_000_000, doc="PRNG seed"),
}


def clamp(name: str, value):
    """Validate and clamp one advisor value; raises ValueError if unusable."""
    knob = SPACE[name]
    if isinstance(knob.kind, tuple):
        if value not in knob.kind:
            raise ValueError(f"{name}={value!r} not in {knob.kind}")
        return value
    if isinstance(value, bool) or not isinstance(value, (int, float)) or not math.isfinite(value):
        raise ValueError(f"{name}={value!r} is not a finite number")
    value = min(max(value, knob.lo), knob.hi)
    return int(round(value)) if knob.kind is int else float(value)


def apply_changes(config: dict, changes: dict) -> tuple[dict, dict, list[str]]:
    new, applied, rejected = dict(config), {}, []
    for name, value in (changes or {}).items():
        if name not in SPACE:
            rejected.append(f"{name}: not a tunable knob")
            continue
        try:
            v = clamp(name, value)
        except ValueError as exc:
            rejected.append(str(exc))
            continue
        if new.get(name) != v:
            new[name] = applied[name] = v
    if new["lr_final"] > new["lr"]:
        new["lr_final"] = applied["lr_final"] = new["lr"]
    if new["mu1"] < new["mu0"]:
        new["mu1"] = applied["mu1"] = new["mu0"]
    return new, applied, rejected


def advice_schema() -> dict:
    props = {}
    for name, k in SPACE.items():
        if isinstance(k.kind, tuple):
            props[name] = {"type": "string", "enum": list(k.kind)}
        else:
            props[name] = {"type": "integer" if k.kind is int else "number",
                           "minimum": k.lo, "maximum": k.hi}
    return {
        "type": "object",
        "properties": {
            "changes": {"type": "object", "properties": props, "additionalProperties": False},
            "rationale": {"type": "string"},
            "stop": {"type": "boolean"},
        },
        "required": ["changes", "rationale", "stop"],
        "additionalProperties": False,
    }


# ---------------------------------------------------------------- running the optimizer

def run_optimizer(config: dict, out: Path, timeout: float, python: str) -> dict:
    cmd = [python, str(OPTIMIZER), "--out", str(out)]
    for name, value in config.items():
        cmd += ["--" + name.replace("_", "-"), str(value)]
    out.parent.mkdir(parents=True, exist_ok=True)
    log = out.with_suffix(".log")
    t0 = time.time()
    try:
        with open(log, "w") as fh:
            proc = subprocess.run(cmd, cwd=ROOT, stdout=fh, stderr=subprocess.STDOUT,
                                  timeout=timeout)
        status = "ok" if proc.returncode == 0 and out.exists() else f"exit {proc.returncode}"
    except subprocess.TimeoutExpired:
        status = "timeout"
    rec = {"status": status, "seconds": round(time.time() - t0, 1), "log": str(log)}
    if status == "ok":
        res = json.loads(out.read_text())
        f = res["final"]
        rec.update({
            "area": f["area"], "lambda": f["lambda"], "area_norm": f["area_norm"],
            "area_norm_over_2pi": f["area_norm_over_2pi"],
            "max_violation": f["max_violation"],
            "graph_interior_overestimate": res["graph_interior_overestimate"],
            "artifact": f["area_norm"] < TWO_PI,
            "history_tail": [{k: round(h[k], 5) for k in ("step", "area", "pen", "area_norm")}
                             for h in res["history"][-4:]],
        })
    else:
        rec["log_tail"] = log.read_text()[-1500:] if log.exists() else ""
    return rec


# ---------------------------------------------------------------- advisors

def run_summary(r: dict) -> str:
    if r["status"] != "ok":
        return f"run {r['run']}: FAILED ({r['status']}) changes={r['changes']}"
    tag = " ARTIFACT(<2pi)" if r["artifact"] else ""
    return (f"run {r['run']}: A_norm={r['area_norm']:.5f} ({r['area_norm_over_2pi']:.4f} x 2pi)"
            f"{tag} area={r['area']:.4f} lambda={r['lambda']:.4f} "
            f"graph_err={r['graph_interior_overestimate']:.2%} {r['seconds']}s "
            f"changes={r['changes']}")


def build_prompt(config: dict, runs: list[dict], best: dict | None, n_ctx: int) -> str:
    knobs = "\n".join(
        f"- {n}: {'one of ' + str(list(k.kind)) if isinstance(k.kind, tuple) else k.kind.__name__}"
        f"{'' if isinstance(k.kind, tuple) else f' in [{k.lo}, {k.hi}]'} — {k.doc}"
        for n, k in SPACE.items())
    recent = "\n".join(run_summary(r) for r in runs[-n_ctx:])
    last_failed = next((r for r in reversed(runs) if r["status"] != "ok"), None)
    fail = f"\nLast failure log tail:\n{last_failed['log_tail']}\n" if last_failed else ""
    best_txt = run_summary(best) if best else "none yet"
    return f"""You are tuning a numerical optimizer. Reply ONLY with the requested JSON.

Problem: minimize the area of a conformal metric g = e^{{2u}}|dx|^2 on the unit disk subject
to boundary distances d_g(p,q) >= d_{{S^1}}(p,q) (a filling of the circle of length 2pi).
u = base + SIREN network + optional explicit basis terms; distances come from Dijkstra on
a lattice graph with straight edges; penalty weight ramps mu0 -> mu1. Score:
A_norm = Area * lambda^2 (area of the smallest feasible rescaling); lower is better.

Ground truth you must respect: for disk fillings the round hemisphere (A_norm = 2pi =
6.28319) is provably optimal (Ivanov). Any A_norm < 2pi is a discretization artifact (the
graph overestimates interior geodesics by `graph_err`), and those runs are discarded. The
useful goal is therefore to converge to 2pi from above as tightly, quickly and robustly as
possible: smaller graph_err (finer n_grid, larger rho) makes the constraint honest; enough
steps and penalty make the metric feasible. Do not chase sub-2pi values.

Progress has stalled. Current config:
{json.dumps(config, indent=1)}

Best valid run: {best_txt}

Recent runs (oldest first):
{recent}
{fail}
Tunable knobs (others are fixed):
{knobs}

Propose `changes` (only knobs you want to change; a few at a time), a one-paragraph
`rationale`, and `stop`: true only if further tuning is unlikely to help (e.g. A_norm is
already within ~0.5% above 2pi with graph_err under ~1%)."""


def ask_claude(prompt: str, args) -> tuple[dict | None, dict]:
    cmd = ["claude", "-p", prompt, "--tools", "", "--output-format", "json",
           "--no-session-persistence", "--json-schema", json.dumps(advice_schema()),
           "--max-budget-usd", str(args.claude_budget_usd)]
    if args.model:
        cmd += ["--model", args.model]
    meta: dict = {}
    try:
        proc = subprocess.run(cmd, capture_output=True, text=True, timeout=args.claude_timeout,
                              cwd=args.workdir)
    except subprocess.TimeoutExpired:
        return None, {"error": "claude timed out"}
    try:
        out = json.loads(proc.stdout)
    except json.JSONDecodeError:
        return None, {"error": f"unparseable output (exit {proc.returncode})",
                      "stderr": proc.stderr[-1000:], "stdout": proc.stdout[-1000:]}
    meta = {"cost_usd": out.get("total_cost_usd"), "is_error": out.get("is_error")}
    advice = out.get("structured_output")
    if advice is None:
        try:
            advice = json.loads(out.get("result", ""))
        except (json.JSONDecodeError, TypeError):
            meta["error"] = "no structured output"
    return advice, meta


def ask_random(config: dict, rng: random.Random) -> dict:
    changes = {}
    for name in rng.sample(sorted(SPACE), 3):
        k = SPACE[name]
        if isinstance(k.kind, tuple):
            changes[name] = rng.choice(k.kind)
        elif k.log:
            changes[name] = math.exp(rng.uniform(math.log(max(k.lo, 1e-12)), math.log(k.hi)))
        else:
            changes[name] = rng.uniform(k.lo, k.hi)
    return {"changes": changes, "rationale": "random perturbation", "stop": False}


# ---------------------------------------------------------------- main loop

def default_config(args) -> dict:
    return {"n_grid": 48, "rho": 2.3, "n_sources": 32, "hidden": 64, "depth": 3, "w0": 5.0,
            "out_scale": 0.01, "base": "flat", "radial_terms": 0, "harmonic_terms": 0,
            "steps": args.steps, "lr": 5e-3, "lr_final": 1e-4, "mu0": 10.0, "mu1": 1e4,
            "refresh": 1, "seed": 0}


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--workdir", type=Path, default=ROOT / "orchestrator_runs")
    ap.add_argument("--config", type=Path, help="JSON file with a starting config")
    ap.add_argument("--resume", action="store_true", help="continue from <workdir>/state.json")
    ap.add_argument("--advisor", choices=["claude", "random"], default="claude")
    ap.add_argument("--model", help="model passed to `claude --model`")
    ap.add_argument("--steps", type=int, default=600, help="optimizer steps in the default config")
    ap.add_argument("--max-runs", type=int, default=30)
    ap.add_argument("--max-claude-calls", type=int, default=10)
    ap.add_argument("--max-hours", type=float, default=12.0)
    ap.add_argument("--patience", type=int, default=2, help="stalled runs before consulting")
    ap.add_argument("--rel-tol", type=float, default=1e-3, help="relative improvement threshold")
    ap.add_argument("--run-timeout", type=float, default=3600.0)
    ap.add_argument("--claude-timeout", type=float, default=600.0)
    ap.add_argument("--claude-budget-usd", type=float, default=0.5, help="cap per claude call")
    ap.add_argument("--context-runs", type=int, default=8, help="recent runs shown to claude")
    ap.add_argument("--python", default=sys.executable, help="interpreter for the optimizer")
    args = ap.parse_args()

    if args.advisor == "claude" and shutil.which("claude") is None:
        sys.exit("`claude` CLI not found on PATH (use --advisor random to test without it)")
    wd = args.workdir
    wd.mkdir(parents=True, exist_ok=True)
    ledger, state_path, stop_file = wd / "ledger.jsonl", wd / "state.json", wd / "STOP"

    def log_event(event: dict) -> None:
        with open(ledger, "a") as fh:
            fh.write(json.dumps({"time": time.strftime("%Y-%m-%dT%H:%M:%S"), **event}) + "\n")

    if args.resume and state_path.exists():
        st = json.loads(state_path.read_text())
        config, runs, best = st["config"], st["runs"], st["best"]
        stalls, calls, cost = st["stalls"], st["claude_calls"], st["claude_cost_usd"]
    else:
        config = default_config(args)
        if args.config:
            config, _, rejected = apply_changes(config, json.loads(args.config.read_text()))
            if rejected:
                sys.exit(f"invalid --config entries: {rejected}")
        runs, best, stalls, calls, cost = [], None, 0, 0, 0.0
    rng = random.Random(len(runs))
    pending_changes: dict = {}
    t_end = time.time() + 3600.0 * args.max_hours

    def save_state() -> None:
        state_path.write_text(json.dumps({
            "config": config, "runs": runs, "best": best, "stalls": stalls,
            "claude_calls": calls, "claude_cost_usd": cost}, indent=1))

    reason = "max runs reached"
    try:
        while len(runs) < args.max_runs:
            if stop_file.exists():
                reason = "STOP file"
                break
            if time.time() > t_end:
                reason = "time limit"
                break
            n = len(runs)
            out = wd / f"run_{n:03d}" / "search_results.json"
            print(f"\n=== run {n}: {json.dumps(config)}", flush=True)
            rec = {"run": n, "config": dict(config), "changes": pending_changes,
                   **run_optimizer(config, out, args.run_timeout, args.python)}
            pending_changes = {}
            runs.append(rec)
            if rec["status"] == "ok":
                shutil.copyfile(out, wd / "search_results.json")
            improved = (rec["status"] == "ok" and not rec["artifact"] and
                        (best is None or rec["area_norm"] < best["area_norm"] * (1 - args.rel_tol)))
            if improved:
                best, stalls = rec, 0
                (wd / "best.json").write_text(json.dumps(rec, indent=1))
            else:
                stalls += 1
            print(run_summary(rec) + ("  [new best]" if improved else f"  [stall {stalls}]"),
                  flush=True)
            log_event({"event": "run", **rec})
            save_state()

            if stalls < args.patience:
                # runs are deterministic: repeating a config without a new seed is wasted
                config["seed"] = pending_changes["seed"] = rng.randrange(1_000_000)
                continue
            if args.advisor == "claude":
                if calls >= args.max_claude_calls:
                    reason = "claude call budget exhausted"
                    break
                calls += 1
                advice, meta = ask_claude(build_prompt(config, runs, best, args.context_runs),
                                          args)
                cost += meta.get("cost_usd") or 0.0
            else:
                advice, meta = ask_random(config, rng), {}
            if advice is None:
                print(f"advisor failed: {meta}", flush=True)
                log_event({"event": "advice_error", **meta})
                stalls = 0                 # retry after another `patience` runs
                continue
            config, applied, rejected = apply_changes(config, advice.get("changes", {}))
            pending_changes, stalls = applied, 0
            print(f"advisor -> {applied} rejected={rejected}\n  {advice.get('rationale', '')}",
                  flush=True)
            log_event({"event": "advice", "advisor": args.advisor, "applied": applied,
                       "rejected": rejected, "rationale": advice.get("rationale"),
                       "stop": advice.get("stop"), **meta})
            save_state()
            if advice.get("stop"):
                reason = "advisor requested stop"
                break
            if not applied:
                print("advisor proposed no effective change; reseeding", flush=True)
                config["seed"] = pending_changes["seed"] = rng.randrange(1_000_000)
    except KeyboardInterrupt:
        reason = "interrupted"
    save_state()
    print(f"\nstopped: {reason}. runs={len(runs)} claude_calls={calls} cost=${cost:.2f}")
    if best:
        print("best valid: " + run_summary(best))
    print(f"ledger: {ledger}")


if __name__ == "__main__":
    main()
