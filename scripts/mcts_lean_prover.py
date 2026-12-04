#!/usr/bin/env python3
"""Monte Carlo Tree Search over partial Lean 4 proofs, wrapping scripts/verify_and_log.py.

A *state* is the full text of one Lean module. Its open obligations are its `sorry` holes plus
its compile errors. A *move* fills the first open hole of a declaration that still elaborates:

* a curated **decomposition** from a candidates JSON file. It replaces the hole with a tactic
  script and may insert helper lemmas before the enclosing declaration. Both may contain new
  `sorry` holes, which become subgoals deeper in the tree;
* a **portfolio** tactic (`linarith`, `positivity`, `simp`, ...) for leaf goals;
* optionally an **LLM proposal** (`--llm`, which calls `claude -p`).

Every evaluation writes the module to disk and calls `verify_and_log.verify_record`. So each
edit is compiled and logged to `benchmarks/results.jsonl`, as CLAUDE.md requires. During the
search each declaration is prefixed with Mathlib's `#count_heartbeats in` so that the build
output reports its heartbeat cost. The final file is written without the instrumentation and
verified again through the plain `verify_and_log.py` CLI.

Reward of a node (each part lies in [0, 1]):

    w_progress * (1 - obligations / root_obligations)      -- sorrys + errors removed
  + w_speed    * (1 - heartbeats(changed decls) / 200000)  -- compile cost vs the limit
  + w_reuse    * min(1, repo_helper_refs / reuse_cap)      -- reuse of GromovFillingArea lemmas

A fully closed module (0 sorry, 0 errors, build passes) earns an extra `success_bonus`.
Nodes with compile errors are dead ends: they are scored but never expanded.

Example:
  python3 scripts/mcts_lean_prover.py \\
      --module GromovFillingArea.LinearImageProjection \\
      --file GromovFillingArea/LinearImageProjection.lean \\
      --skeleton plans/mcts/LinearImageProjection.skeleton.lean \\
      --candidates plans/mcts/LinearImageProjection.candidates.json \\
      --check-axioms LinearImageProjection.sum_volume_pairProj_image_le
"""
from __future__ import annotations

import argparse
import hashlib
import io
import json
import math
import os
import random
import re
import subprocess
import sys
import tempfile
import time
from contextlib import redirect_stdout
from dataclasses import dataclass, field
from pathlib import Path

REPO = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(REPO / "scripts"))
from verify_and_log import verify_record  # noqa: E402

MAX_HEARTBEATS = 200_000
MAX_LINE = 100
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

PORTFOLIO = [
    "simp", "norm_num", "linarith", "nlinarith", "positivity", "ring", "field_simp",
    "simp_all", "aesop", "fun_prop", "measurability", "exact le_rfl", "rfl",
]

DECL_RE = re.compile(
    r"^(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable|nonrec)\s+)*"
    r"(theorem|lemma|def|abbrev|instance|structure)\b\s*([^\s:({\[]*)")
HOLE_RE = re.compile(r"\bsorry\b(?:\s*/-\s*@([\w.'#]+)\s*-/)?")
MSG_RE = re.compile(r"^(error|warning|info): ([^\n:]+\.lean):(\d+):(\d+): ?(.*)$")
HB_RE = re.compile(r"Used (\d+) heartbeats")
IDENT_RE = re.compile(r"[A-Za-z_][\w.'₀-₉]*")
FORBIDDEN_RE = re.compile(r"^\s*(axiom|admit)\b|\badmit\b|\bsorryAx\b", re.M)


# --------------------------------------------------------------------------------------------
# Lean text analysis
# --------------------------------------------------------------------------------------------

def mask_comments(text: str) -> str:
    """Blank out comments and string literals, preserving offsets and newlines."""
    out = list(text)
    i, n, depth = 0, len(text), 0
    while i < n:
        if depth == 0 and text.startswith("--", i):
            while i < n and text[i] != "\n":
                out[i] = " "
                i += 1
            continue
        if text.startswith("/-", i):
            depth += 1
            out[i] = out[i + 1] = " "
            i += 2
            continue
        if depth > 0 and text.startswith("-/", i):
            depth -= 1
            out[i] = out[i + 1] = " "
            i += 2
            continue
        if depth > 0:
            if text[i] != "\n":
                out[i] = " "
            i += 1
            continue
        if text[i] == '"':
            out[i] = " "
            i += 1
            while i < n and text[i] != '"':
                if text[i] != "\n":
                    out[i] = " "
                i += 2 if text[i] == "\\" else 1
            if i < n:
                out[i] = " "
            i += 1
            continue
        i += 1
    return "".join(out)


@dataclass
class Decl:
    name: str
    start: int        # offset of the first line of the declaration (docstring included)
    head: int         # offset of the line holding the `theorem`/`lemma`/... keyword
    end: int          # offset just past the declaration
    start_line: int   # 1-based
    end_line: int


def declarations(text: str) -> list[Decl]:
    """Top-level declarations. A declaration's span starts at its docstring/attribute lines and
    runs to the start of the next declaration."""
    masked = mask_comments(text)
    lines = text.split("\n")
    mlines = masked.split("\n")
    offs, o = [], 0
    for ln in lines:
        offs.append(o)
        o += len(ln) + 1
    heads = []
    for k, ml in enumerate(mlines):
        if ml.startswith((" ", "\t")):
            continue
        m = DECL_RE.match(ml)
        if m:
            s = k
            # Absorb directly preceding comment (docstring) and attribute lines.
            while s > 0 and lines[s - 1].strip() and (
                    not mlines[s - 1].strip() or lines[s - 1].lstrip().startswith("@[")):
                s -= 1
            heads.append((s, k, m.group(2) or f"_anon{k}"))
    decls = []
    for idx, (s, k, name) in enumerate(heads):
        e = heads[idx + 1][0] if idx + 1 < len(heads) else len(lines)
        end = offs[e] if e < len(lines) else len(text)
        decls.append(Decl(name, offs[s], offs[k], end, s + 1, e))
    return decls


@dataclass
class Hole:
    key: str          # explicit `/- @key -/` tag, else `<decl>#<ordinal>`
    start: int        # offset of `sorry`
    end: int          # offset just past the hole, tag included
    decl: str
    tactic: bool      # tactic position (else term position)
    col: int          # column of `sorry`
    line_indent: int  # indentation of the hole's line


def holes(text: str) -> list[Hole]:
    masked = mask_comments(text)
    decls = declarations(text)
    res, ordinal = [], {}
    for m in re.finditer(r"\bsorry\b", masked):
        tag = HOLE_RE.match(text, m.start())
        end = tag.end() if tag else m.end()
        decl = next((d.name for d in decls if d.start <= m.start() < d.end), "_top")
        line_start = text.rfind("\n", 0, m.start()) + 1
        before = masked[line_start:m.start()]
        stripped = before.strip()
        tactic = stripped in ("", "·", "by", "<;>") or stripped.endswith((" by", "·", "<;>"))
        k = ordinal.get(decl, 0)
        ordinal[decl] = k + 1
        key = tag.group(1) if tag and tag.group(1) else f"{decl}#{k}"
        indent = len(before) - len(before.lstrip())
        res.append(Hole(key, m.start(), end, decl, tactic, m.start() - line_start, indent))
    return res


def indent_block(script: str, col: int) -> str:
    lines = script.strip("\n").split("\n")
    return "\n".join([lines[0]] + [(" " * col + ln) if ln.strip() else "" for ln in lines[1:]])


def fill_hole(text: str, h: Hole, script: str, helpers: str = "") -> str:
    if h.tactic:
        body = indent_block(script, h.col)
    else:
        body = "by\n" + " " * (h.line_indent + 2) + indent_block(script, h.line_indent + 2)
    new = text[:h.start] + body + text[h.end:]
    if helpers.strip():
        d = next(d for d in declarations(new) if d.name == h.decl)
        new = new[:d.start] + helpers.strip("\n") + "\n\n" + new[d.start:]
    return new


def instrument(text: str) -> tuple[str, dict[int, str]]:
    """Prefix each theorem/lemma with `#count_heartbeats in`; keeps line numbers unchanged."""
    out, lines, owner = [], text.split("\n"), {}
    starts = {d.start_line: d for d in declarations(text)
              if re.search(r"\b(theorem|lemma)\b", text[d.head:d.head + 200].split("\n")[0])}
    for k, ln in enumerate(lines, 1):
        if k in starts:
            out.append("#count_heartbeats in " + ln)
            owner[k] = starts[k].name
        else:
            out.append(ln)
    return "\n".join(out), owner


# --------------------------------------------------------------------------------------------
# Compilation through verify_and_log
# --------------------------------------------------------------------------------------------

@dataclass
class Report:
    ok: bool                    # build succeeded (return code 0, no errors)
    errors: list[tuple[int, str]]
    sorries: int
    heartbeats: dict[str, int]
    ms: float
    raw_tail: str


def parse_output(out: str, rel_file: str) -> list[tuple[str, int, str]]:
    """(kind, line, body) for every message about `rel_file` in a `lake build` log."""
    msgs, cur = [], None
    for ln in out.split("\n"):
        m = MSG_RE.match(ln)
        if m:
            cur = [m.group(1), m.group(2), int(m.group(3)), m.group(5)]
            msgs.append(cur)
        elif cur is not None and not ln.startswith(("✖", "⚠", "✔", "Build", "Some required",
                                                    "- ", "error: build failed", "trace:")):
            cur[3] += "\n" + ln
    return [(k, line, body.strip()) for k, f, line, body in msgs if f.endswith(rel_file)]


def decl_texts(text: str) -> list[tuple[Decl, str]]:
    return [(d, text[d.start:d.end].strip()) for d in declarations(text)]


class Compiler:
    """Compiles module texts through `verify_record`, memoising results per declaration.

    Lean elaborates each top-level declaration against the *statements* before it, so a
    declaration's errors and heartbeats depend only on its own text. This holds here because
    moves never change statements. One build of a *composite* text, in which every open hole
    has a speculative candidate, therefore scores many future tree moves at once. The final
    clean file is rebuilt from scratch, so the cache never decides the outcome.
    """

    def __init__(self, module: str, rel_file: str, tag: str, verbose: bool):
        self.module, self.rel_file, self.tag, self.verbose = module, rel_file, tag, verbose
        self.cache_path = REPO / "benchmarks" / f"mcts_cache_{module.split('.')[-1]}.json"
        self.decl_cache: dict[str, tuple[list[str], int | None]] = {}
        if self.cache_path.exists():
            raw = json.loads(self.cache_path.read_text())
            self.decl_cache = {k: (v[0], v[1]) for k, v in raw.items()}
        self.evals = 0
        self.total_ms = 0.0

    def known(self, text: str) -> bool:
        return all(t in self.decl_cache for _, t in decl_texts(text))

    def build(self, text: str) -> None:
        inst, _ = instrument(text)
        (REPO / self.rel_file).write_text(inst)
        with redirect_stdout(io.StringIO()):
            record, out, rc = verify_record(self.module, self.rel_file, self.tag)
        self.evals += 1
        self.total_ms += record["compile_ms"]
        msgs = parse_output(out, self.rel_file)
        dts = decl_texts(text)
        per = {t: ([], None) for _, t in dts}
        attributed = False
        for kind, line, body in msgs:
            owner = next((t for d, t in dts if d.start_line <= line < d.end_line + 1), None)
            if owner is None:
                continue
            errs, hb = per[owner]
            if kind == "error":
                errs.append(body)
                attributed = True
            hm = HB_RE.search(body)
            if hm:
                hb = int(hm.group(1))
                if hb > MAX_HEARTBEATS:
                    errs.append(f"{hb} heartbeats exceed {MAX_HEARTBEATS}")
            per[owner] = (errs, hb)
        if rc != 0 and not attributed:
            # A failure we cannot localise (e.g. a broken import): poison every declaration.
            per = {t: (["build failed: " + out[-600:]], None) for t in per}
        self.decl_cache.update(per)
        self.cache_path.write_text(json.dumps(self.decl_cache))
        if self.verbose:
            nerr = sum(1 for e, _ in per.values() if e)
            print(f"    build #{self.evals}: {record['compile_ms'] / 1000:.1f}s, "
                  f"{len(per)} decls, {nerr} with errors", flush=True)
            for d, t in dts:
                if per[t][0]:
                    print(f"      ✗ {d.name}: " + per[t][0][0][:400].replace("\n", " | "))

    def __call__(self, text: str, speculate=None) -> Report:
        if not self.known(text):
            self.build(speculate(text) if speculate else text)
        if not self.known(text):
            self.build(text)
        errors, hb = [], {}
        for d, t in decl_texts(text):
            errs, h = self.decl_cache[t]
            errors.extend((d.start_line, e) for e in errs)
            if h is not None:
                hb[d.name] = h
        return Report(ok=not errors, errors=errors, sorries=len(holes(text)), heartbeats=hb,
                      ms=self.total_ms, raw_tail="")


# --------------------------------------------------------------------------------------------
# Scoring
# --------------------------------------------------------------------------------------------

def repo_helper_names(exclude: Path) -> set[str]:
    names = set()
    for p in (REPO / "GromovFillingArea").rglob("*.lean"):
        if p.resolve() == exclude.resolve():
            continue
        for m in re.finditer(r"^(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable)\s+)*"
                             r"(?:theorem|lemma|def|abbrev)\s+([^\s:({\[]+)", p.read_text(),
                             re.M):
            full = m.group(1)
            names.add(full)
            names.add(full.split(".")[-1])
    return names


@dataclass
class Move:
    hole: str
    source: str       # "curated" | "portfolio" | "llm"
    ident: str
    script: str
    helpers: str = ""

    def text(self) -> str:
        return self.helpers + "\n" + self.script


@dataclass
class Node:
    text: str
    parent: Node | None = None
    move: Move | None = None
    children: list[Node] = field(default_factory=list)
    untried: list[Move] | None = None
    visits: int = 0
    value: float = 0.0
    report: Report | None = None
    reward: float = 0.0
    parts: dict = field(default_factory=dict)

    @property
    def solved(self) -> bool:
        return bool(self.report and self.report.ok and self.report.sorries == 0)

    @property
    def dead(self) -> bool:
        return bool(self.report and (self.report.errors or not self.report.ok))


def load_candidates(path: str) -> dict[str, list[dict]]:
    """Load decomposition candidates.

    JSON: `{"holes": {key: [{"id", "proof", "helpers"}]}}`. Any other extension uses the block
    format below. `proof` is a tactic script; `helpers` are declarations inserted before the
    enclosing declaration. Both may contain `sorry /- @subkey -/` holes.

        === hole: <key> | id: <name>
        <tactic script>
        --- helpers
        <declarations>
    """
    raw = Path(path).read_text()
    if path.endswith(".json"):
        data = json.loads(raw)
        return data.get("holes", data)
    out: dict[str, list[dict]] = {}
    for block in re.split(r"^=== ", raw, flags=re.M)[1:]:
        header, _, body = block.partition("\n")
        fields = dict(part.strip().split(":", 1) for part in header.split("|"))
        fields = {k.strip(): v.strip() for k, v in fields.items()}
        proof, _, helpers = body.partition("\n--- helpers\n")
        out.setdefault(fields["hole"], []).append(
            {"id": fields.get("id", "c"), "proof": proof.strip("\n"),
             "helpers": helpers.strip("\n")})
    return out


class Search:
    def __init__(self, args):
        self.args = args
        self.rng = random.Random(args.seed)
        self.target = REPO / args.file
        self.compile = Compiler(args.module, args.file, args.tag, args.verbose)
        self.helpers = repo_helper_names(self.target)
        self.cands = load_candidates(args.candidates) if args.candidates else {}
        self.trace = open(REPO / "benchmarks" / f"mcts_{args.module.split('.')[-1]}.jsonl", "a")
        self.root_obl = 1
        self.seen: set[str] = set()
        self.t0 = time.time()

    # ---- moves -------------------------------------------------------------------------------
    def legal(self, move: Move, text: str) -> bool:
        if FORBIDDEN_RE.search(mask_comments(move.text())):
            return False
        return all(len(ln) < MAX_LINE for ln in text.split("\n"))

    def moves_for(self, node: Node) -> list[Move]:
        hs = holes(node.text)
        return self.moves_for_hole(hs[0], node, llm=True) if hs else []

    def moves_for_hole(self, h: Hole, node: Node, llm: bool = False) -> list[Move]:
        moves = []
        for i, c in enumerate(self.cands.get(h.key, [])):
            moves.append(Move(h.key, "curated", c.get("id", f"c{i}"), c["proof"],
                              c.get("helpers", "")))
        if not self.args.no_portfolio:
            for tac in PORTFOLIO:
                moves.append(Move(h.key, "portfolio", tac, tac))
        if self.args.llm and llm:
            moves.extend(self.llm_moves(node, h))
        return moves

    def llm_moves(self, node: Node, h: Hole) -> list[Move]:
        ctx = node.text[max(0, h.start - 3000):h.end + 200]
        prompt = (
            "You are filling one `sorry` in a Lean 4 + Mathlib file. Reply with JSON only: "
            '{"proof": "<tactic script>", "helpers": "<optional helper lemmas, may use sorry>"}.'
            " Never use axiom or admit. Lines under 100 chars. Reuse these repo lemmas when "
            "useful: " + ", ".join(sorted(self.helpers)[:150]) +
            f"\n\nThe hole is the first `sorry` of `{h.decl}`:\n```lean\n{ctx}\n```")
        try:
            out = subprocess.run(["claude", "-p", prompt], capture_output=True, text=True,
                                 timeout=300).stdout
            obj = json.loads(out[out.find("{"):out.rfind("}") + 1])
            return [Move(h.key, "llm", f"llm{node.visits}", obj["proof"], obj.get("helpers", ""))]
        except Exception as e:  # noqa: BLE001
            print(f"    llm proposal failed: {e}")
            return []

    def speculate(self, text: str) -> str:
        """Fill the first open hole of every declaration with its first candidate whose
        resulting declaration has not been compiled yet (the order the tree will try)."""
        comp, done = text, set()
        while True:
            pending = [h for h in holes(comp) if h.decl not in done]
            if not pending:
                return comp
            h = pending[0]
            done.add(h.decl)
            moves = self.moves_for_hole(h, Node(comp))
            if any(self.fill_is_clean(comp, h, m) for m in moves):
                continue
            for move in moves:
                new = self.apply_text(comp, move)
                if new is None:
                    continue
                dt = dict((d.name, t) for d, t in decl_texts(new))
                if dt.get(h.decl) not in self.compile.decl_cache:
                    comp = new
                    break

    def fill_is_clean(self, text: str, h: Hole, move: Move) -> bool:
        new = self.apply_text(text, move)
        if new is None:
            return False
        t = dict((d.name, t) for d, t in decl_texts(new)).get(h.decl)
        return t in self.compile.decl_cache and not self.compile.decl_cache[t][0]

    def apply(self, node: Node, move: Move) -> str | None:
        return self.apply_text(node.text, move)

    def apply_text(self, text: str, move: Move) -> str | None:
        h = next((x for x in holes(text) if x.key == move.hole), None)
        if h is None:
            return None
        new = fill_hole(text, h, move.script, move.helpers)
        return new if self.legal(move, new) else None

    # ---- evaluation --------------------------------------------------------------------------
    def score(self, node: Node) -> float:
        rep = self.compile(node.text, self.speculate)
        node.report = rep
        obl = rep.sorries + 2 * len(rep.errors)
        progress = max(0.0, 1.0 - obl / self.root_obl)
        changed = set()
        if node.move:
            changed.add(node.move.hole.split("#")[0])
            changed.update(re.findall(r"(?:theorem|lemma)\s+([^\s:({\[]+)", node.move.helpers))
        hb = [rep.heartbeats[n] for n in changed if n in rep.heartbeats]
        if rep.errors or not hb:
            speed = 0.0
        else:
            speed = max(0.0, 1.0 - max(hb) / MAX_HEARTBEATS)
        refs = set()
        if node.move:
            refs = {t for t in IDENT_RE.findall(mask_comments(node.move.text()))
                    if t in self.helpers or t.split(".")[-1] in self.helpers}
        reuse = min(1.0, len(refs) / self.args.reuse_cap)
        a = self.args
        r = a.w_progress * progress + a.w_speed * speed + a.w_reuse * reuse
        if node.solved:
            r += a.success_bonus
        node.reward = r
        node.parts = {"progress": round(progress, 3), "speed": round(speed, 3),
                      "reuse": round(reuse, 3), "heartbeats": hb, "refs": sorted(refs)}
        self.trace.write(json.dumps({
            "t": round(time.time() - self.t0, 1),
            "move": node.move and {"hole": node.move.hole, "src": node.move.source,
                                   "id": node.move.ident},
            "sorries": rep.sorries, "errors": [e[1][:300] for e in rep.errors[:3]],
            "builds": self.compile.evals, "reward": round(r, 4), **node.parts}) + "\n")
        self.trace.flush()
        return r

    # ---- MCTS --------------------------------------------------------------------------------
    def uct(self, parent: Node, child: Node) -> float:
        if child.visits == 0:
            return float("inf")
        return (child.value / child.visits
                + self.args.c_uct * math.sqrt(math.log(parent.visits + 1) / child.visits))

    def next_is_free(self, node: Node) -> bool:
        """The next untried move's result is already cached, so expanding it costs no build."""
        while node.untried:
            new = self.apply(node, node.untried[0])
            if new is not None:
                return self.compile.known(new)
            node.untried.pop(0)
        return False

    def widen_ok(self, node: Node) -> bool:
        limit = math.ceil(self.args.pw_k * (node.visits + 1) ** self.args.pw_alpha)
        return len(node.children) < limit

    def select(self, node: Node) -> Node:
        while True:
            if node.untried is None:
                node.untried = self.moves_for(node)
            live = [c for c in node.children if not c.dead]
            # Cached moves are free; a fresh build is spent on an alternative only when this node
            # has no live child (backtracking) or `--widen` asks for speed/reuse exploration.
            if node.untried and (not live or self.next_is_free(node)
                                 or (self.args.widen and self.widen_ok(node))):
                return node
            if not live:
                return node
            node = max(live, key=lambda c: self.uct(node, c))

    def expand(self, node: Node) -> Node | None:
        while node.untried:
            move = node.untried.pop(0)  # curated decompositions come first
            new = self.apply(node, move)
            if new is None or new in self.seen:  # transposition: state already in the tree
                continue
            self.seen.add(new)
            child = Node(new, parent=node, move=move)
            node.children.append(child)
            return child
        return None

    def backprop(self, node: Node, r: float):
        while node is not None:
            node.visits += 1
            node.value += r
            node = node.parent

    def mark_exhausted(self, node: Node):
        """Propagate a large penalty for a subtree that has no moves left."""
        self.backprop(node, -1.0)

    def run(self) -> Node | None:
        root = Node(Path(self.args.skeleton).read_text())
        rep = self.compile(root.text, self.speculate)
        root.report = rep
        self.root_obl = max(1, rep.sorries + 2 * len(rep.errors))
        print(f"[root] sorry={rep.sorries} errors={len(rep.errors)} "
              f"holes={[h.key for h in holes(root.text)]}", flush=True)
        if rep.errors:
            for ln, msg in rep.errors[:5]:
                print(f"  root error l{ln}: {msg[:400]}")
            print("Skeleton must elaborate (only `sorry` holes allowed). Aborting.")
            return None
        best = root
        nodes = 0
        while self.compile.evals < self.args.max_evals and nodes < self.args.max_nodes:
            if time.time() - self.t0 > self.args.time_budget:
                print("[stop] time budget exhausted")
                break
            leaf = self.select(root)
            child = self.expand(leaf)
            if child is None:
                if leaf is root:
                    print("[stop] search space exhausted")
                    break
                self.mark_exhausted(leaf)
                if leaf.parent:
                    leaf.parent.children.remove(leaf)
                continue
            r = self.score(child)
            nodes += 1
            m = child.move
            print(f"[b{self.compile.evals:2d} n{nodes:3d}] {m.hole:<34} {m.source}:{m.ident:<18} "
                  f"sorry={child.report.sorries} err={len(child.report.errors)} "
                  f"r={r:.3f} {child.parts}", flush=True)
            if child.report.errors and self.args.verbose:
                print("      " + child.report.errors[0][1][:600].replace("\n", "\n      "))
            self.backprop(child, r)
            if not child.dead and (best.dead or child.report.sorries < best.report.sorries
                                   or (child.report.sorries == best.report.sorries
                                       and r > best.reward)):
                best = child
            if child.solved:
                print(f"[solved] after {self.compile.evals} builds / {nodes} nodes, "
                      f"{time.time() - self.t0:.0f}s")
                return child
        return best


# --------------------------------------------------------------------------------------------
# Final verification
# --------------------------------------------------------------------------------------------

def check_axioms(module: str, names: list[str]) -> bool:
    src = f"import {module}\n" + "".join(f"#print axioms {n}\n" for n in names)
    with tempfile.NamedTemporaryFile("w", suffix=".lean", delete=False) as f:
        f.write(src)
    out = subprocess.run(["lake", "env", "lean", f.name], capture_output=True, text=True,
                         cwd=REPO)
    os.unlink(f.name)
    text = out.stdout + out.stderr
    print(text.strip())
    used = set(re.findall(r"[\w.]+", " ".join(re.findall(r"\[([^\]]*)\]", text))))
    bad = used - ALLOWED_AXIOMS
    if "sorryAx" in text or bad or out.returncode != 0:
        print(f"[axioms] FAIL: {sorted(bad) or 'sorryAx/compile error'}")
        return False
    print(f"[axioms] OK: only {sorted(used) or 'no axioms'}")
    return True


def main():
    ap = argparse.ArgumentParser(description=__doc__,
                                 formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--module", required=True)
    ap.add_argument("--file", required=True, help="module path, relative to the repo root")
    ap.add_argument("--skeleton", required=True, help="Lean file with `sorry` holes")
    ap.add_argument("--candidates", help="JSON: {holes: {key: [{id, proof, helpers}]}}")
    ap.add_argument("--tag", default="mcts")
    ap.add_argument("--max-evals", type=int, default=150, help="max lake builds")
    ap.add_argument("--widen", action="store_true",
                    help="also build uncached alternatives under nodes that already have a live "
                         "child (explores speed/reuse at the cost of builds)")
    ap.add_argument("--max-nodes", type=int, default=2000, help="max tree nodes scored")
    ap.add_argument("--time-budget", type=float, default=4 * 3600)
    ap.add_argument("--c-uct", type=float, default=0.7)
    ap.add_argument("--pw-k", type=float, default=1.0)
    ap.add_argument("--pw-alpha", type=float, default=0.5)
    ap.add_argument("--w-progress", type=float, default=0.6)
    ap.add_argument("--w-speed", type=float, default=0.25)
    ap.add_argument("--w-reuse", type=float, default=0.15)
    ap.add_argument("--reuse-cap", type=float, default=3.0)
    ap.add_argument("--success-bonus", type=float, default=1.0)
    ap.add_argument("--no-portfolio", action="store_true")
    ap.add_argument("--llm", action="store_true", help="also ask `claude -p` for proposals")
    ap.add_argument("--check-axioms", default="", help="comma-separated theorem names")
    ap.add_argument("--nice", type=int, default=10, help="niceness for builds (0 = off)")
    ap.add_argument("--seed", type=int, default=0)
    ap.add_argument("--verbose", action="store_true")
    args = ap.parse_args()
    os.chdir(REPO)
    if args.nice:
        os.nice(args.nice)

    search = Search(args)
    best = search.run()
    target = REPO / args.file
    if best is None:
        return 2
    target.write_text(best.text)
    path = []
    n = best
    while n.move:
        path.append(f"{n.move.hole} <- {n.move.source}:{n.move.ident}")
        n = n.parent
    print("[path]\n  " + "\n  ".join(reversed(path)))
    print(f"[final] wrote {args.file} (sorry={best.report.sorries}); verifying clean file ...")
    rc = subprocess.run([sys.executable, "scripts/verify_and_log.py", args.module, args.file,
                         args.tag]).returncode
    if rc != 0 or not best.solved:
        return 1
    if args.check_axioms:
        return 0 if check_axioms(args.module, args.check_axioms.split(",")) else 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
