#!/usr/bin/env python3
"""`certify_zust_fast.py`, split over a chain of Lean modules (for large instances, n = 10).

The single `CertifiedZustFast<Name>` module is cut into
  * `CertifiedZustSplit<Name>Data`  -- tables, pruning tests, enumeration levels (no proofs);
  * `CertifiedZustSplit<Name>S<a0>` -- one module per first coordinate a0, importing the
    previous one: `t<a0>_<a1> : (!st1 a0 a1 || L2 a0 a1) = true` (one kernel `decide` per
    pair (a0, a1)) and `c<a0> : L1 a0 = true`;
  * `CertifiedZustSplit<Name>`      -- `chk_true`, `chk_sound`, `box_feasible`, `obj_value`,
    `fill_bound` (statements identical to `CertifiedZustFast*`).
The chain is built sequentially by `lake`, one Lean process at a time (bounded memory), and a
killed or interrupted build resumes from the last finished slice.

The expensive Python part (open-row LP, HiGHS, exact primal, Python mirror of the kernel
enumeration) runs once; the arguments of the emitter are cached in `build/certify_cache`.
Usage (under the watchdog):
    python3 scripts/memguard.py --max-gb 3 -- .venv/bin/python3 scripts/certify_zust_split.py \
        --n 10 --mesh 1/2 --name N10M05 --rows open
"""
from __future__ import annotations

import math
import os
import pickle
from fractions import Fraction as Fr
import re
import sys
import tempfile

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))


def _load_boxes():
    """Load `certify_zust_boxes` with its `obj_value` doc line broken in two (the line exceeds
    100 characters for long values `D`, `V`); the file on disk is not modified."""
    import types
    path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "certify_zust_boxes.py")
    with open(path) as fh:
        src = fh.read()
    old = "= {Vs}`, with the cell areas\n"
    assert src.count(old) == 1
    src = src.replace(old, "= {Vs}`,\n  with the cell areas\n")
    for tab in ("G", "AN"):
        old = f'"  [" + ", ".join(str(v) for v in {tab}[k][i]) + "]"'
        assert src.count(old) == 1, tab
        src = src.replace(old, f"_wrow({tab}[k][i])")
    # the intermediate boxes text is patched by `certify_zust_fast` (which re-checks lengths)
    old = '    assert not long, f"line too long: {long[0]!r}"\n    path = os.path.join(ROOT'
    assert src.count(old) == 1
    src = src.replace(old, "    path = os.path.join(ROOT")
    mod = types.ModuleType("certify_zust_boxes")
    mod.__file__ = path

    def _wrow(vals):
        lines, cur = [], "  ["
        for s in (str(v) for v in vals):
            if len(cur) + len(s) + 2 > 95:
                lines.append(cur.rstrip())
                cur = "   "
            cur += s + ", "
        return "\n".join(lines + [cur.rstrip(", ") + "]"])

    mod._wrow = _wrow
    sys.modules["certify_zust_boxes"] = mod
    exec(compile(src, path, "exec"), mod.__dict__)
    return mod


cb = _load_boxes()
import certify_zust_fast as cf  # noqa: E402  (installs emit_fast as cb.emit)

ROOT = cb.ROOT
OUT = None
FORCE = False
HALF = False
FINE = 10 ** 9


def rat_primal_int(lp, xf, Ks=(720, 5040, 10 ** 4, 10 ** 5, 10 ** 6)):
    """Integer rounding `g = floor(K x)` scaled by the worst row `R`: x = g / R is exactly
    feasible with a small denominator (the ladder of `certify_exact.rationalise_primal`
    rescales by a rational max-row and can produce 250-digit denominators)."""
    best = None
    for K in Ks:
        g = [max(0, math.floor(v * K)) for v in xf]
        R = max(sum(c * g[j] for j, c in row) for row in lp["rows"])
        x = [Fr(gi, R) for gi in g]
        V = sum(wi * xi for wi, xi in zip(lp["w"], x))
        if best is None or V > best[0]:
            best = (V, x)
    return best


cb.rationalise_primal = rat_primal_int


def wrap_names(prefix, names, width=95):
    out, line = [], prefix
    for tok in names:
        if len(line) + len(tok) + 2 > width:
            out.append(line.rstrip())
            line = "      "
        line += tok + ", "
    out.append(line.rstrip(", ") + "]")
    return "\n".join(out)


def halve(body, n, N, D):
    """Only slices `a0 < N/2` are kernel-checked; the rest follow from the reflection
    `x ↦ -x` (cells `a ↦ N-1-a`), under which `E_n` and the tests are invariant and the primal
    is invariant by construction (its orbits contain `(k, a, b) ~ (k, N-1-a, N-1-b)`)."""
    h, M, m = N // 2, N - 1, n - 1
    av = [f"a{i}" for i in range(n)]
    i0 = body.index("theorem chk_true : chk = true :=")
    i1 = body.index("theorem chk_sound")
    chkH = (f"/-- Half of the enumeration: first coordinate `a0 < {h}`. -/\n"
            f"def chkH : Bool := allBelow {h} fun a0 => L1 a0\n\n"
            "theorem chkH_true : chkH = true :=\n"
            "  allBelow_of_forall fun m hm => by\n    interval_cases m\n"
            + wrap_names("    exacts [", [f"c{a}" for a in range(h)]) + "\n\n")
    body = body[:i0] + chkH + body[i1:]
    body = cf.patch(body, f"    (h0 : a0 < {N})\n", f"    (h0 : a0 < {h})\n")
    body = cf.patch(body, "allBelow_spec chk_true a0 h0", "allBelow_spec chkH_true a0 h0")
    old = "theorem box_feasible (x : ℕ → ℝ)"
    body = cf.patch(body, old, "theorem box_feasible_lo (x : ℕ → ℝ)")
    body = cf.patch(body, f"    (hw : |x {m} + x 0| ≤ 1) (a : ℕ → ℕ) (ha : ∀ i, i ≤ {m} → a i < {N})\n",
                    f"    (hw : |x {m} + x 0| ≤ 1) (a : ℕ → ℕ) (ha : ∀ i, i ≤ {m} → a i < {N})\n"
                    f"    (h0 : a 0 < {h})\n")
    body = cf.patch(body, "    (ha 0 (by norm_num))\n", "    h0\n")
    i2 = body.index("/-- Weighted objective numerator")
    hyps = "\n    ".join(f"(h{i} : a{i} < {N})" for i in range(n))
    hn = (n + 1) // 2
    refl = (" ".join(f"({M} - a{i})" for i in range(hn)) + "\n      "
            + " ".join(f"({M} - a{i})" for i in range(hn, n)))
    reflA = (" ".join(f"({M} - a {i})" for i in range(hn)) + "\n      "
             + " ".join(f"({M} - a {i})" for i in range(hn, n)))
    plainA = " ".join(f"(a {i})" for i in range(n))
    hasA = "\n    ".join(" ".join(f"(ha {i} (by norm_num))" for i in range(s, min(s + 4, n)))
                         for s in range(0, n, 4))
    extra = f"""/-- Kernel check: the primal is invariant under the reflection
`(a, b) ↦ ({M}-a, {M}-b)` of cell pairs (i.e. `x ↦ -x`). -/
def symChk : Bool :=
  allBelow {n} fun k => allBelow {N} fun a => allBelow {N} fun b =>
    Nat.beq (G k (Nat.sub {M} a) (Nat.sub {M} b)) (G k a b)

theorem symChk_true : symChk = true := by decide +kernel

theorem G_refl (k a b : ℕ) (hk : k < {n}) (ha : a < {N}) (hb : b < {N}) :
    G k ({M} - a) ({M} - b) = G k a b :=
  Nat.eq_of_beq_eq_true
    (allBelow_spec (allBelow_spec (allBelow_spec symChk_true k hk) a ha) b hb)

theorem rowN_refl ({' '.join(av)} : ℕ)
    {hyps} :
    rowN {refl} = rowN {' '.join(av)} := by
  simp (disch := omega) only [rowN, G_refl]

/-- **Primal feasibility on `E_{n}`**: for `x ∈ E_{n}` with `x_i` in the open cell `a_i`,
the step functions satisfy Züst's constraint `∑_(i<j) F_(j-i)(x_i, x_j) ≤ 1`.  Cell tuples
with `a_0 ≥ {h}` are reduced to `box_feasible_lo` by the reflection `x ↦ -x`. -/
theorem box_feasible (x : ℕ → ℝ) (hc : ∀ m, m < {m} → |x m - x (m + 1)| ≤ 1)
    (hw : |x {m} + x 0| ≤ 1) (a : ℕ → ℕ) (ha : ∀ i, i ≤ {m} → a i < {N})
    (hx : ∀ i, i ≤ {m} → (a i : ℝ) / {N // n} - ({N // 2} : ℕ) / {N // n} < x i ∧
      x i < ((a i : ℝ) + 1) / {N // n} - ({N // 2} : ℕ) / {N // n}) :
    (rowN {plainA} : ℝ) / {D} ≤ 1 := by
  by_cases h0 : a 0 < {h}
  · exact box_feasible_lo x hc hw a ha h0 hx
  have hc2 : ∀ m, m < {m} → |(fun i => -x i) m - (fun i => -x i) (m + 1)| ≤ 1 := by
    intro m hm
    rw [show (fun i => -x i) m - (fun i => -x i) (m + 1) = -(x m - x (m + 1)) by ring,
      abs_neg]
    exact hc m hm
  have hw2 : |(fun i => -x i) {m} + (fun i => -x i) 0| ≤ 1 := by
    rw [show (fun i => -x i) {m} + (fun i => -x i) 0 = -(x {m} + x 0) by ring, abs_neg]
    exact hw
  have ha2 : ∀ i, i ≤ {m} → (fun i => {M} - a i) i < {N} := fun i hi => by
    have := ha i hi
    simp only
    omega
  have hx2 : ∀ i, i ≤ {m} →
      (((fun i => {M} - a i) i : ℕ) : ℝ) / {N // n} - ({N // 2} : ℕ) / {N // n} <
        (fun i => -x i) i ∧
      (fun i => -x i) i <
        ((((fun i => {M} - a i) i : ℕ) : ℝ) + 1) / {N // n} - ({N // 2} : ℕ) / {N // n} := by
    intro i hi
    obtain ⟨h1, h2⟩ := hx i hi
    have hai := ha i hi
    have e : ((({M} - a i : ℕ)) : ℝ) = {M} - (a i : ℝ) := by
      rw [Nat.cast_sub (by omega)]
      norm_num
    simp only [e]
    push_cast at h1 h2 ⊢
    constructor <;> linarith
  have h02 : (fun i => {M} - a i) 0 < {h} := by
    have := ha 0 (by norm_num)
    simp only
    omega
  have hl : (rowN {reflA} : ℝ) / {D} ≤ 1 :=
    box_feasible_lo (fun i => -x i) hc2 hw2 (fun i => {M} - a i) ha2 h02 hx2
  rwa [rowN_refl {plainA}
    {hasA}] at hl

"""
    return body[:i2] + extra + body[i2:]


def split(name, args):
    n, N = args[1], args[4]
    # Keep only the tests against positions 0 and i-1: on integers the chain test
    # |a_i - a_j| <= u(i-j) follows from the adjacent ones (triangle inequality), and the wrap
    # test |a_i + a_j + 1 - K| <= u(n-i+j) from the j = 0 one plus |a_j - a_0| <= u j.  The
    # surviving leaves are identical (checked: 4 882 812 for n = 10, 265 720 for n = 6, 1/4),
    # while a node costs at most 4 tests instead of 2i.  Soundness is unaffected: every test
    # kept is still proved over R in `box_feasible`.
    st = [[t for t in lst if t[0] in (0, i - 1)] for i, lst in enumerate(args[12])]
    args = args[:12] + (st,) + args[13:]
    tmp = tempfile.mkdtemp()
    os.makedirs(os.path.join(tmp, "GromovFillingArea"))
    cf.REAL_ROOT = tmp
    cf.emit_fast(name, *args[1:])
    with open(os.path.join(tmp, "GromovFillingArea", f"CertifiedZustFast{name}.lean")) as fh:
        text = fh.read()
    fast, base = f"CertifiedZustFast{name}", f"CertifiedZustSplit{name}"
    text = text.replace(fast, base)
    text = text.replace("Generated by `scripts/certify_zust_fast.py`",
                        "Generated by `scripts/certify_zust_split.py`")
    i_head = text.index("@[expose] public section\n")
    i_c0 = text.index("theorem c0 : L1 0 = true")
    i_chk = text.index("\ntheorem chk_true")
    header, data_body = text[:i_head], text[i_head:i_c0]

    def unused_params(m):  # `_`-prefix the stage-test arguments the reduced tests ignore
        sig, body = m.group(2), m.group(3)
        ps = sig.split()
        ps = [p if re.search(rf"\b{p}\b", body) else "_" + p for p in ps]
        return f"def st{m.group(1)} ({' '.join(ps)} : ℕ) : Bool :=\n{body}"
    data_body = re.sub(r"def st(\d+) \(([a0-9 ]+) : ℕ\) : Bool :=\n((?:  .*\n)+)",
                       unused_params, data_body)
    main_body = text[i_chk:]
    imports = re.findall(r"^public import .*$", header, re.M)
    lic = header[:header.index("module\n")]
    opens = "open CertifiedBoxLP CertifiedLP CertifiedBoxWalk\n"
    gdir = OUT or os.path.join(ROOT, "GromovFillingArea")
    written = []

    def write(mod, body):
        long = [ln for ln in body.splitlines() if len(ln) >= 100]
        assert not long, long[0]
        path = os.path.join(gdir, f"{mod}.lean")
        assert OUT or FORCE or not os.path.exists(path), f"refusing to overwrite {path}"
        os.makedirs(gdir, exist_ok=True)
        with open(path, "w") as fh:
            fh.write(body)
        written.append(path)

    # data module: original header (doc) + definitions
    write(f"{base}Data", header + data_body + f"end {base}\n")
    prev = f"{base}Data"
    order = []

    def preamble(prev_mod, doc):
        return [lic + "module\n", f"public import GromovFillingArea.{prev_mod}",
                "public import Mathlib.Tactic.IntervalCases\n", doc,
                "@[expose] public section\n", f"namespace {base}\n", opens,
                "set_option Elab.async false\n"]

    def uv(a0, a1):
        out = []
        for a2 in range(N):
            out.append(f"theorem u{a0}_{a1}_{a2} :\n"
                       f"    (!st2 {a0} {a1} {a2} || L3 {a0} {a1} {a2}) = true := by\n"
                       f"  decide +kernel")
        out.append(f"theorem v{a0}_{a1} : L2 {a0} {a1} = true :=\n"
                   "  allBelow_of_forall fun m hm => by\n    interval_cases m\n"
                   + wrap_names("    exacts [", [f"u{a0}_{a1}_{a2}" for a2 in range(N)]))
        return out

    for a0 in range(N // 2 if HALF else N):
        mod = f"{base}S{a0}"
        fine = a0 >= FINE
        lines = None
        tl = []
        for a1 in range(N):
            ok1 = all(cb.cc(c, a1, a0) and cb.cn(lo, hi, a1, a0) for _, c, lo, hi in st[1])
            if not ok1:
                tl.append(f"theorem t{a0}_{a1} : (!st1 {a0} {a1} || L2 {a0} {a1}) = true := by\n"
                          f"  decide +kernel")
                continue
            if fine:  # one module per (a0, a1): bounded memory per Lean process
                sub = f"{base}S{a0}_{a1}"
                body = preamble(prev, f"/-! Slice `(a0, a1) = ({a0}, {a1})` of the kernel box "
                                      f"enumeration of\n`{base}`. -/\n")
                write(sub, "\n".join(body + uv(a0, a1) + [f"\nend {base}\n"]))
                order.append(sub)
                prev = sub
            else:
                tl.extend(uv(a0, a1))
            tl.append(f"theorem t{a0}_{a1} : (!st1 {a0} {a1} || L2 {a0} {a1}) = true := by\n"
                      f"  rw [v{a0}_{a1}, Bool.or_true]")
        lines = preamble(prev,
                         f"/-! Slice `a0 = {a0}` of the kernel box enumeration of `{base}`: one "
                         "kernel\n`decide` per surviving `(a0, a1, a2)`, checked sequentially "
                         "(`Elab.async`\noff) so that only one kernel evaluation is live at a "
                         "time. -/\n") + tl
        order.append(mod)
        lines.append(f"\ntheorem c{a0} : L1 {a0} = true :=\n"
                     "  allBelow_of_forall fun m hm => by\n    interval_cases m\n"
                     + wrap_names("    exacts [", [f"t{a0}_{a1}" for a1 in range(N)]) + "\n")
        lines.append(f"end {base}\n")
        write(mod, "\n".join(lines))
        prev = mod
    if HALF:
        main_body = halve(main_body, n, N, args[6])
        for a0 in range(N // 2, N):  # stale full-mode slices of this same instance
            stale = os.path.join(gdir, f"{base}S{a0}.lean")
            if FORCE and os.path.exists(stale):
                os.remove(stale)
                print("removed", stale)
    main = (lic + "module\n\n" + f"public import GromovFillingArea.{prev}\n"
            + "\n".join(i for i in imports if "IntervalCases" in i or "Pi.Bounds" in i)
            + f"\n\n/-! Main theorems of `{base}`\n(see `{base}Data` for the description). -/\n\n"
            + f"@[expose] public section\n\nnamespace {base}\n\n" + opens + main_body)
    write(base, main)
    order.append(base)
    print("ORDER", " ".join(order))
    for p in written:
        print("wrote", p)


def main():
    a = cb.argparse.ArgumentParser()
    a.add_argument("--n", type=int, required=True)
    a.add_argument("--mesh", default="1/2")
    a.add_argument("--name", required=True)
    a.add_argument("--rows", default="open")
    a.add_argument("--out", default=None, help="output directory (default GromovFillingArea)")
    a.add_argument("--force", action="store_true",
                   help="overwrite this script's own CertifiedZustSplit<Name>* outputs")
    a.add_argument("--half", action="store_true",
                   help="kernel-check only a0 < N/2; the rest by the reflection x -> -x")
    a.add_argument("--fine-from", type=int, default=10 ** 9,
                   help="slices a0 >= this get one module per (a0, a1)")
    ns = a.parse_args()
    global OUT, FORCE, HALF, FINE
    OUT, FORCE, HALF, FINE = ns.out, ns.force, ns.half, ns.fine_from
    m = cb.Fr(ns.mesh)
    cache = os.path.join(ROOT, "build", "certify_cache",
                         f"zust_n{ns.n}_m{m.numerator}_{m.denominator}_emit_int.pkl")
    if not os.path.exists(cache):
        saved = {}
        cb.emit = lambda *args: saved.setdefault("args", args)
        sys.argv = [sys.argv[0], "--n", str(ns.n), "--mesh", ns.mesh, "--name", ns.name,
                    "--rows", ns.rows]
        cb.main()
        with open(cache, "wb") as fh:
            pickle.dump(saved["args"], fh)
    with open(cache, "rb") as fh:
        args = pickle.load(fh)
    split(ns.name, args)


if __name__ == "__main__":
    sys.exit(main())
