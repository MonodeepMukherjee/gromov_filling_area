"""Write the certificate modules and the cover module: PetrieData*.lean and PetrieCover.lean, or
Petrie21Data/P*.lean and Petrie21Cover.lean with --n 21.

The depth-first enumeration below is the one of GromovFillingArea/PetrieWalk.lean, so that the
certificates of a node come in the order in which the Lean walk asks for them.  Lean checks the
certificates itself; this script is not trusted by the proof.
"""
from __future__ import annotations

import argparse
from pathlib import Path

import numpy as np
from packed import KERNELS
from table import HEAD, ROOT

# certificates per node (at most); the kernel keeps its cache for one theorem at a time, about
# 5 MB per certificate
NODE = 80
SIZES = {19: (100, 500), 21: (75, 900)}  # cost per theorem and per module
SEEN = {19: 10 ** 9, 21: 1200}  # words visited per node (at most)
P = KERNELS[19]
# one theorem at a time: 1.6 GB instead of 4.2 GB per module
SEQUENTIAL = "\nset_option Elab.async false\n"
INTRO = {19: """The modules `{}`, …, `{}` hold the nodes of the eight search trees of
`GromovFillingArea.PetrieWalk` with their certificates. The kernel checks that the nodes cover the
trees (`forest_ok`) and that each node passes its walk (`allData_ok`). Hence every admissible list
of cells satisfies `Bound` (`bound_of_adm`).""", 21: """The modules `{}`, …, `{}` hold the nodes of the nine search trees
of `GromovFillingArea.Petrie21Walk` with their certificates. The kernel checks that the nodes cover
the trees (`forest_ok`) and that each node passes its walk (`allData_ok`). Hence every admissible
list of cells satisfies `Bound` (`bound_of_adm`)."""}
FORMAT = {19: """the diagonal entry
`128 (e_i + 64)` is stored as the base `2¹³` digit `e_i`.""", 21: """see
`Petrie21Psd.diag` for the format."""}


def loc(y: int) -> int:
    return y if y <= P.B // 2 else y + 5


def hic(y: int) -> int:
    return y if y < P.B // 2 else y + 5


def children(h: int, m: int, l: tuple, lo: int, hi: int):
    """The nodes visited below l when m letters are still to come after the new one."""
    for y in (l[0] - 1, l[0], l[0] + 1):
        a, b = max(lo - 1, loc(y)), min(hi + 1, hic(y))
        if y >= 0 and P.B - 1 - h <= y <= h and a <= b and a + loc(h) <= P.N + 1 + m:
            yield (y,) + l, a, b


def canonical(l: tuple) -> bool:
    top = sum(a << (5 * i) for i, a in enumerate(l))
    for w in (l, l[::-1]):
        c = sum(a << (5 * i) for i, a in enumerate(w))
        for _ in range(2 * P.N):
            if c > top:
                return False
            c = (c >> 5) + ((P.B - 1 - (c & 31)) << (5 * (P.N - 1)))
    return True


def nodes(h: int, l: tuple, lo: int, hi: int):
    """List of (node, canonical words below it, number of words visited) for the tree below l,
    small nodes merged."""
    m = P.N - len(l)
    if m == 0:
        return [(l, [l] if canonical(l) else [], 1)]
    out = [t for c in children(h, m - 1, l, lo, hi) for t in nodes(h, *c)]
    seen = sum(v for _, _, v in out)
    if sum(len(w) for _, w, _ in out) <= NODE and seen <= SEEN[P.N]:
        return [(l, [x for _, w, _ in out for x in w], seen)]
    return out


def cost(x) -> float:
    """Work for a node: visiting 20 words costs as much as one certificate."""
    return len(x[1]) + (x[2] / 20 if P.N == 21 else 0)


def entries(part, cert) -> str:
    lines = []
    for l, words, _ in part:
        # long numbers move to the left, to stay below 100 characters
        c = ",\n".join(("      " if cert[w] < 1 << 340 else "  ") + "0x%x" % cert[w]
                       for w in words)
        lines.append(f"  ([{', '.join(map(str, l))}], [" + (f"\n{c}])" if words else "])"))
    return ",\n".join(lines)


def data_module(k: int, part, cert) -> str:
    pieces = split(part, SIZES[P.N][0])
    text = HEAD + f"""public import GromovFillingArea.{P.prefix}Walk

/-!
# Certificates of the Petrie-cube calibration, part {k}

Each entry is a node of the search tree of `GromovFillingArea.{P.prefix}Walk`: the letters of the
merged word from the first one to the last one, which is the top of the tree. It comes with the
packed diagonals of the canonical words below it, in depth-first order; {FORMAT[P.N]} -/
{SEQUENTIAL if P.N == 21 else ""}
@[expose] public section

namespace {P.prefix}Calibration

"""
    for q, piece in enumerate(pieces):
        text += f"""/-- Nodes of part {k}, piece {q}, with their certificates. -/
def data{k}_{q} : List (List ℕ × List ℕ) := [
{entries(piece, cert)}]

theorem data{k}_{q}_ok : data{k}_{q}.all checkNode = true := by decide +kernel

"""
    names = [f"data{k}_{q}" for q in range(len(pieces))]
    alld = wrap(names, " ++ ", "  ")
    oks = wrap([f"{x}_ok" for x in names], ", ", f"  simp only [data{k}, List.all_append, ")
    return text + f"""/-- Nodes of part {k} with their certificates. -/
def data{k} : List (List ℕ × List ℕ) :=
{alld}

/-- Every node of part {k} passes its walk. -/
theorem data{k}_ok : data{k}.all checkNode = true := by
{oks},
    Bool.and_self]

end {P.prefix}Calibration
"""


def split(items, size: int):
    """Consecutive groups of nodes of cost about `size` each."""
    out, cur, count = [], [], 0
    for x in items:
        cur.append(x)
        count += cost(x)
        if count >= size:
            out.append(cur)
            cur, count = [], 0
    return out + ([cur] if cur else [])


def wrap(items, sep: str, first: str, width: int = 92) -> str:
    lines, cur = [], first
    for i, t in enumerate(items):
        tok = t + (sep if i < len(items) - 1 else "")
        if len(cur) + len(tok) > width:
            lines.append(cur.rstrip())
            cur = "    "
        cur += tok
    return "\n".join(lines + [cur])


def data_name(k: int) -> str:
    return f"PetrieData{k}" if P.N == 19 else f"Petrie21Data/P{k:03d}"


def cover_module(n: int) -> str:
    imports = "".join(f"public import GromovFillingArea.{data_name(k)}\n".replace("/", ".")
                      for k in range(n))
    c = P.B // 2
    names, groups = [f"data{k}" for k in range(n)], ""
    if P.N == 21:  # in two levels
        parts, names = [names[i:i + 20] for i in range(0, n, 20)], []
        for g, part in enumerate(parts):
            names.append(f"group{g}")
            groups += f"""/-- Nodes with their certificates, group {g}. -/
def group{g} : List (List ℕ × List ℕ) :=
{wrap(part, " ++ ", "  ")}

theorem group{g}_ok : group{g}.all checkNode = true := by
{wrap([x + "_ok" for x in part], ", ", f"  simp only [group{g}, List.all_append, ")},
    Bool.and_self]

"""
    alld = wrap(names, " ++ ", "  ")
    oks = wrap([x + "_ok" for x in names], ", ", "  simp only [allData, List.all_append, ")
    return HEAD + imports + f"""
/-!
# The Petrie-cube calibration inequality for all admissible lists of cells

{INTRO[P.N].format(data_name(0), data_name(n - 1))}
-/

@[expose] public section

namespace {P.prefix}Calibration

{groups}/-- All nodes with their certificates. -/
def allData : List (List ℕ × List ℕ) :=
{alld}

theorem allData_ok : allData.all checkNode = true := by
{oks},
    Bool.and_self]

/-- The search trees from the last letters `{c}, …, {2 * c}` are covered by the nodes. -/
theorem forest_ok : forest [{", ".join(map(str, range(c, 2 * c + 1)))}] (allData.map Prod.fst) = true := by
  decide +kernel

/-- Every node satisfies its walk. -/
theorem allCov : AllCov (allData.map Prod.fst) := by
  intro l hl
  obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hl
  exact checkNode_sound (List.all_eq_true.1 allData_ok d hd)

/-- **Every admissible list of cells satisfies the calibration inequality.** -/
theorem bound_of_adm {{F : List ℕ}} (hA : Adm F) : Bound (F.map mrg) :=
  bound_of_forest allCov forest_ok hA

end {P.prefix}Calibration
"""


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--out", type=Path, default=ROOT / "GromovFillingArea")
    ap.add_argument("--n", type=int, choices=KERNELS, default=19)
    a = ap.parse_args()
    global P
    out, P = a.out, KERNELS[a.n]
    z = np.load(ROOT / "results/polyhedral" / P.file)
    # the certificate lists words from their top letter on; Lean lists them the other way round
    fine = z["fine"].tolist() if "fine" in z.files else [False] * len(z["words"])
    cert = {tuple(w[::-1]): P.pack_diagonal(d[::-1], f) for w, d, f in
            zip(z["words"].tolist(), z["diagonals"].tolist(), fine)}
    tree = [t for h in range(P.B // 2, P.B) for t in nodes(h, (h,), loc(h), hic(h))]
    assert all(w in cert for _, words, _ in tree for w in words)
    total = sum(len(words) for _, words, _ in tree)
    parts = split(tree, SIZES[P.N][1])
    print(total, "words of", len(cert), "in", len(tree), "nodes,", len(parts), "modules")
    (out / data_name(0)).parent.mkdir(exist_ok=True)
    for k, part in enumerate(parts):
        (out / f"{data_name(k)}.lean").write_text(data_module(k, part, cert))
    (out / f"{P.prefix}Cover.lean").write_text(cover_module(len(parts)))


if __name__ == "__main__":
    main()
