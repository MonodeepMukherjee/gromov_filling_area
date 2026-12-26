"""Write the certificate modules PetrieData*.lean and PetrieCover.lean.

The depth-first enumeration below is the one of GromovFillingArea/PetrieWalk.lean, so that the
certificates of a node come in the order in which the Lean walk asks for them.  Lean checks the
certificates itself; this script is not trusted by the proof.
"""
from __future__ import annotations

import argparse
from pathlib import Path

import numpy as np
from packed import N, pack_diagonal
from table import HEAD, ROOT

# certificates per node (at most), per theorem and per module (about); the kernel keeps its
# cache for one theorem at a time, about 5 MB per certificate
NODE, THEOREM, MODULE = 80, 100, 500
TOP = 16 ** (N - 1)


def loc(y: int) -> int:
    return y if y <= 7 else y + 5


def hic(y: int) -> int:
    return y if y <= 6 else y + 5


def children(h: int, m: int, l: tuple, lo: int, hi: int):
    """The nodes visited below l when m letters are still to come after the new one."""
    for y in (l[0] - 1, l[0], l[0] + 1):
        a, b = max(lo - 1, loc(y)), min(hi + 1, hic(y))
        if y >= 0 and 14 - h <= y <= h and a <= b and a + loc(h) <= 20 + m:
            yield (y,) + l, a, b


def canonical(l: tuple) -> bool:
    top = sum(a << (4 * i) for i, a in enumerate(l))
    for w in (l, l[::-1]):
        c = sum(a << (4 * i) for i, a in enumerate(w))
        for _ in range(2 * N):
            if c > top:
                return False
            c = (c >> 4) + (14 - (c & 15)) * TOP
    return True


def nodes(h: int, l: tuple, lo: int, hi: int):
    """(list of (node, canonical words below it)) for the tree below l, small nodes merged."""
    m = N - len(l)
    if m == 0:
        return [(l, [l] if canonical(l) else [])]
    out = [t for c in children(h, m - 1, l, lo, hi) for t in nodes(h, *c)]
    if sum(len(w) for _, w in out) <= NODE:
        return [(l, [x for _, w in out for x in w])]
    return out


def entries(part, cert) -> str:
    lines = []
    for l, words in part:
        c = ",\n      ".join("0x%x" % cert[w] for w in words)
        lines.append(f"  ([{', '.join(map(str, l))}], [" + (f"\n      {c}])" if words else "])"))
    return ",\n".join(lines)


def data_module(k: int, part, cert) -> str:
    pieces = split(part, THEOREM)
    text = HEAD + f"""public import GromovFillingArea.PetrieWalk

/-!
# Certificates of the Petrie-cube calibration, part {k}

Each entry is a node of the search tree of `GromovFillingArea.PetrieWalk`: the letters of the
merged word from the first one to the last one, which is the top of the tree. It comes with the
packed diagonals of the canonical words below it, in depth-first order; the diagonal entry
`128 (e_i + 64)` is stored as the base `2¹³` digit `e_i`. -/

@[expose] public section

namespace PetrieCalibration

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

end PetrieCalibration
"""


def split(items, size: int):
    """Consecutive groups of nodes with about `size` certificates each."""
    out, cur, count = [], [], 0
    for x in items:
        cur.append(x)
        count += len(x[1])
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


def cover_module(n: int) -> str:
    imports = "".join(f"public import GromovFillingArea.PetrieData{k}\n" for k in range(n))
    alld = wrap([f"data{k}" for k in range(n)], " ++ ", "  ")
    oks = wrap([f"data{k}_ok" for k in range(n)], ", ", "  simp only [allData, List.all_append, ")
    return HEAD + imports + f"""
/-!
# The Petrie-cube calibration inequality for all admissible lists of cells

The modules `PetrieData0`, …, `PetrieData{n - 1}` hold the nodes of the eight search trees of
`GromovFillingArea.PetrieWalk` with their certificates. The kernel checks that the nodes cover the
trees (`forest_ok`) and that each node passes its walk (`allData_ok`). Hence every admissible list
of cells satisfies `Bound` (`bound_of_adm`).
-/

@[expose] public section

namespace PetrieCalibration

/-- All nodes with their certificates. -/
def allData : List (List ℕ × List ℕ) :=
{alld}

theorem allData_ok : allData.all checkNode = true := by
{oks},
    Bool.and_self]

/-- The search trees from the last letters `7, …, 14` are covered by the nodes. -/
theorem forest_ok : forest [7, 8, 9, 10, 11, 12, 13, 14] (allData.map Prod.fst) = true := by
  decide +kernel

/-- Every node satisfies its walk. -/
theorem allCov : AllCov (allData.map Prod.fst) := by
  intro l hl
  obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hl
  exact checkNode_sound (List.all_eq_true.1 allData_ok d hd)

/-- **Every admissible list of cells satisfies the calibration inequality.** -/
theorem bound_of_adm {{F : List ℕ}} (hA : Adm F) : Bound (F.map mrg) :=
  bound_of_forest allCov forest_ok hA

end PetrieCalibration
"""


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--out", type=Path, default=ROOT / "GromovFillingArea")
    out = ap.parse_args().out
    z = np.load(ROOT / "results/polyhedral/cube_n19_b7.npz")
    # the certificate lists words from their top letter on; Lean lists them the other way round
    cert = {tuple(w[::-1]): pack_diagonal(d[::-1]) for w, d in
            zip(z["words"].tolist(), z["diagonals"].tolist())}
    tree = [t for h in range(7, 15) for t in nodes(h, (h,), loc(h), hic(h))]
    assert all(w in cert for _, words in tree for w in words)
    total = sum(len(words) for _, words in tree)
    parts = split(tree, MODULE)
    print(total, "words of", len(cert), "in", len(tree), "nodes,", len(parts), "modules")
    for k, part in enumerate(parts):
        (out / f"PetrieData{k}.lean").write_text(data_module(k, part, cert))
    (out / "PetrieCover.lean").write_text(cover_module(len(parts)))


if __name__ == "__main__":
    main()
