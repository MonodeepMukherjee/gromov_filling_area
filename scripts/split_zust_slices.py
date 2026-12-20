"""Split an n=10 Zust slice `CertifiedZustSplitN10M05S<a0>_<a1>.lean` into part files.

Each part holds `k` of the slice's `u<a0>_<a1>_<m>` kernel-decide theorems; the slice file
keeps only `v<a0>_<a1>` and imports the parts. Smaller files keep one `lean` process under
the 8 GB RAM budget. Usage: python3 scripts/split_zust_slices.py 9_8 9_9 ... [--k 5]
"""
import argparse
import re
from pathlib import Path

DIR = Path("GromovFillingArea")
STEM = "CertifiedZustSplitN10M05S"
THM = re.compile(r"^theorem (u\d+_\d+_\d+) :\n.*?\n  decide \+kernel\n", re.M | re.S)


def fine(a0: str, a1: str, m: int) -> str:
    """`u<a0>_<a1>_<m>` via one kernel `decide` per a3 value: each declaration's kernel cache
    stays a few GB, where one `decide` over the whole `L3` exceeds 8 GB and swaps for hours."""
    p = f"{a0}_{a1}_{m}"
    x, y = int(a0), int(a1)
    st2 = abs(m - x) <= 4 and 4 <= m + x + 1 <= 36 and abs(m - y) <= 2 and 2 <= m + y + 1 <= 38
    if not st2:  # pruned: `!st2` is already `true`, so no `L3` proof is needed
        return (f"theorem u{p} :\n    (!st2 {a0} {a1} {m} || L3 {a0} {a1} {m}) = true := by\n"
                f"  decide +kernel\n")
    out = [f"theorem w{p}_{a3} :\n    (!st3 {a0} {a1} {m} {a3} || L4 {a0} {a1} {m} {a3}) = true"
           f" := by\n  decide +kernel\n" for a3 in range(20)]
    ws = [f"w{p}_{a3}" for a3 in range(20)]
    rows, cur = [], "    exacts ["
    for j, w in enumerate(ws):
        s = w + ("," if j < len(ws) - 1 else "]")
        if len(cur) + len(s) + 1 > 98:
            rows.append(cur.rstrip())
            cur = "      "
        cur += s + " " if not cur.endswith("[") else s + " "
    rows.append(cur.rstrip())
    out.append(f"theorem l{p} : L3 {a0} {a1} {m} = true :=\n"
               f"  allBelow_of_forall fun m hm => by\n    interval_cases m\n"
               f"{rows[0]}\n" + "".join(r + "\n" for r in rows[1:]))
    out.append(f"theorem u{p} :\n    (!st2 {a0} {a1} {m} || L3 {a0} {a1} {m}) = true := by\n"
               f"  rw [l{p}, Bool.or_true]\n")
    return "".join(out)


def split(tag: str, k: int) -> list[str]:
    path = DIR / f"{STEM}{tag}.lean"
    src = path.read_text()
    first = src.index("\ntheorem ") + 1
    header, body = src[:first], src[first:]
    header = re.sub(rf"public import GromovFillingArea\.{STEM}{tag}P\d+\n",
                    "", header, count=0)
    if not re.search(r"public import GromovFillingArea\.\S+\n", header):
        header = header.replace("module\n\n", "module\n\n"
                                "public import GromovFillingArea.CertifiedZustSplitN10M05S7\n")
    blocks = THM.findall(body) or [None] * 20  # already split: regenerate from indices
    tail = body[body.index(f"theorem v{tag} "):]
    parts = []
    a0, a1 = tag.split("_")
    for i in range(0, len(blocks), k):
        name = f"{STEM}{tag}P{i // k}"
        hdr = header.replace(
            f"/-! Slice `(a0, a1) = ({tag.replace('_', ', ')})`",
            f"/-! Part {i // k} of slice `(a0, a1) = ({tag.replace('_', ', ')})`")
        body_k = "".join(fine(a0, a1, m) for m in range(i, min(i + k, len(blocks))))
        (DIR / f"{name}.lean").write_text(hdr + body_k + "\nend CertifiedZustSplitN10M05\n")
        parts.append(name)
    imports = "".join(f"public import GromovFillingArea.{p}\n" for p in parts)
    new_hdr = re.sub(r"public import GromovFillingArea\.\S+\n", imports, header, count=1)
    path.write_text(new_hdr + tail)
    return parts


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("tags", nargs="+")
    ap.add_argument("--k", type=int, default=5)
    a = ap.parse_args()
    for t in a.tags:
        print(t, " ".join(split(t, a.k)))


if __name__ == "__main__":
    main()
