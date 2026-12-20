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


def split(tag: str, k: int) -> list[str]:
    path = DIR / f"{STEM}{tag}.lean"
    src = path.read_text()
    first = src.index("\ntheorem ") + 1
    header, body = src[:first], src[first:]
    thms = THM.findall(body)
    blocks = [m.group(0) for m in THM.finditer(body)]
    assert thms and len(thms) == len(blocks)
    tail = body[body.index(f"theorem v{tag} "):]
    parts = []
    for i in range(0, len(blocks), k):
        name = f"{STEM}{tag}P{i // k}"
        hdr = header.replace(
            f"/-! Slice `(a0, a1) = ({tag.replace('_', ', ')})`",
            f"/-! Part {i // k} of slice `(a0, a1) = ({tag.replace('_', ', ')})`")
        (DIR / f"{name}.lean").write_text(
            hdr + "".join(blocks[i:i + k]) + "\nend CertifiedZustSplitN10M05\n")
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
