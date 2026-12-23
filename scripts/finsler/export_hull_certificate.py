"""Write ``GromovFillingArea/SharpSquareCount.lean``: certificates for n(n-1)/2 squares, n <= 7.

``HullCertificate.check`` in Lean accepts integer edge functions on the hull of C_{2n} with flux at
most ``D`` around every square. A flux above ``D (n(n-1)/2 - 1)`` along the cycle then forces
``n(n-1)/2`` squares. The optimal dual of ``rational_filling.py`` has large denominators, so this
script looks for a nearly optimal one with a small ``D``, by an integer program on edge orbits with
lazily generated squares. The result is checked here by brute force and again by the Lean kernel.

    python3 scripts/memguard.py --max-gb 1 -- .venv/bin/python3 \
        scripts/finsler/export_hull_certificate.py
"""

from __future__ import annotations

import sys
from pathlib import Path

import highspy
import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parent))
from rational_filling import FillingLP, separate  # noqa: E402

ROOT = Path(__file__).resolve().parents[2]
SCALE = {2: 4, 3: 2, 4: 4, 5: 2, 6: 4, 7: 16}  # D for each n
DIGITS = 88


def small_dual(n, D):
    """Integer values y on edge orbits, |y| as small as possible, square flux <= D."""
    lp, k = FillingLP(n), FillingLP(n).H.k
    want = 2 * n * (((n * (n - 1) // 2 - 1) * D) // (2 * n) + 1)
    for bound in range(want // (2 * n), 200):
        h = highspy.Highs()
        h.setOptionValue("output_flag", False)
        h.addVars(k, np.full(k, -float(bound)), np.full(k, float(bound)))
        for i in range(k):
            h.changeColIntegrality(i, highspy.HighsVarType.kInteger)
        nz = np.nonzero(lp.ob)[0]
        h.addRow(float(want), highspy.kHighsInf, len(nz), nz.astype(np.int32),
                 lp.ob[nz].astype(float))
        rows, x = set(), np.sign(lp.ob).astype(np.int64) * (want // (2 * n))
        while True:
            best, out = separate(lp.R, lp.ptr, lp.adj, lp.directed(x), D, 1 << n)
            if best <= D and rows or not out:
                return lp, x
            for _, u, m, v, m2 in sorted(out, key=lambda r: -r[0])[:600]:
                key = lp.row([int(u), int(m), int(v), int(m2)])
                if key and key not in rows:
                    rows.add(key)
                    h.addRow(-highspy.kHighsInf, float(D), len(key),
                             np.array([i for i, _ in key], np.int32),
                             np.array([float(w) for _, w in key]))
            h.run()
            if h.getModelStatus() != highspy.HighsModelStatus.kOptimal:
                break
            x = np.rint(np.array(h.getSolution().col_value)).astype(np.int64)
    raise RuntimeError(f"no dual for n={n}, D={D}")


def tables(n, D):
    """Shift s, edge table w (value + s, or s off the hull) and two-step table m."""
    lp, x = small_dual(n, D)
    N, val = 1 << n, lp.directed(x)
    s = int(abs(val).max())
    w = np.full((N, N), s, np.int64)
    w[lp.src, lp.adj] = val + s
    on = np.zeros((N, N), bool)
    on[lp.src, lp.adj] = True
    m = np.zeros((N, N), np.int64)
    for b in range(N):
        nb = np.nonzero(on[b])[0]
        m[np.ix_(nb, nb)] = np.maximum(m[np.ix_(nb, nb)], w[nb, b][:, None] + w[b, nb][None, :])
    assert (w + w.T == 2 * s).all() and (m + m.T <= D + 4 * s).all()
    B = lp.H.cycle()
    flux = int(sum(w[a, b] - s for a, b in zip(B, B[1:] + B[:1])))
    if flux < 0:
        w, m = w.T.copy(), m.T.copy()
        flux = -flux
    assert D * (n * (n - 1) // 2 - 1) < flux <= D * (n * (n - 1) // 2)
    return s, w, m, flux


def literal(name, doc, t):
    """A table as one big number, printed in hexadecimal pieces. Returns (bits, Lean source)."""
    bits = int(t.max()).bit_length()
    big = 0
    for v in reversed(t.ravel().tolist()):
        big = (big << bits) | v
    pieces = []
    while big or not pieces:
        pieces.append(f"0x{big % 16**DIGITS:x}")
        big //= 16**DIGITS
    return bits, f"/-- {doc} -/\ndef {name} : ℕ := pack [\n  " + ",\n  ".join(pieces) + "]\n"


HEAD = '''/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.HullCertificate

/-!
# The discrete filling area conjecture for cycles of length at most 14, in every genus

Every even oriented square-celled surface that fills the cycle `C_{2n}` without shortcuts has at
least `n (n - 1) / 2` squares, for `n ≤ 7` and in any genus. This is `card_ge`. The round
hemisphere attains the bound.

For each `n` the proof is a certificate for `HullCertificate.check`: an integer edge function on
the hull of the cycle, stored as one large number, whose flux is at most `D` around every square
and more than `D (n (n - 1) / 2 - 1)` along the cycle. The kernel runs the checker. For `n = 7`
the hull has `128` points and `1093` edges.

For `n = 7` integrality matters. Rational combinations of squares fill the cycle with total weight
`41 / 2 < 21` (`CalibrationGapN7.lean`), so a certificate of this kind cannot give more than
`41 / 2`; the count is then rounded up to `21`.

The tables are written by `scripts/finsler/export_hull_certificate.py`.
-/

open Finset HullCertificate

@[expose] public section

noncomputable section

namespace SharpSquareCount

/-- Joins pieces of `88` hexadecimal digits, lowest first. -/
def pack : List ℕ → ℕ
  | [] => 0
  | x :: xs => x + pack xs * 2 ^ 352

/-- Entry `(a, b)` of a `2 ^ n × 2 ^ n` table with `r` bits per entry. -/
def look (n r t a b : ℕ) : ℕ := Nat.mod (Nat.shiftRight t (r * (2 ^ n * a + b))) (2 ^ r)

'''


def main():
    out, final = [HEAD], []
    for n, D in SCALE.items():
        s, w, m, flux = tables(n, D)
        rw, sw = literal(f"w{n}", f"Edge function for `n = {n}`, shifted by `{s}`.", w)
        rm, sm = literal(f"m{n}", f"Bounds for pairs of consecutive edges, `n = {n}`.", m)
        count = n * (n - 1) // 2
        out.append(f"/-! ### `n = {n}` -/\n\n{sw}\n{sm}\n"
                   f"theorem check{n} :\n    check {n} {s} {D} (look {n} {rw} w{n}) (look {n} {rm} m{n})"
                   f" = true := by\n  decide +kernel\n\n"
                   f"theorem flux{n} : ∑ k ∈ range (2 * {n}),\n"
                   f"    ((look {n} {rw} w{n} (cyc {n} k) (cyc {n} (k + 1)) : ℤ) - ({s} : ℕ)) = {flux}"
                   f" := by\n  decide +kernel\n\n"
                   f"/-- Even oriented fillings of `C_{2*n}` have at least `{count}` squares. -/\n"
                   f"theorem card_ge_{n} (F : OrientedSquareFilling {n}) (hF : F.graph.Colorable 2)"
                   f" :\n    {count} ≤ Fintype.card F.Cell := by\n"
                   f"  have h := flux_le_of_check F (by norm_num) check{n} hF\n"
                   f"  rw [flux{n}] at h\n  omega\n\n")
        final.append((n, count))
        print(f"n={n}: D={D}, shift {s}, flux {flux} > {D * (count - 1)}, bits {rw}/{rm}", flush=True)
    out.append('''/-! ### All cases -/

/-- **The discrete filling area conjecture for cycles of length at most `14`, in every genus.** An
even oriented square-celled filling of `C_{2n}` without shortcuts has at least `n (n - 1) / 2`
squares. -/
theorem card_ge {n : ℕ} (hn : n ≤ 7) (F : OrientedSquareFilling n) (hF : F.graph.Colorable 2) :
    n * (n - 1) / 2 ≤ Fintype.card F.Cell := by
  interval_cases n
  · simp
  · simp
''' + "".join(f"  · exact card_ge_{n} F hF\n" for n, _ in final) + '''
end SharpSquareCount

end

end
''')
    text = "".join(out)
    long = [x for x in text.splitlines() if len(x) >= 100]
    assert not long, long
    (ROOT / "GromovFillingArea" / "SharpSquareCount.lean").write_text(text)
    print("wrote GromovFillingArea/SharpSquareCount.lean,", text.count("\n"), "lines")


if __name__ == "__main__":
    main()
