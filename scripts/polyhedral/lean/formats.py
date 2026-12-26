"""Prepare the n = 21 certificate of certify.py for modules.py.

    python3 scripts/polyhedral/lean/formats.py CERTIFICATE.npz OUT.npz

Every diagonal is stored with coarse digits (units of 512) where the elimination leaves a margin
with them, and with fine digits (units of 8) elsewhere.  The elimination is imitated in floating
point here; Lean does it exactly.  Prints the cap that belongs to the area bound 6.0289.
"""
import math
import sys

import numpy as np
from packed import COARSE, FINE, K21 as P

TARGET, MARGIN = 6.0289, 3000


def spread(D, q, low, bits):
    e = (D + ((P.cap - D.sum(1)) // P.N)[:, None]) // q - low
    assert e.min() >= 0
    return (np.minimum(e, (1 << bits) - 1) + low) * q


def pivots(W, words, D):
    """Least pivot of every word, with the rounding losses of the kernel test."""
    n, out = P.N, np.empty(len(words))
    iu, ju = np.triu_indices(n, 1)
    for s in range(0, len(words), 4000):
        w, d = words[s:s + 4000].astype(int), D[s:s + 4000].astype(float)
        A = np.zeros((len(w), n, n))
        A[:, iu, ju] = W[ju - iu, w[:, iu], w[:, ju]]
        A -= A.transpose(0, 2, 1)
        eye = np.eye(n)
        M = P.scale * (d[:, :, None] * eye + (A / d[:, None, :]) @ A) - (P.ERR + 1) * eye
        low = M[:, 0, 0].copy()
        for k in range(1, n):
            p = np.maximum(M[:, 0, 0], 1)[:, None, None]
            M = M[:, 1:, 1:] - M[:, 1:, :1] * M[:, :1, 1:] / p - (P.ERR + 1) * np.eye(n - k)
            low = np.minimum(low, M[:, 0, 0])
        out[s:s + 4000] = low
    return out


def main() -> None:
    z = np.load(sys.argv[1])
    cap = int(2 * (math.pi / P.N) ** 2 * int(z["objective16"]) / 16 / TARGET) // 2 * 2
    print("cap for", TARGET, "is", cap, "- packed.K21 uses", P.cap)
    assert P.cap == cap
    # the Lean words run the other way round, and so does the elimination
    words, D = z["words"][:, ::-1], z["diagonals"][:, ::-1].astype(np.int64)
    W = z["weights"].astype(float)
    fine = pivots(W, words, spread(D, *COARSE[P.N])) < P.dmin + MARGIN
    low = pivots(W, words[fine], spread(D[fine], *FINE))
    print(len(words), "classes,", fine.sum(), "with fine digits, least pivot there", low.min(),
          "- needed", P.dmin)
    np.savez_compressed(sys.argv[2], weights=z["weights"], words=z["words"], fine=fine,
                        diagonals=z["diagonals"], objective16=z["objective16"])


if __name__ == "__main__":
    main()
