"""The kernel test of GromovFillingArea/PetriePsd.lean, step by step in Python integers.

A 19 x 19 integer matrix m is one number: sum (m_ij + OFF) X^(19 i + j), X = 2^96.  `leaf` forms
S = 32 (diag(D) - A diag(1/D) A^T) from the word and its diagonal, then eliminates the variables
one by one.  Rounding errors are paid for by subtracting 38 units from the diagonal every time.
"""
from __future__ import annotations

N, B = 19, 15  # anchors, merged cells
W, T = 96, 50  # bits of a digit, bits of a reciprocal
OFF, RNG, DMIN, ERR = 1 << 41, 1 << 25, 1 << 10, 38
O = 1 << 19  # offset of the weights
CAP = 2099804  # largest sum of a diagonal that still gives area 6

X, XN = 1 << W, 1 << (W * N)
ALL = (1 << (W * N * N)) - 1
Z = ALL // (X - 1)  # all ones
J = (XN - 1) // (X - 1)  # ones in row 0
JC = ALL // (XN - 1)  # ones in column 0
DI = ((1 << (W * (N + 1) * N)) - 1) // (X * XN - 1)  # the identity
CM = (X - 1) * JC
LM = ((1 << (W - T)) - 1) * Z
FILL = J << (W * (N * N - N)) | 1 << (W * (N * N - N - 1))
FD = OFF * FILL - ERR * DI
HM = (X - 2 * RNG) * Z
K = 1 << 76
BASE = ((OFF << T) - N * 32 * K) * Z


def pack_table(WI) -> int:
    """Weights W_k(x, b) + 2^19 in 20-bit digits at place ((18 x + k - 1) 15 + b)."""
    t = 0
    for x in range(B):
        for k in range(1, N):
            for b in range(B):
                t |= int(WI[k][x][b] + O) << (20 * ((18 * x + k - 1) * B + b))
    return t


def pack_diagonal(D) -> int:
    """Digits D_i / 128 - 64 in base 2^13, after spreading the slack below CAP."""
    e = (CAP - int(sum(D))) // N
    q = [min((int(d) + e) // 128 - 64, 8191) for d in D]
    assert min(q) >= 0
    return sum(a << (13 * i) for i, a in enumerate(q))


def mat(table: int, word) -> int:
    """sum over i, j of (A_ij + O) X^(19 i + j) for the word (c_0, ..., c_18)."""
    out = 0
    for i in range(N - 1, -1, -1):
        s = table >> (5400 * word[i])
        row = col = 0
        for j in range(N - 1, i, -1):
            d = (s >> (20 * ((j - i - 1) * B + word[j]))) & 0xFFFFF
            row = d + X * row
            col = 2 * O - d + XN * col
        out = O + X * row + XN * col + X * XN * out
    return out


def in_range(m: int) -> bool:
    return (m + RNG * Z) & HM == OFF * Z


def cross(c: int, r: int, o: int) -> int:
    return c * r + o * o * Z


def lin(c: int, r: int, o: int) -> int:
    return o * (c * J + JC * r)


def diag(D: int, k: int) -> int:
    return ((D >> (13 * k)) % 8192 + 64) * 128


def term(M: int, D: int, k: int) -> int:
    d = diag(D, k)
    rho = (1 << T) // d + 1
    c, r = (M >> (W * k)) & CM, (M >> (W * N * k)) % XN
    t = K * Z + (d << (T + W * (N + 1) * k)) + rho * cross(c, r, O) - rho * lin(c, r, O)
    assert t >= 0
    return t


def gram(M: int, D: int) -> int:
    t = 32 * sum(term(M, D, k) for k in range(N)) + BASE
    return ((t >> T) & LM) - ERR * DI


def step(m: int) -> int:
    c, r = m & CM, m % XN
    rho = (1 << T) // (m % X - OFF) + 1
    t = (m << T) + rho * lin(c, r, OFF) - rho * cross(c, r, OFF)
    assert t >= 0
    return ((t >> (T + W * (N + 1))) & LM) + FD


def psd(m: int) -> bool:
    for _ in range(N - 1):
        if m % X < OFF + DMIN:
            return False
        m = step(m)
        if not in_range(m):
            return False
    return m % X >= OFF + DMIN


def leaf(table: int, word, D: int) -> bool:
    if sum(diag(D, k) for k in range(N)) > CAP:
        return False
    m = gram(mat(table, word), D)
    return in_range(m) and psd(m)
