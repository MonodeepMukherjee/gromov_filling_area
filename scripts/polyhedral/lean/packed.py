"""The kernel test of GromovFillingArea/PetriePsd.lean and Petrie21Psd.lean, in Python integers.

An N x N integer matrix m is one number: sum (m_ij + 2^off) X^(N i + j), X = 2^W.  `leaf` forms
S = scale (diag(D) - A diag(1/D) A^T) from the word and its diagonal, then eliminates the
variables one by one.  Rounding errors are paid for by subtracting 2 N units from the diagonal
every time.
"""
from __future__ import annotations

from dataclasses import dataclass


@dataclass(frozen=True)
class Kernel:
    """Parameters of the kernel test for n anchors and B merged cells."""
    N: int  # anchors
    B: int  # merged cells
    cap: int  # largest sum of a diagonal
    W: int  # bits of a digit
    T: int  # bits of a reciprocal
    off: int  # log2 of the offset of a matrix entry
    rng: int  # log2 of the range of a matrix entry
    dmin: int  # least pivot
    scale: int  # factor of the Schur complement
    kbits: int  # log2 of the offset of a term
    prefix: str  # of the Lean modules
    file: str  # certificate

    def __post_init__(self):
        N, W, T = self.N, self.W, self.T
        X, XN, al = 1 << W, 1 << (W * N), (1 << (W * N * N)) - 1
        OFF, ERR = 1 << self.off, 2 * N
        Z = al // (X - 1)  # all ones
        J = (XN - 1) // (X - 1)  # ones in row 0
        JC = al // (XN - 1)  # ones in column 0
        DI = ((1 << (W * (N + 1) * N)) - 1) // (X * XN - 1)  # the identity
        FILL = J << (W * (N * N - N)) | 1 << (W * (N * N - N - 1))
        K = 1 << self.kbits
        for k, v in dict(X=X, XN=XN, Z=Z, J=J, JC=JC, DI=DI, OFF=OFF, ERR=ERR, K=K,
                         CM=(X - 1) * JC, LM=((1 << (W - T)) - 1) * Z, FD=OFF * FILL - ERR * DI,
                         HM=(X - (2 << self.rng)) * Z,
                         BASE=((OFF << T) - N * self.scale * K) * Z).items():
            object.__setattr__(self, k, v)

    # ---- packing
    def pack_table(self, WI) -> int:
        """Weights W_k(x, b) + 2^19 in 20-bit digits at place (((N - 1) x + k - 1) B + b)."""
        t = 0
        for x in range(self.B):
            for k in range(1, self.N):
                for b in range(self.B):
                    t |= int(WI[k][x][b] + O) << (20 * (((self.N - 1) * x + k - 1) * self.B + b))
        return t

    def digits(self, D, q: int, low: int, bits: int) -> int:
        """Digits D_i / q - low after spreading the slack below the cap."""
        room = (self.cap - sum(D)) // self.N
        e = [min((d + room) // q - low, (1 << bits) - 1) for d in D]
        assert min(e) >= 0
        return sum(a << (bits * i) for i, a in enumerate(e))

    def pack_diagonal(self, D, fine: bool = False) -> int:
        """n = 19: 13-bit digits.  n = 21: 11-bit digits (lowest bit 0) or 17-bit digits (1)."""
        D = [int(d) for d in D]
        if self.N == 19:
            return self.digits(D, *COARSE[19])
        return 2 * self.digits(D, *(FINE if fine else COARSE[21])) + fine

    def mat(self, table: int, word) -> int:
        """sum over i, j of (A_ij + O) X^(N i + j) for the word (c_0, ..., c_{N-1})."""
        out, N, B, X, XN = 0, self.N, self.B, self.X, self.XN
        for i in range(N - 1, -1, -1):
            s = table >> (20 * B * (N - 1) * word[i])
            row = col = 0
            for j in range(N - 1, i, -1):
                d = (s >> (20 * ((j - i - 1) * B + word[j]))) & 0xFFFFF
                row = d + X * row
                col = 2 * O - d + XN * col
            out = O + X * row + XN * col + X * XN * out
        return out

    # ---- the test
    def in_range(self, m: int) -> bool:
        return (m + (self.Z << self.rng)) & self.HM == self.OFF * self.Z

    def cross(self, c: int, r: int, o: int) -> int:
        return c * r + o * o * self.Z

    def lin(self, c: int, r: int, o: int) -> int:
        return o * (c * self.J + self.JC * r)

    def diag(self, D: int, k: int) -> int:
        q, low, bits = FINE if self.N == 21 and D & 1 else COARSE[self.N]
        return ((D >> (bits * k + (self.N == 21))) % (1 << bits) + low) * q

    def term(self, M: int, D: int, k: int) -> int:
        N, W, T, d = self.N, self.W, self.T, self.diag(D, k)
        rho = (1 << T) // d + 1
        c, r = (M >> (W * k)) & self.CM, (M >> (W * N * k)) % self.XN
        t = self.K * self.Z + (d << (T + W * (N + 1) * k)) + rho * self.cross(c, r, O) \
            - rho * self.lin(c, r, O)
        assert t >= 0
        return t

    def gram(self, M: int, D: int) -> int:
        t = self.scale * sum(self.term(M, D, k) for k in range(self.N)) + self.BASE
        return ((t >> self.T) & self.LM) - self.ERR * self.DI

    def step(self, m: int) -> int:
        c, r = m & self.CM, m % self.XN
        rho = (1 << self.T) // (m % self.X - self.OFF) + 1
        t = (m << self.T) + rho * self.lin(c, r, self.OFF) - rho * self.cross(c, r, self.OFF)
        assert t >= 0
        return ((t >> (self.T + self.W * (self.N + 1))) & self.LM) + self.FD

    def psd(self, m: int) -> bool:
        for _ in range(self.N - 1):
            if m % self.X < self.OFF + self.dmin:
                return False
            m = self.step(m)
            if not self.in_range(m):
                return False
        return m % self.X >= self.OFF + self.dmin

    def leaf(self, table: int, word, D: int) -> bool:
        if sum(self.diag(D, k) for k in range(self.N)) > self.cap:
            return False
        m = self.gram(self.mat(table, word), D)
        return self.in_range(m) and self.psd(m)


O = 1 << 19  # offset of the weights
# (unit, least entry in units, bits) of the digits of a packed diagonal
COARSE = {19: (128, 64, 13), 21: (512, 16, 11)}
FINE = (8, 1024, 17)
K19 = Kernel(19, 15, 2099804, 96, 50, 41, 25, 1 << 10, 32, 76, "Petrie",
             "cube_n19_b7.npz")
K21 = Kernel(21, 17, 2097462, 128, 62, 52, 31, 1 << 12, 1024, 88, "Petrie21",
             "cube_n21_b8_lean.npz")
KERNELS = {19: K19, 21: K21}
