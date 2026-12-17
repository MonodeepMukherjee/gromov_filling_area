import os, json, time, numpy as np, matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from scipy.sparse import coo_matrix
from scipy.sparse.linalg import spsolve
from scipy.linalg import eigh

def steklov_schur(g=2, nx=52, ny=38):
    X, Y = np.meshgrid(np.linspace(-1.4, 1.4, nx), np.linspace(-1.0, 1.0, ny))
    V = np.column_stack([X.ravel(), Y.ravel()])
    idx = np.arange(nx * ny).reshape(ny, nx)
    i0, i1, j0, j1 = idx[:-1, :-1], idx[:-1, 1:], idx[1:, :-1], idx[1:, 1:]
    F = np.vstack([np.column_stack([i0.ravel(), i1.ravel(), j1.ravel()]), np.column_stack([i0.ravel(), j1.ravel(), j0.ravel()])])
    p = np.arange(len(V))
    if g >= 1:
        for h in range(g):
            c0 = 7 + h * max(9, (nx - 16) // max(g, 1))
            for c in range(c0, min(nx - 7, c0 + 5)): p[idx[ny - 5, c]] = idx[4, c]
    F = p[F]
    F = F[(F[:, 0] != F[:, 1]) & (F[:, 1] != F[:, 2]) & (F[:, 2] != F[:, 0])]
    seen, bnd_u = set(), []
    for n in p[np.concatenate([idx[0, :], idx[1:-1, -1], idx[-1, ::-1], idx[-2:0:-1, 0]])]:
        if int(n) not in seen: seen.add(int(n)); bnd_u.append(int(n))
    bn = np.array(bnd_u, dtype=int)
    v0, v1, v2 = V[F[:, 0]], V[F[:, 1]], V[F[:, 2]]
    e0, e1, e2 = v2 - v1, v0 - v2, v1 - v0
    da = np.abs(e2[:, 0] * e1[:, 1] - e2[:, 1] * e1[:, 0])
    cot = lambda a, b: np.sum(a * b, 1) / np.maximum(da, 1e-12)
    w = 0.5 * np.vstack([cot(-e2, e1), cot(-e0, e2), cot(-e1, e0)])
    I, J = np.vstack([F[:, 0], F[:, 1], F[:, 2]]), np.vstack([F[:, 1], F[:, 2], F[:, 0]])
    L = coo_matrix((np.concatenate([w.ravel(), w.ravel(), -w.ravel(), -w.ravel()]),
                    (np.concatenate([I.ravel(), J.ravel(), I.ravel(), J.ravel()]),
                     np.concatenate([I.ravel(), J.ravel(), J.ravel(), I.ravel()]))), shape=(len(V), len(V))).tocsc()
    is_b = np.zeros(len(V), dtype=bool); is_b[bn] = True
    inodes = np.where((~is_b) & (np.asarray(L.diagonal()) > 1e-11))[0]
    L_BB, L_BI, L_II = L[bn][:, bn].toarray(), L[bn][:, inodes].toarray(), L[inodes][:, inodes]
    DtN = L_BB - L_BI @ spsolve(L_II, L_BI.T)
    DtN = 0.5 * (DtN + DtN.T)
    sl = np.linalg.norm(V[np.roll(bn, -1)] - V[bn], axis=1)
    wb0 = 0.5 * (sl + np.roll(sl, 1)); wb0 *= (2 * np.pi) / np.sum(wb0)
    sp = np.cumsum(wb0); profs = []
    for amp in (0.0, 0.25, 0.50, 0.75):
        wb = wb0 * np.exp(amp * np.cos(2 * sp)); wb *= (2 * np.pi) / np.sum(wb)
        ev = np.sort(np.maximum(eigh(DtN, np.diag(wb), eigvals_only=True), 0.0))
        profs.append({"amp": amp, "s1": round(float(ev[1]), 5), "s2": round(float(ev[2]), 5),
                      "s3": round(float(ev[3]), 5), "evals": [round(float(x), 5) for x in ev[1:9]]})
    return {"g": g, "bnd_dofs": len(bn), "int_dofs": len(inodes), "profiles": profs}

if __name__ == "__main__":
    t0 = time.time()
    res = [steklov_schur(g) for g in (0, 1, 2)]
    plt.rcParams.update({"figure.dpi": 180, "font.size": 9.5})
    fig, ax = plt.subplots(1, 2, figsize=(11.8, 4.5))
    modes = np.arange(1, 9)
    for r, c in zip(res, ("#1b9e77", "#d95f02", "#7570b3")):
        ax[0].plot(modes, r["profiles"][0]["evals"], "o-", lw=2, color=c, label=f"Schur DtN $g={r['g']}$")
    ax[0].step(modes, np.ceil(modes / 2.0), where="mid", color="#111", ls="--", label=r"Hemisphere $\lceil k/2 \rceil$")
    ax[0].set(title="1. Schur-Complement Steklov Spectrum", xlabel="Mode $k$", ylabel=r"$\sigma_k$"); ax[0].grid(alpha=0.3); ax[0].legend(fontsize=8)
    g2 = res[-1]["profiles"]; amps = [p["amp"] for p in g2]
    for k, c, m in (("s1", "#1b9e77", "o-"), ("s2", "#d95f02", "s--"), ("s3", "#7570b3", "^-.")):
        ax[1].plot(amps, [p[k] for p in g2], m, color=c, lw=2, label=rf"$\sigma_{k[1]}(g=2)$")
    ax[1].axhline(1.0, color="#111", ls=":", label=r"$\sigma_1(\mathbb{S}^2_+) = 1.0$")
    ax[1].set(title="2. Genus-2 Conformal Splitting", xlabel="Modulation Amp", ylabel=r"$\sigma_k$"); ax[1].grid(alpha=0.3); ax[1].legend(fontsize=8)
    fig.tight_layout(); fig.savefig("visualizations/steklov_schur_spectrum.png"); plt.close(fig)
    with open("results/steklov_schur_complement.json", "w") as f: json.dump({"sec": round(time.time()-t0, 2), "res": res}, f, indent=2)
    print(json.dumps({"sec": round(time.time()-t0, 2), "res": [{k: v for k, v in r.items() if k != "profiles"} for r in res]}, indent=2))
