#!/usr/bin/env python3
"""Do handles lower the John area at finite n?  Descent from surfaces with real handles.

Two families, both with the rim curve of n anchor pairs in l-infinity^n:
  tubes   the hemisphere with 2g discs cut out and joined in pairs by straight tubes, at many
          sizes and positions (orientable, genus g);
  klein   the punctured Klein quartic (genus 3), mapped in by a McShane extension of the rim.
Every value is the area of an explicit surface.  The disc of the same resolution is the control.
"""
from __future__ import annotations

import os

os.environ.setdefault("OMP_NUM_THREADS", "1")
os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
import json  # noqa: E402
import math  # noqa: E402
import sys  # noqa: E402
import time  # noqa: E402

import numpy as np  # noqa: E402

from minimise import ROOT, area_grad, disc_mesh, hemisphere_map, refine, relax, rim  # noqa: E402


def euler_genus(T, nv_rim_loops=1):
    """Genus of an orientable triangulated surface with one rim; also checks that it is one."""
    edges = {}
    for a, b, c in T:
        for e in ((a, b), (b, c), (c, a)):
            edges[e] = edges.get(e, 0) + 1
    assert max(edges.values()) == 1, "not coherently oriented"
    und = {(min(e), max(e)) for e in edges}
    chi = len(np.unique(T)) - len(und) + len(T)
    return (2 - nv_rim_loops - chi) // 2


def loop_of(T, patch):
    """Boundary loop of a set of triangles, in their orientation."""
    nxt = {}
    E = {(t[i], t[(i + 1) % 3]) for t in patch for i in range(3)}
    for a, b in E:
        if (b, a) not in E:
            assert a not in nxt
            nxt[a] = b
    s = min(nxt)
    out = [s]
    while nxt[out[-1]] != s:
        out.append(nxt[out[-1]])
    assert len(out) == len(nxt)
    return out


def add_tubes(P, T, pairs, size, m=3):
    """Cut discs of `size` rings around the given vertex pairs and join them by tubes."""
    T = [tuple(map(int, t)) for t in T]
    V = [tuple(p) for p in P]
    drop, tubes = set(), []
    for pair in pairs:
        loops = []
        for v in pair:
            ring = {v}
            for _ in range(size):
                patch = [t for t in T if ring & set(t)]
                ring |= {x for t in patch for x in t}
            assert not drop & set(patch), "discs overlap"
            assert all(P[x][2] > 1e-9 for t in patch for x in t), "disc meets the rim"
            loops.append(loop_of(T, patch))
            drop |= set(patch)
        tubes.append(loops)
    out = [t for t in T if t not in drop]
    seen = [x for l in tubes for lo in l for x in lo]
    assert len(seen) == len(set(seen)), "loops touch"
    for A, B in tubes:
        k = len(A)
        if len(B) != k:                           # only loops of equal length are joined
            return None
        B = B[::-1]
        cost = [sum(math.dist(V[A[i]], V[B[(i + o) % k]]) for i in range(k)) for o in range(k)]
        o = int(np.argmin(cost))
        rows = [A]
        for j in range(1, m):
            row = []
            for i in range(k):
                a, b = np.array(V[A[i]]), np.array(V[B[(i + o) % k]])
                V.append(tuple(a + (b - a) * j / m))
                row.append(len(V) - 1)
            rows.append(row)
        rows.append([B[(i + o) % k] for i in range(k)])
        for r0, r1 in zip(rows, rows[1:]):
            for i in range(k):
                a, b, c, d = r0[i], r0[(i + 1) % k], r1[(i + 1) % k], r1[i]
                out += [(a, b, c), (a, c, d)]
    used = np.unique(np.array(out))
    new = -np.ones(len(V), int)
    new[used] = np.arange(len(used))
    return np.array(V)[used], new[np.array(out)], new


def tube_trial(n, g, size, rng, rings=8):
    per = 8 if n == 4 else 12
    P, T, rm = disc_mesh(rings, per)
    inner = [v for v in range(len(P)) if P[v][2] > 1e-9]
    for _ in range(400):
        pairs = []
        for _ in range(g):
            r = int(rng.integers(size, rings - size))   # both ends in the same ring: equal loops
            if r == 0:
                break
            st = 1 + per * r * (r - 1) // 2
            j = int(rng.integers(per * r))
            q = (j + r * int(rng.integers(1, per))) % (per * r)
            pairs.append((st + j, st + q))
        if len(pairs) < g or any(v not in inner for p in pairs for v in p):
            continue
        try:
            res = add_tubes(P, T, pairs, size)
        except AssertionError:
            continue
        if res is not None:
            Q, T2, new = res
            # the tubes are straight in the image, so map the old vertices, then interpolate
            V = hemisphere_map(n, Q / np.maximum(np.linalg.norm(Q, axis=1, keepdims=True), 1e-9))
            s = {int(new[k]): math.atan2(P[k, 1], P[k, 0]) % (2 * math.pi) for k in rm}
            return V, T2, s, pairs
    raise RuntimeError("no placement")


def klein(n, r=0.82, k=5):
    sys.path.insert(0, str(ROOT / "scripts" / "klein_quartic"))
    from mesh import Mesh
    from scipy.sparse import csr_matrix
    from scipy.sparse.csgraph import dijkstra
    nr = 6 if n == 3 else 4
    M = Mesh(k, r, n=nr // 2, levels=1, q=1, layers=2)
    T = []
    for s in range(14):
        t = M.srf[s * M.nv + M.tri]
        T.append(t if s % 2 == 0 else t[:, ::-1])
    T = np.concatenate(T)
    s = {int(v): float(a) for v, a in zip(M.rim, M.th)}
    # hyperbolic edge lengths in the disc model, then the largest map that fits: McShane
    w = np.empty(M.nodes, complex)
    I, J, L = [], [], []
    for t in M.tri:
        for a, b in ((t[0], t[1]), (t[1], t[2]), (t[2], t[0])):
            x = abs((M.w[a] - M.w[b]) / (1 - np.conj(M.w[a]) * M.w[b]))
            for q in range(14):
                I.append(M.srf[q * M.nv + a])
                J.append(M.srf[q * M.nv + b])
                L.append(2 * math.atanh(x))
    D = csr_matrix((L, (I, J)), shape=(M.nodes, M.nodes))
    # repeated entries were summed: take one representative length instead
    cnt = csr_matrix((np.ones(len(L)), (I, J)), shape=D.shape)
    D.data /= cnt.data
    ids = np.array(sorted(s))
    d = dijkstra(D, directed=False, indices=ids)
    R = rim(n, [s[i] for i in ids])
    gap = np.abs(R[:, None] - R[None]).max(-1)
    off = ~np.eye(len(ids), dtype=bool)
    lip = (gap[off] / d[:, ids][off]).max()
    V = np.array([(R[:, i, None] + lip * d).min(0) + (R[:, i, None] - lip * d).max(0)
                  for i in range(n)]).T / 2
    V[ids] = R
    return V, T, s


def descend(V, T, s, n, levels=2):
    V = V.copy()
    V[list(s)] = rim(n, list(s.values()))                # exact rim, also at the anchors
    log, marks, snaps = [], [], [V.copy()]
    start = area_grad(V, T, np.empty(len(T)))[0]
    for lev in range(levels):
        V, a = relax(V, T, np.array(sorted(s)), iters=500, rounds=5, log=log)
        marks.append([len(log), len(T), a])
        if lev + 1 < levels:
            V, T, s = refine(V, T, s, n)
    return dict(start=start, area=a, marks=marks, log=log), V, T


if __name__ == "__main__":
    n = int(sys.argv[1])
    trials = int(sys.argv[2]) if len(sys.argv) > 2 else 4
    t0, out = time.time(), []
    P, T, rm = disc_mesh(8, 8 if n == 4 else 12 if n in (3, 6) else 14)
    if n in (3, 4, 6):
        s = {int(k): math.atan2(P[k, 1], P[k, 0]) % (2 * math.pi) for k in rm}
        r, _, _ = descend(hemisphere_map(n, P), T, s, n)
        out.append(dict(kind="disc", genus=euler_genus(T), **r))
        print("disc", round(r["area"], 5), flush=True)
        rng = np.random.default_rng(n)
        for g in (1, 2, 3):
            for size in (1, 2):
                for t in range(trials):
                    try:
                        V, T2, s, pairs = tube_trial(n, g, size, rng)
                    except RuntimeError:
                        continue
                    assert euler_genus(T2) == g
                    r, _, _ = descend(V, T2, s, n)
                    out.append(dict(kind="tubes", genus=g, size=size, **r))
                    print(f"g={g} size={size} {r['start']:.3f} -> {r['area']:.5f} "
                          f"{time.time() - t0:.0f}s", flush=True)
    if n in (3, 4, 7):
        V, T, s = klein(n)
        g = euler_genus(T)
        assert g == 3
        r, _, _ = descend(V, T, s, n)
        out.append(dict(kind="klein", genus=g, **r))
        print(f"klein {r['start']:.3f} -> {r['area']:.5f} {time.time() - t0:.0f}s", flush=True)
    for r in out:                                       # thin the logs before saving
        L = np.array(r["log"])
        i = np.unique(np.geomspace(1, len(L), 160).astype(int)) - 1
        r["log"] = [[int(a) + 1, round(float(L[a]), 6)] for a in i]
    (ROOT / "results" / "john" / f"handles_n{n}.json").write_text(json.dumps(out) + "\n")
