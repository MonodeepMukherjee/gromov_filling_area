"""Yau's eigenvalue conjecture under attack: compute saddles of area in S^3 and test each one.

    python3 scripts/yau_saddle/run.py [mirrors] [hopf] [fine_index] [vortices] [weighted]
                                      [helical] [towers] [lawson_index] [limits] [passes]
                                      [price] [controls]

With no argument every part runs, one after the other; fine_index needs hopf first. Each part
writes results/yau_saddle/*.json; the meshes that the renders use go to build/yau_saddle/ (not under version
control). Parts are independent, so two can run side by side; see the RAM rules in CLAUDE.md.
"""
from __future__ import annotations

import json
import math
import os
import sys
import time
from pathlib import Path

os.environ.setdefault('OMP_NUM_THREADS', '2')

import numpy as np

import controls
import coxeter as C
import doubling as D
import helical
import hopf
import limits
import saddles
import towers
import vortex as V
from s3 import (Factor, crossings, finer, flat_areas, genus, index_limit, jacobi, laplace, mass,
                residual, spectrum, stiffness)

ROOT = Path(__file__).resolve().parents[2]
OUT, MESH = ROOT / 'results' / 'yau_saddle', ROOT / 'build' / 'yau_saddle'
PI = math.pi


def save(name, data):
    OUT.mkdir(parents=True, exist_ok=True)
    clean = json.loads(json.dumps(data, default=lambda x: x.item() if hasattr(x, 'item')
                                  else x.tolist()))
    (OUT / f'{name}.json').write_text(json.dumps(clean, indent=1) + '\n')


def keep(name, X, F, **extra):
    MESH.mkdir(parents=True, exist_ok=True)
    np.savez_compressed(MESH / f'{name}.npz', X=X, F=F.astype(np.int32), **extra)


def survey(name, coarse, fine, ratio=2.0, stability=True):
    """Everything that is recorded about one closed surface, from two meshes (X, F) of it.

    `area`, `perp` and `index` are extrapolated to infinitely fine meshes; `perp_mesh`, `coord`,
    `first`, `violations` and `crossings` are read off the finer mesh. `margin` is the distance of
    the extrapolated Jacobi eigenvalue closest to the threshold: near 0 the index is unsure."""
    A, S = [], []
    for X, F in (coarse, fine):
        A.append(flat_areas(X, F).sum())
        S.append(laplace(X, F, 14))
    s, up = S[1], lambda x, y: float((ratio ** 2 * y - x) / (ratio ** 2 - 1))
    out = dict(genus=genus(F), vertices=len(X), area=up(*A), perp=up(*(q['perp'] for q in S)),
               perp_mesh=float(s['perp']), coord=float(s['coord'].mean()), first=float(s['lam'][1]),
               violations=s['violations'])
    if stability:
        J = [jacobi(X, F, wide=20) for X, F in (coarse, fine)]
        index, near = index_limit(*J, ratio)
        out |= dict(index=index, margin=float(near[abs(near).argmin()]),
                    index_mesh=[j['index'] for j in J], rotations=J[1]['killing'])
    if len(X) < 160000:
        out['crossings'] = crossings(X, F)
    keep(name, X, F, fun=s['fun'], lam=s['lam'])
    return out


def persist(name, X, F, soft=0.0, size=30000):
    """The survey of a surface that was found on a coarse mesh. It has to survive refinement."""
    old = X, F
    while len(X) < size:
        old, (X, F) = (X, F), finer(X, F, soft)
    return survey(name, old, (X, F)) | dict(residual=residual(X, F)[0])


def report(tag, o, t):
    print(tag, {k: (round(v, 4) if isinstance(v, float) else v) for k, v in o.items()
                if not isinstance(v, (list, dict))}, f'{time.time() - t:.1f}s', flush=True)


MIRRORS = [('A3xA1', (0, 3), 14, 24), ('A3xA1', (1, 3), 14, 24), ('B3xA1', (2, 3), 8, 14),
           ('B3xA1', (0, 3), 8, 14), ('B3xA1', (1, 3), 8, 14), ('H3xA1', (2, 3), 6, 9),
           ('H3xA1', (0, 3), 6, 9), ('H3xA1', (1, 3), 6, 9), ('A4', (0, 1), 12, 20),
           ('A4', (0, 3), 12, 20), ('A4', (0, 2), 12, 20), ('D4', (0, 1), 10, 18),
           ('B4', (0, 1), 8, 14), ('B4', (0, 3), 8, 14), ('B4', (0, 2), 8, 14),
           ('F4', (0, 1), 5, 9), ('F4', (0, 3), 5, 9), ('F4', (0, 2), 5, 9),
           ('H4', (0, 1), 4, 6), ('H4', (0, 3), 4, 6), ('H4', (0, 2), 4, 6)]


def mirror_disk(name, ab, n):
    """The minimal disk in the fundamental tetrahedron: vertices, faces, boundary flags, extras."""
    if ab[1] == 3 and name in ('B3xA1', 'H3xA1'):
        d, shape = D.double(name, ab[0], n)
        return d.X, d.F, C.rim(shape), dict(neck=D.waist(d, shape, ab[0]), predicted_neck=float(
            D.predicted_neck(D.sites(name, ab[0]), d.V[ab[0]])))
    p, w, _ = C.mountain_pass(name, ab, n)
    return p.points(w)[0], p.F, C.rim(p.shape), {}


def mirrors(cases=None):
    """All reflection surfaces, or the given (group, edge) pairs, replacing their old records."""
    rows = []
    if cases:
        rows = [r for r in json.loads((OUT / 'mirrors.json').read_text())
                if (r['group'], tuple(r['separates'])) not in cases]
    order = [c[:2] for c in MIRRORS]
    for name, ab, n0, n1 in MIRRORS:
        if cases and (name, ab) not in cases:
            continue
        t, G = time.time(), C.group(name)
        meshes = []
        for n in (n0, n1):
            X, F, rim, extra = mirror_disk(name, ab, n)
            meshes.append(C.assemble(X, F, rim, G))
        rec = dict(group=name, separates=ab, order=len(G),
                   predicted_genus=C.topology(name, ab, len(G)))
        rec |= survey(f'mirror_{name}_{ab[0]}{ab[1]}', *meshes, n1 / n0,
                      stability=name != 'H4') | extra      # its index would take too long
        rows.append(rec)
        rows.sort(key=lambda r: order.index((r['group'], tuple(r['separates']))))
        report(f'{name} {ab}', rec, t)
        save('mirrors', rows)


SOLIDS = dict(tetrahedron=(8, 12), octahedron=(6, 9), cube=(7, 10), cuboctahedron=(10, 14),
              icosahedron=(4, 6), dodecahedron=(4, 6), icosidodecahedron=(4, 6))


def polyhedra():
    rows = []
    for (name, j), solid in hopf.NAMES.items():
        t, (n0, n1) = time.time(), SOLIDS[solid]
        (*a, _), (*b, o) = (hopf.surface(name, j, n) for n in (n0, n1))
        P = D.sites(name, j)[:, :3]
        energy, index, flat = saddles.classify(P)
        rec = dict(solid=solid, N=o['N'], patches=o['patches'], residual=o['residual'],
                   energy=energy, index_of_energy=index, flat=flat)
        rec |= survey(f'hopf_{solid}', a, b, n1 / n0)
        rows.append(rec)
        report(solid, rec, t)
        save('hopf', rows)


def fine_index(cases=(('cuboctahedron', (10, 14, 20)), ('icosidodecahedron', (5, 7, 9)))):
    """The index from three meshes, for polyhedra where two are not enough. The eigenvalues near
    the threshold are extrapolated with an h^2 and an h^4 term. Updates hopf.json."""
    for solid, sizes in cases:
        t, rank, raw = time.time(), [], []
        name = next(k for k, v in hopf.NAMES.items() if v == solid)
        for n in sizes:
            j = jacobi(*hopf.surface(*name, n)[:2], wide=50)
            first = j['index'] - int((j['near'] < 0).sum())
            rank.append({first + i + 1: v for i, v in enumerate(np.sort(j['near']))})
            raw.append(j['index'])
        record_index(solid, sizes, rank, raw)
        print(f'{solid}: {time.time() - t:.0f}s', flush=True)


def record_index(solid, sizes, rank, raw):
    lo, hi = max(map(min, rank)), min(map(max, rank))
    w = np.linalg.inv([[1, n ** -2., n ** -4.] for n in sizes])[0]
    z = np.array([sum(a * r[i] for a, r in zip(w, rank)) for i in range(lo, hi + 1)])
    assert z[0] < 0 < z[-1], 'the window does not contain the threshold'
    rows = json.loads((OUT / 'hopf.json').read_text())
    r = next(r for r in rows if r['solid'] == solid)
    r |= dict(index=lo - 1 + int((z < 0).sum()), margin=float(z[abs(z).argmin()]), index_mesh=raw,
              index_sizes=sizes, near=np.round(z, 4).tolist())
    print(solid, r['index'], r['index_mesh'], r['near'], flush=True)
    save('hopf', rows)


def vortices(sizes=(3, 4, 5, 6, 7, 8)):
    out = {}
    for N in sizes:
        t = time.time()
        L = saddles.Landscape(N).explore(60 if N < 8 else 40)
        print(N, 'points:', [(round(i['energy'], 6), i['index'], i['flat']) for i in L.items],
              L.edges, f'{time.time() - t:.1f}s', flush=True)
        rows = []
        for i, it in enumerate(L.items):
            t = time.time()
            rec = dict(energy=float(it['energy']), index_of_energy=it['index'], flat=it['flat'],
                       points=np.round(it['points'], 12).tolist())
            h = {3: .13, 4: .12, 5: .105, 6: .092, 7: .082, 8: .073}[N]
            try:
                X, F = V.start(V.homogeneous(it['points']), h, 44 + 4 * max(0, N - 6))
                assert genus(F) == (N - 1) ** 2, 'the grid is too coarse for the topology'
                X, F, _ = V.relax(X, F, h)
                rec |= persist(f'vortex_{N}_{i}', X, F)
            except (AssertionError, ArithmeticError, RuntimeError, ValueError) as e:
                rec['failed'] = str(e)
            rows.append(rec)
            report(f'N={N} #{i}', rec, t)
        out[N] = dict(critical=rows, connections=L.edges)
        save('vortices' if len(sizes) > 1 else f'vortices_{sizes[0]}', out)


WEIGHTED = [(1, 0, 3, 2), (1, 0, 4, 2), (1, 0, 5, 2), (1, 0, 6, 2), (0, 1, 3, 2), (0, 1, 4, 2),
            (0, 1, 5, 2), (0, 1, 6, 2), (1, 0, 3, 3), (1, 0, 4, 3), (1, 1, 3, 2)]


def weighted(cases=None):
    """All cases, or the given ones, which then replace their old records."""
    rows = []
    if cases:
        rows = [r for r in json.loads((OUT / 'weighted.json').read_text())
                if tuple(r[k] for k in 'abpq') not in cases]
    for a, b, p, q in cases or WEIGHTED:
        t, rec = time.time(), dict(a=a, b=b, p=p, q=q, predicted_genus=V.milnor(a, b, p, q))
        for soft in (.06, 0.0):
            try:
                h = V.graded(min(.12, .33 / p), .11, .3)
                res, R, grow = V.scale(a, b, p, q, h)[0]
                X, F = V.start(V.weighted(a, b, p, q, R, grow), h)
                X, F, _ = V.relax(X, F, h, soft=soft)
                rec |= persist(f'weighted_{a}{b}_{p}_{q}', X, F, .06)
                rec.pop('failed', None)
                break
            except (AssertionError, ArithmeticError, RuntimeError, ValueError, IndexError) as e:
                rec['failed'] = str(e)
        rows.append(rec)
        rows.sort(key=lambda r: WEIGHTED.index(tuple(r[k] for k in 'abpq')))
        report(f'{a, b, p, q}', rec, t)
        save('weighted', rows)


# k = 5 needs a better mesh, and so does the index for p > 10
HELICAL = {3: ((16, 24), (2, 3, 4, 5, 6, 7, 8, 10, 12, 16, 24, 32))}


def helical_towers(only=(3,)):
    """k great spheres joined along a circle by a tower with a helicoid inside, p periods."""
    old = json.loads((OUT / 'helical.json').read_text()) if (OUT / 'helical.json').exists() else []
    rows = [r for r in old if r['k'] not in only]
    for k in only:
        (n0, n1), sizes = HELICAL[k]
        for p in sizes:
            t = time.time()
            (*a, _), (*b, o) = (helical.surface(k, p, n) for n in (n0, n1))
            rows.append(o | survey(f'helical_{k}_{p}', a, b, n1 / n0, stability=p <= 10))
            rows.sort(key=lambda r: (r['k'], r['p']))
            report(f"k={k} p={p} p(perp - 2) = {p * (rows[-1]['perp'] - 2):.4f}", rows[-1], t)
            save('helical', rows)


def lawson_margins():
    rows = []
    for k in (2, 3, 4, 5, 6):
        for m in (4, 6, 8, 12, 16, 24, 32, 64, 128, 256, 512, 1024, 2048):
            if m < k or (k > 2 and m > 1024):
                continue
            try:
                (x, _, d0), (y, _, d1) = (towers.margin(m, k, n) for n in (14, 28))
            except ArithmeticError as e:                   # the tower is a poor start for small m
                print('  no result for m, k =', m, k, e)
                continue
            rows.append(dict(m=m, k=k, genus=(m - 1) * (k - 1), perp=(4 * y - x) / 3, perp_mesh=y,
                             formula=towers.predicted_margin(m, k),
                             area=4 * m * k * (4 * d1.area() - d0.area()) / 3))
        print(k, [(r['m'], round((r['perp'] - 2) * r['m'], 4)) for r in rows if r['k'] == k],
              'formula', round((towers.predicted_margin(1, k) - 2), 4), flush=True)
    save('lawson_margins', rows)


def lawson_index():
    """The index of xi(g, 1), which is 2g + 3 by a theorem of Kapouleas and Wiygul."""
    rows = []
    for m in range(3, 14):
        name = f'I{m}x2'
        J = [jacobi(*C.assemble(p.points(w)[0], p.F, C.rim(p.shape), C.group(name)), wide=16)
             for p, w, _ in (C.mountain_pass(name, (0, 2), n) for n in (27, 36))]
        index, near = index_limit(*J, 4 / 3)
        rows.append(dict(genus=m - 1, index=index, theorem=2 * m + 1,
                         index_mesh=[j['index'] for j in J], margin=float(near[abs(near).argmin()])))
        print(rows[-1], flush=True)
    save('lawson_index', rows)


def limit_spectra():
    pairs = [(a, b) for a in range(1, 10) for b in range(1, a + 1) if math.gcd(a, b) == 1]
    pairs += [(a, 1) for a in (12, 16, 24, 32, 48, 64, 96)]
    rows = [limits.summary(a, b) for a, b in pairs]
    print([(r['a'], r['b'], r['below'], r['at_two'], round(r['next'], 4)) for r in rows])
    save('limits', rows)


def passes():
    out = []
    for name, ab, n, step in (('A4', (0, 1), 14, .01), ('A4', (0, 3), 14, .01),
                              ('D4', (0, 1), 12, .0125), ('F4', (0, 1), 7, .01)):
        t, G = time.time(), C.group(name)
        p, top, _ = C.mountain_pass(name, ab, n)
        whole = p.volume(np.ones(len(top)))[0]
        x0, rows = p.volume(top)[0] / whole, []

        def record(w, x, H):
            X = p.points(w)[0]
            Y, T = C.assemble(X, p.F, C.rim(p.shape), G)
            lam = spectrum(stiffness(Y, T), mass(Y, T), 7)[0]
            rows.append(dict(volume=float(x), area=float(p.area(w) * len(G)), H=float(H / 2),
                             first=float(lam[1]), multiplicity=int((lam[1:] < lam[1] * 1.002).sum()),
                             w=np.round(w, 7).tolist()))
        record(top, x0, 0.0)
        for sign in (1, -1):
            w, x = top, x0
            while .03 < x < .97:
                x += sign * step
                try:
                    w, f = p.constant_mean_curvature(w, x * whole)
                except (ArithmeticError, RuntimeError):
                    break
                record(w, x, f)
        rows.sort(key=lambda r: r['volume'])
        out.append(dict(group=name, separates=ab, n=n, genus=C.topology(name, ab, len(G)),
                        path=rows))
        print(name, ab, [(round(r['volume'], 3), round(r['area'], 3), round(r['H'], 3),
                          round(r['first'], 4)) for r in rows[::4]], f'{time.time() - t:.1f}s',
              flush=True)
        save('passes', out)


def price():
    out = []
    for name, j, label in (('B3xA1', 2, 'octahedron'), ('B3xA1', 0, 'cube'),
                           ('B3xA1', 1, 'cuboctahedron'), ('H3xA1', 2, 'icosahedron'),
                           ('H3xA1', 0, 'dodecahedron'), ('H3xA1', 1, 'icosidodecahedron')):
        t, n, order = time.time(), 10, len(C.group(name))
        P, v = D.sites(name, j), C.tetrahedron(name)[1][j]
        d, shape = D.double(name, j, n)
        lam0, tau = D.odd_mode(d, shape)[0], D.waist(d, shape, j)
        rec = dict(group=name, vertex=j, label=label, necks=len(P), genus=len(P) - 1, neck=tau,
                   predicted_neck=float(D.predicted_neck(P, v)), odd_eigenvalue=lam0, curve=[])
        for target in np.r_[1.99, np.arange(1.95, .49, -.05)]:
            guess = tau * math.exp(-len(P) * (2 - target) / (4 * target))
            if guess < 1e-7:                               # rounding errors take over below
                break
            e, shape = D.start(name, j, guess, n)
            try:
                cost, lam = D.cheapest(e, shape, target * lam0 / 2, order)
            except (ArithmeticError, RuntimeError) as err:
                print('  stopped at', target, err)
                break
            rec['curve'].append(dict(eigenvalue=float(target), cost=float(cost),
                                     formula=float(D.expected_price(P, v, target)),
                                     neck=D.waist(e, shape, j)))
        if name == 'B3xA1' or j == 2:                      # the full closed surface must violate
            e, shape = D.start(name, j, tau * math.exp(-len(P) / 12), n)
            D.cheapest(e, shape, 1.5 * lam0 / 2, order)
            Y, T = C.assemble(e.X, e.F, C.rim(shape), C.group(name))
            s, L, M = laplace(Y, T, 12), stiffness(Y, T), mass(Y, T)
            rec['closed_surface'] = dict(target=1.5, first=float(s['lam'][1]), genus=genus(T),
                                         vertices=len(Y), nonconstant_below_19=int(
                                             Factor(L - 1.9 * M).negative - 1))
            keep(f'violator_{label}', Y, T, fun=s['fun'], lam=s['lam'])
        out.append(rec)
        c = rec['curve']
        print(label, 'necks', len(P), 'neck', round(tau, 6), round(rec['predicted_neck'], 6),
              'odd', round(lam0, 5), 'worst ratio to formula',
              round(min(r['cost'] / r['formula'] for r in c), 3),
              round(max(r['cost'] / r['formula'] for r in c), 3), rec.get('closed_surface'),
              f'{time.time() - t:.1f}s', flush=True)
        save('price', out)


def control_tori():
    rows = []
    for m, k in ((1, 1), (3, 1), (5, 1), (5, 3), (7, 1), (7, 3), (7, 5)):
        t = time.time()
        o, X, F, s = controls.check(m, k, 56)
        keep(f'control_{m}_{k}', X, F, fun=s['fun'], lam=s['lam'])
        rows.append(o)
        report(f'tau({m},{k})', o, t)
    save('controls', rows)


PARTS = dict(mirrors=mirrors, hopf=polyhedra, fine_index=fine_index, vortices=vortices, weighted=weighted,
             helical=helical_towers, towers=lawson_margins, lawson_index=lawson_index,
             limits=limit_spectra, passes=passes, price=price, controls=control_tori)

if __name__ == '__main__':
    for part in sys.argv[1:] or PARTS:
        t0 = time.time()
        PARTS[part]()
        print(f'{part}: {time.time() - t0:.0f}s', flush=True)
