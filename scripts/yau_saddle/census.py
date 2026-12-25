"""The distinct closed embedded minimal surfaces in results/yau_saddle/, without repetitions."""
from __future__ import annotations

import json
from pathlib import Path

RES = Path(__file__).resolve().parents[2] / 'results' / 'yau_saddle'


def load(name):
    return json.loads((RES / f'{name}.json').read_text())


def families():
    """name -> list of (mesh name, record). The families overlap."""
    vortex = [(f'vortex_{N}_{i}', r | dict(N=int(N), saddle=i + 1)) for N, v in
              load('vortices').items() for i, r in enumerate(v['critical'])]
    out = dict(
        mirrors=[('mirror_{}_{}{}'.format(r['group'], *r['separates']), r) for r in load('mirrors')],
        hopf=[(f"hopf_{r['solid']}", r) for r in load('hopf')],
        helical=[('helical_{k}_{p}'.format(**r), r) for r in load('helical')],
        vortices=vortex,
        weighted=[('weighted_{a}{b}_{p}_{q}'.format(**r), r) for r in load('weighted')])
    return {f: [(n, r) for n, r in v if 'genus' in r] for f, v in out.items()}


def distinct():
    """(family, mesh name, record) for every surface. Surfaces of two families, or two mirror
    surfaces, with equal genus, area and lowest eigenvalue are taken for the same surface."""
    out = []
    for f, v in families().items():
        old = list(out)
        for n, r in v:
            if not any(r['genus'] == q['genus'] and abs(r['area'] - q['area']) < .02
                       and abs(r['perp'] - q['perp']) < .01
                       for _, _, q in (out if f == 'mirrors' else old)):
                out.append((f, n, r))
    return sorted(out, key=lambda t: (t[2]['genus'], t[2]['area']))
