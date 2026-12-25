"""Charts of the saddle search, from results/yau_saddle/*.json.

    python3 scripts/yau_saddle/charts.py [mountain_pass] [census] [price] [towers] [index_law]

mountain_pass and price also need the small renders made by `render.py climb_tiles neck_tiles`.
"""
from __future__ import annotations

import json
import math
import sys
from pathlib import Path

import matplotlib

matplotlib.use('Agg')
import matplotlib.pyplot as plt
import numpy as np
from matplotlib.lines import Line2D
from matplotlib.ticker import FixedLocator, FuncFormatter, NullFormatter, NullLocator

from census import distinct, families

ROOT = Path(__file__).resolve().parents[2]
RES, VIS = ROOT / 'results' / 'yau_saddle', ROOT / 'visualizations' / 'yau_saddle'
MESH = ROOT / 'build' / 'yau_saddle'
BG, INK, MUTED, GRID = '#0d0e1a', '#f2f3fa', '#b9bed7', '#2b2e45'
BLUE, ORANGE, AQUA = '#338ced', '#e76624', '#00a888'
BLUES = ['#b7d5f8', '#84b9f3', '#519ced', '#2f7fdc', '#1f62b5']             # ordered series
ORANGES = ['#ffd0b3', '#ffab7a', '#f58449', '#d9601f', '#a84710']
plt.rcParams.update({
    'figure.facecolor': BG, 'axes.facecolor': BG, 'savefig.facecolor': BG, 'text.color': INK,
    'axes.labelcolor': MUTED, 'xtick.color': MUTED, 'ytick.color': MUTED, 'axes.edgecolor': GRID,
    'grid.color': GRID, 'axes.spines.top': False, 'axes.spines.right': False, 'font.size': 13,
    'axes.titlesize': 15, 'axes.titleweight': 'bold', 'axes.titlelocation': 'left',
    'savefig.dpi': 220, 'legend.frameon': False, 'axes.labelsize': 13, 'lines.linewidth': 2.4})


def load(name):
    return json.loads((RES / f'{name}.json').read_text())


def heading(fig, title, text, y=.975, gap=.036):
    fig.text(.02, y, title, fontsize=25, fontweight='bold', va='top')
    fig.text(.02, y - gap, text, fontsize=14, color=MUTED, va='top', linespacing=1.45)


def save(fig, name):
    VIS.mkdir(parents=True, exist_ok=True)
    fig.savefig(VIS / name)
    plt.close(fig)
    print(name, f'{(VIS / name).stat().st_size / 1e6:.1f} MB')


def picture(fig, box, file):
    a = fig.add_axes(box)
    a.imshow(plt.imread(MESH / file), interpolation='lanczos')
    a.axis('off')
    return a


def mountain_pass():
    P = load('passes')
    fig = plt.figure(figsize=(17.45, 12.4))
    heading(fig, 'Climbing over the pass: area and the lowest tone both peak at the saddle',
            'Each surface of a family has constant mean curvature and encloses the given share of '
            'S³. The family has its largest area at one minimal surface.\nIn these families the '
            'lowest eigenvalue also peaks there, exactly at Yau’s bound 2.', gap=.04)
    for c, case in enumerate((0, 3)):
        p, x0, w = P[case]['path'], .055 + .495 * c, .425
        v, A, E = (np.array([r[k] for r in p]) for k in ('volume', 'area', 'first'))
        top, side = A.argmax(), w / 3
        near = [int(abs(v - t).argmin()) for t in np.linspace(v[0], v[-1], 3)]
        for i, k in enumerate(near):
            picture(fig, [x0 + i * side, .628, side, side * 17.45 / 12.4],
                    f'tile_climb_{case}_{i}.png')
            fig.text(x0 + (i + .5) * side, .602, f'{100 * v[k]:.0f}% enclosed', fontsize=13.5,
                     color=MUTED, ha='center')
        fig.text(x0, .845, f"Genus {P[case]['genus']}", fontsize=18, fontweight='bold')
        for y, color, name, box in ((A, BLUE, 'Area', [x0, .345, w, .2]),
                                    (E, ORANGE, 'Lowest eigenvalue λ₁', [x0, .07, w, .2])):
            a = fig.add_axes(box)
            a.grid(axis='y', lw=.8)
            a.plot(100 * v, y, color=color)
            a.plot(100 * v[near], y[near], 'o', color=color, ms=9, mec=BG, mew=2)
            a.plot(100 * v[top], y[top], 'o', color=INK, ms=11, mec=BG, mew=2, zorder=5)
            a.set_title(name)
            a.set_ylim(y.min() - .06 * np.ptp(y), y.max() + .2 * np.ptp(y))
            a.annotate(f'minimal surface: {y[top]:.2f}', (100 * v[top], y[top]), (0, 9),
                       textcoords='offset points', ha='center', fontsize=12.5)
        a.set_xlabel('share of S³ enclosed (%)')
    save(fig, '04_mountain_pass.png')


def census():
    S = distinct()
    mir = [r for f, _, r in S if f == 'mirrors']
    hop = [r for f, _, r in S if f in ('hopf', 'vortices', 'weighted')]
    hel = [r for f, _, r in S if f == 'helical']
    tow, con = load('lawson_margins'), [r for r in load('controls') if r['below_two'] > 1]
    bad = [r for r in load('price') if r.get('closed_surface')]
    fig = plt.figure(figsize=(17.45, 10.4))
    tow = tow + hel
    n = len(mir) + len(hop) + len(tow)
    heading(fig, 'Every embedded saddle stays above Yau’s line',
            f'λ⊥ is the lowest Laplace eigenvalue beyond the constants and the four coordinate '
            f'functions, which always have eigenvalue 2 on a minimal surface.\nAll {n} closed '
            f'embedded minimal surfaces computed here have λ⊥ > 2. Surfaces that are only immersed, '
            f'or only nearly minimal, fall below.', gap=.045)
    a = fig.add_axes([.055, .085, .925, .745])
    a.set_xscale('log')
    a.axhspan(0, 2, color='#ffffff', alpha=.035, lw=0)
    a.axhline(2, color=INK, lw=1.6)
    a.text(7600, 2.045, 'Yau’s bound 2', ha='right', va='bottom', fontsize=14, fontweight='bold')
    a.grid(axis='y', lw=.8)
    ring = dict(mec=BG, mew=1.4, ls='none')
    a.plot([r['genus'] for r in tow], [r['perp'] for r in tow], 's', color=AQUA, ms=8, **ring)
    a.plot([r['genus'] for r in hop], [r['perp'] for r in hop], 'D', color=ORANGE, ms=9, **ring)
    a.plot([r['genus'] for r in mir], [r['perp'] for r in mir], 'o', color=BLUE, ms=12, **ring)
    a.plot([r['genus'] for r in con], [r['lowest'][0] for r in con], 'x', color=MUTED, ms=11,
           mew=2.6)
    a.plot([r['genus'] for r in bad], [r['closed_surface']['first'] for r in bad], '^', color=MUTED,
           ms=11, **ring)
    for g, y, t in ((601, 5.318, 'genus 601'), (1681, 5.31, '1681'), (2281, 5.299, '2281')):
        a.annotate(t, (g, y), (0, 11), textcoords='offset points', ha='center', fontsize=12)
    for r in load('hopf')[:]:
        if r['genus'] in (361, 841):
            a.annotate(r['solid'], (r['genus'], r['perp']), (0, -20), textcoords='offset points',
                       ha='center', fontsize=12)
    a.annotate('immersed tori τ(m,k):\nthey cross themselves', (1, .414), (1.12, .52), fontsize=13,
               color=MUTED)
    a.annotate('doubled spheres whose necks were\npinched: embedded, not minimal', (11.6, 1.5),
               (13.2, 1.40), fontsize=13, color=MUTED)
    a.set(xlim=(.85, 8200), ylim=(0, 5.75), xlabel='genus', ylabel='λ⊥')
    a.xaxis.set_major_formatter(FuncFormatter(lambda x, _: f'{x:,.0f}'))
    a.legend(handles=[
        Line2D([], [], marker='o', color=BLUE, ms=12, ls='none', mec=BG,
               label=f'mountain passes between mirrors ({len(mir)})'),
        Line2D([], [], marker='D', color=ORANGE, ms=9, ls='none', mec=BG,
               label=f'vortex surfaces over point configurations ({len(hop)})'),
        Line2D([], [], marker='s', color=AQUA, ms=8, ls='none', mec=BG,
               label=f'towers on great spheres, Lawson’s and helical ({len(tow)})')],
        loc='upper right', bbox_to_anchor=(1, .915), fontsize=13.5, handletextpad=.3)
    save(fig, '05_census.png')
    return n


def price():
    P = load('price')
    fig = plt.figure(figsize=(17.45, 11.2))
    heading(fig, 'The price of breaking the bound: tiny, but not zero',
            'Pinching the necks of a doubled sphere pushes λ₁ below 2, and the surface stops being '
            'minimal. ‖2H‖ measures by how much. The least price falls\nexponentially with the '
            'number of necks: with 30 of them, ‖2H‖ = 0.000008 is enough to reach λ₁ = 1.',
            gap=.042)
    side = .163
    for i, t in enumerate(('λ₁ = 2: minimal, 6 necks', 'λ₁ = 1.5', 'λ₁ = 1')):
        y = .612 - .272 * i
        picture(fig, [.02, y, side, side * 17.45 / 11.2], f'tile_neck_{i}.png')
        fig.text(.02 + side / 2, y - .012, t, fontsize=14, ha='center', fontweight='bold')
    a = fig.add_axes([.255, .075, .665, .775])
    a.grid(lw=.8)
    order = [0, 1, 2, 4, 5]                                # the two sets of 12 necks coincide
    for r, c in zip([P[i] for i in order], BLUES):
        x = np.array([q['eigenvalue'] for q in r['curve']])
        y = np.array([q['cost'] for q in r['curve']])
        t = np.r_[np.linspace(x[-1], 1.9, 80), 2 - np.geomspace(.1, .002, 60)]
        z = r['necks'] * (2 - t) / (4 * t)
        a.plot(t, 2 * math.sqrt(8 * math.pi) * r['predicted_neck'] * z * np.exp(-z), color=INK,
               lw=1.3, ls=(0, (4, 3)), zorder=1)
        a.plot(x, y, 'o', color=c, ms=8, mec=BG, mew=1)
        a.annotate(f"{r['necks']} necks", (x[-1], y[-1]), (12, 0), textcoords='offset points',
                   va='center', fontsize=14)
    a.set_yscale('log')
    a.set(xlim=(2.03, .36), ylim=(3e-6, 1.6), xlabel='lowest eigenvalue λ₁ of the pinched surface',
          ylabel='least ‖2H‖ (L² norm)')
    a.legend(handles=[Line2D([], [], marker='o', color=BLUES[2], ms=8, ls='none',
                             label='computed: constrained optimum'),
                      Line2D([], [], color=INK, lw=1.4, ls=(0, (4, 3)),
                             label='formula 2√(8π) τ* x e⁻ˣ with x = N(2 − λ₁)/(4λ₁)')],
             loc='lower left', fontsize=13.5)
    save(fig, '06_price_of_a_violation.png')


def towers():
    T, W = load('lawson_margins'), [r for r in load('limits') if r['b'] == 1 and r['a'] > 1]
    fig = plt.figure(figsize=(17.45, 9.6))
    heading(fig, 'The margin above 2 dies like 1/genus along the towers',
            'ξ(m−1, k−1) has genus (m−1)(k−1). For large m it looks like k great spheres joined '
            'along a circle by a Scherk tower with m periods.\nThe margin λ⊥ − 2 tends to 0. It '
            'is positive in every case computed. For Lawson’s surfaces a formula predicts it.', gap=.048)
    a = fig.add_axes([.06, .095, .53, .72])
    a.set_xscale('log')
    a.set_yscale('log')
    a.grid(lw=.8)
    for k, c in zip(range(6, 1, -1), ORANGES):
        q = [r for r in T if r['k'] == k]
        g, y = np.array([r['genus'] for r in q]), np.array([r['perp'] - 2 for r in q])
        a.plot(g, [r['formula'] - 2 for r in q], color=INK, lw=1.2, ls=(0, (4, 3)), zorder=1)
        a.plot(g, y, 'o', color=c, ms=8.5, mec=BG, mew=1)
        a.annotate(f'k = {k}', (g[-1], y[-1]), (11, {6: 4, 4: -4}.get(k, 0)),
                   textcoords='offset points', va='center', fontsize=12.5)
    q = [r for r in load('helical') if r['k'] == 3]
    a.plot([r['genus'] for r in q], [r['perp'] - 2 for r in q], 'D', color=BLUE, ms=8.5, mec=BG, mew=1)
    a.set(xlabel='genus', ylabel='margin λ⊥ − 2', xlim=(2.4, 11000), ylim=(8e-4, 3))
    a.xaxis.set_major_formatter(FuncFormatter(lambda x, _: f'{x:,.0f}'))
    a.legend(handles=[Line2D([], [], marker='o', color=ORANGES[2], ms=9, ls='none',
                             label='Lawson’s towers of k spheres, computed'),
                      Line2D([], [], color=INK, lw=1.4, ls=(0, (4, 3)), label='formula 3(S₂ − S₁)/m'),
                      Line2D([], [], marker='D', color=BLUE, ms=9, ls='none',
                             label='helical towers of 3 spheres, computed')],
             loc='lower left', fontsize=13.5)
    a.set_title('Finite genus')
    a = fig.add_axes([.675, .095, .305, .72])
    a.grid(axis='y', lw=.8)
    a.axhline(2, color=INK, lw=1.6)
    a.plot([r['a'] for r in W], [r['next'] for r in W], 'o', color=BLUE, ms=9, mec=BG, mew=1)
    a.set_xscale('log')
    a.set(xlabel='a', ylabel='first eigenvalue above 2', ylim=(1.8, 3.4))
    a.xaxis.set_major_locator(FixedLocator([2, 4, 8, 16, 32, 64]))
    a.xaxis.set_minor_locator(NullLocator())
    a.xaxis.set_major_formatter(FuncFormatter(lambda x, _: f'{x:.0f}'))
    a.set_title('Limits of infinite genus: Re(zᵃw) = 0')
    a.text(100, 1.95, 'Yau’s bound 2', ha='right', va='top', fontsize=13)
    save(fig, '07_towers.png')


def index_law():
    rows = [(r['N'], r['index_of_energy'], r['flat'], r['index'], r.get('solid', ''))
            for f in ('hopf', 'vortices') for _, r in families()[f]
            if f == 'hopf' or not any(q['N'] == r['N'] and abs(q['energy'] - r['energy']) < 1e-3
                                      for _, q in families()['hopf'])]
    fig = plt.figure(figsize=(17.45, 9.6))
    base = lambda n: 2 * n * n - n - 2
    ok = [r for r in rows if r[3] == base(r[0]) + r[1]]
    off = [r for r in rows if r[3] != base(r[0]) + r[1]]
    heading(fig, 'How unstable is a saddle? The vortices know',
            'Each surface follows the Hopf circles over N points of S² in balance under a logarithmic '
            'repulsion. Its Morse index is 2N² − N − 2 plus the index of\nthat configuration in '
            f'{len(ok)} of {len(rows)} cases. This is an observation, not a theorem.', gap=.048)
    a = fig.add_axes([.06, .095, .43, .72])
    a.set_xscale('log')
    a.set_yscale('log')
    a.grid(lw=.8)
    t = np.linspace(3, 32, 200)
    a.plot(t, base(t), color=INK, lw=1.4, ls=(0, (4, 3)))
    a.plot([r[0] for r in rows], [r[3] for r in rows], 'o', color=ORANGE, ms=9, mec=BG, mew=1)
    for r in rows:
        if r[4] in ('icosidodecahedron', 'dodecahedron', 'icosahedron', 'cube', 'octahedron',
                    'tetrahedron'):
            a.annotate(f'{r[4]}: {r[3]}', (r[0], r[3]), (-11, 5), textcoords='offset points',
                       ha='right', fontsize=12.5)
    a.set(xlabel='number of points N', ylabel='Morse index of the surface', xlim=(2.6, 36),
          ylim=(9, 2600))
    a.xaxis.set_major_locator(FixedLocator([3, 4, 6, 8, 12, 20, 30]))
    a.xaxis.set_minor_locator(NullLocator())
    a.xaxis.set_major_formatter(FuncFormatter(lambda x, _: f'{x:.0f}'))
    a.yaxis.set_minor_formatter(NullFormatter())
    a.yaxis.set_major_formatter(FuncFormatter(lambda x, _: f'{x:,.0f}'))
    a.text(9.2, 118, '2N² − N − 2', fontsize=14, color=MUTED)
    a.set_title('Index against the number of vortices')
    a = fig.add_axes([.575, .095, .405, .72])
    a.grid(lw=.8)
    m = max(r[1] for r in rows)
    a.plot([-.4, m + .4], [-.4, m + .4], color=INK, lw=1.4, ls=(0, (4, 3)))
    for S, mark, c in ((ok, 'o', ORANGE), (off, 'D', BLUE)):
        count = {}
        for r in S:
            count[r[1], r[3] - base(r[0])] = count.get((r[1], r[3] - base(r[0])), 0) + 1
        for (x, y), n in count.items():
            a.plot(x, y, mark, color=c, ms=15 + 5 * math.sqrt(n), mec=BG, mew=1.5)
            a.text(x, y, str(n), ha='center', va='center', fontsize=13, fontweight='bold',
                   color='#0d0e1a')
    if off:
        for r in off:
            print('off the law:', r, 'law', base(r[0]) + r[1])
            if r[4]:
                a.annotate(r[4], (r[1], r[3] - base(r[0])), (-16, 0), textcoords='offset points',
                           ha='right', va='center', fontsize=12.5)
    a.set(xlabel='index of the point configuration', ylabel='index of the surface − (2N² − N − 2)',
          xlim=(-.6, m + .6), ylim=(-.6, max(r[3] - base(r[0]) for r in rows) + 1))
    a.set_title('Excess index (numbers count surfaces)')
    save(fig, '11_index_law.png')


PARTS = dict(mountain_pass=mountain_pass, census=census, price=price, towers=towers,
             index_law=index_law)

if __name__ == '__main__':
    for part in sys.argv[1:] or PARTS:
        PARTS[part]()
