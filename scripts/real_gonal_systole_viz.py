#!/usr/bin/env python3
"""Figures for the real-gonal conformal systole attack (scripts/real_gonal_systole.py)."""
import glob
import json
import math
import sys

import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
import numpy as np
from matplotlib.collections import LineCollection, PolyCollection
from matplotlib.colors import PowerNorm
from matplotlib.lines import Line2D

D = 'results/real_gonal_systole'
BG, INK, INK2 = '#0d1017', '#efefef', '#a9adb5'
SHEET = ['#338ced', '#e76624', '#00a888']
PCOL = {(1, 0, 2): '#d28e05', (0, 2, 1): '#e24d8b', (2, 1, 0): '#9887ef'}
PNAME = {(1, 0, 2): 'swaps sheets 0,1', (0, 2, 1): 'swaps sheets 1,2',
         (2, 1, 0): 'swaps sheets 0,2'}
plt.rcParams.update({'figure.facecolor': BG, 'axes.facecolor': BG, 'savefig.facecolor': BG,
                     'text.color': INK, 'axes.labelcolor': INK2, 'xtick.color': INK2,
                     'ytick.color': INK2, 'axes.edgecolor': '#3a3f4a', 'font.size': 11,
                     'grid.color': '#262b35', 'axes.spines.top': False,
                     'axes.spines.right': False, 'legend.frameon': False})


def rows(mode, level=3):
    try:
        return [json.loads(x) for x in open(f'{D}/{mode}_L{level}.jsonl')]
    except FileNotFoundError:
        return []


def frame(view):
    z = np.array(view, float) / np.linalg.norm(view)
    x = np.cross([0, 0, 1], z)
    x /= np.linalg.norm(x)
    return np.stack([x, np.cross(z, x), z])


def globe(ax, V, F, val, cmap, norm, view, sub=2):
    """Orthographic, front-facing, Gouraud-smoothed by midpoint subdivision."""
    P = V @ frame(view).T
    for _ in range(sub):
        a, b, c = F.T
        n = len(P)
        E = np.sort(np.concatenate([F[:, [0, 1]], F[:, [1, 2]], F[:, [2, 0]]]), 1)
        U, inv = np.unique(E, axis=0, return_inverse=True)
        inv = inv.reshape(3, -1) + n
        m = P[U].mean(1)
        P = np.concatenate([P, m / np.linalg.norm(m, axis=1)[:, None]])
        val = np.concatenate([val, val[U].mean(1)])
        F = np.concatenate([np.stack(t, 1) for t in (
            (a, inv[0], inv[2]), (b, inv[1], inv[0]), (c, inv[2], inv[1]), tuple(inv))])
    T = P[F]
    front = T[:, :, 2].mean(1) > 0
    T, v = T[front], val[F].mean(1)[front]
    col = cmap(norm(v))
    col[:, :3] *= (0.62 + 0.38 * T[:, :, 2].mean(1))[:, None]
    ax.add_collection(PolyCollection(T[:, :, :2], facecolors=col, edgecolors=col,
                                     linewidths=0.25))
    ax.set_xlim(-1.06, 1.06)
    ax.set_ylim(-1.06, 1.06)
    ax.set_aspect('equal')
    ax.axis('off')


def marks(ax, z, view, labels=False):
    R = frame(view)
    for faces, perm in zip(z['cut_faces'], z['cut_perm']):
        q = z['fcen'][faces.astype(int)] @ R.T
        c = PCOL[tuple(int(t) for t in perm)]
        seg = np.stack([q[:-1], q[1:]], 1)
        seg = seg[seg[:, :, 2].min(1) > 0]
        ax.add_collection(LineCollection(seg[:, :, :2], colors=c, linewidths=2.4))
        e = q[[0, -1]]
        e = e[e[:, 2] > 0]
        ax.scatter(e[:, 0], e[:, 1], s=46, c=c, edgecolors='white', linewidths=1.1, zorder=5)


def perm_legend(fig, z, y=0.02):
    ps = sorted({tuple(int(t) for t in p) for p in z['cut_perm']})
    fig.legend(handles=[Line2D([], [], color=PCOL[p], marker='o', mec='white', lw=2.4,
                               label=f'branch cut: {PNAME[p]}') for p in ps],
               loc='lower center', ncol=3, bbox_to_anchor=(0.5, y), labelcolor=INK)


def fig_density(path, out, title):
    z = np.load(path, allow_pickle=True)
    meta = json.loads(str(z['meta']))
    rho, V, F = z['rho'], z['V'], z['F']
    sig = rho.sum(1)
    view = z['fcen'][int(z['cut_faces'][0][0])] + np.array([.25, .35, .3])
    norm = PowerNorm(.55, 0, np.quantile(sig, .985))
    fig, axs = plt.subplots(2, 4, figsize=(17, 9.6))
    fig.subplots_adjust(left=.05, right=.92, top=.84, bottom=.1, wspace=.03, hspace=.05)
    tau = z['tau'][:3] % 3
    for j in range(4):
        v = rho[:, j] if j < 3 else sig
        for i, s in enumerate((1, -1)):
            globe(axs[i, j], V, F, v, plt.cm.inferno, norm, s * view)
            marks(axs[i, j], z, s * view)
        axs[0, j].set_title(f'Sheet {j}  ({100 * meta["sheet_share"][j]:.0f}% of area, '
                            f'τ → sheet {tau[j]})' if j < 3 else 'Push-forward σ (sum of sheets)',
                            fontsize=12.5)
    for i, t in enumerate(('front', 'antipodal side')):
        axs[i, 0].text(-1.2, 0, t, rotation=90, va='center', color=INK2, fontsize=12)
    cb = fig.colorbar(plt.cm.ScalarMappable(norm, plt.cm.inferno), cax=fig.add_axes(
        [.94, .2, .012, .55]), extend='max')
    cb.set_label('conformal density ρ (round metric = 1; root scale)')
    cb.outline.set_visible(False)
    fig.suptitle(title + f'\nminimal area = {meta["R_ub"]:.3f} × that of the round sphere,  '
                 f'κ = {meta["kappa"]:.2f}', fontsize=16)
    perm_legend(fig, z)
    fig.savefig(f'{D}/{out}', dpi=300)
    plt.close(fig)


def fig_arcs(path, out):
    """Support of the dual optimum: extremal measure on tau-displacement paths."""
    z = np.load(path, allow_pickle=True)
    V, F, d = z['V'], z['F'], int(z['d'])
    lam = z['lam']
    view = z['fcen'][int(z['cut_faces'][0][0])] + np.array([.25, .35, .3])
    fig, axs = plt.subplots(2, 3, figsize=(15, 10.6))
    fig.subplots_adjust(left=.05, right=.97, top=.87, bottom=.08, wspace=.02, hspace=.04)
    segs = {s: ([], []) for s in range(d)}
    for p, w in zip(z['paths'], lam):
        p = p.astype(int)
        # a path and its tau-image carry the same weight
        for q in (p, z['tau'][p]):
            vv, ss = q // d, q % d
            for k in range(len(q) - 1):
                if ss[k] == ss[k + 1]:
                    segs[ss[k]][0].append((vv[k], vv[k + 1]))
                    segs[ss[k]][1].append(w)
    agg = {}
    for s in range(d):
        e = np.sort(np.array(segs[s][0]).reshape(-1, 2), 1)
        U, inv = np.unique(e, axis=0, return_inverse=True)
        agg[s] = (U, np.bincount(inv.ravel(), weights=segs[s][1]))
    top = np.quantile(np.concatenate([agg[s][1] for s in agg]), .97)
    for s in range(d):
        for i, sg in enumerate((1, -1)):
            ax = axs[i, s]
            R = frame(sg * view)
            globe(ax, V, F, np.ones(len(V)) * .1, plt.cm.Greys_r, plt.Normalize(0, 1),
                  sg * view, sub=1)
            U, w = agg[s]
            q = V[U] @ R.T
            ok = q[:, :, 2].min(1) > 0
            t = np.clip(w[ok] / top, 0, 1)
            o = np.argsort(t)
            ax.add_collection(LineCollection(q[ok][o][:, :, :2],
                                             colors=plt.cm.plasma(.12 + .88 * t[o]),
                                             linewidths=.3 + 2.4 * t[o]))
            marks(ax, z, sg * view)
        axs[0, s].set_title(f'Sheet {s}', fontsize=13)
    for i, t in enumerate(('front', 'antipodal side')):
        axs[i, 0].text(-1.2, 0, t, rotation=90, va='center', color=INK2, fontsize=12)
    fig.suptitle('Extremal bundle of real-systolic paths x → τx\n'
                 'colour and width: how much of the dual measure (the lower-bound certificate) '
                 'runs along each edge', fontsize=15)
    perm_legend(fig, z, .015)
    fig.savefig(f'{D}/{out}', dpi=300)
    plt.close(fig)


FAM = [('g2', 'X genus 2, τ keeps sheets'), ('g4', 'X genus 4, τ keeps sheets'),
       ('g6', 'X genus 6, τ keeps sheets'), ('g2tw', 'X genus 2, τ swaps two sheets'),
       ('g4tw', 'X genus 4, τ swaps two sheets'), ('g6tw', 'X genus 6, τ swaps two sheets')]


def fig_moduli():
    R = rows('sweep')
    fig, (a, b) = plt.subplots(1, 2, figsize=(16, 7), width_ratios=(1.15, 1))
    fig.subplots_adjust(left=.18, right=.97, top=.84, bottom=.11, wspace=.16)
    rng = np.random.default_rng(0)
    for i, (f, lab) in enumerate(FAM):
        x = [r['R_ub'] for r in R if r['family'] == f]
        a.scatter(x, i + rng.uniform(-.17, .17, len(x)), s=75, alpha=.95,
                  c=SHEET[1] if 'tw' in f else SHEET[0], edgecolors=BG, linewidths=1.2)
    a.set_yticks(range(6), [t for _, t in FAM], color=INK)
    a.axvline(1, color=INK, lw=1.4, ls='--')
    a.text(1.02, 5.62, 'conjectured floor (R = 1)', fontsize=10, color=INK)
    a.set(xlim=(.9, 3.1), ylim=(-.6, 5.9), xlabel='R = minimal area / minimal area on the sphere')
    a.grid(axis='x')
    a.set_title('Minimal area by family of curves', loc='left')
    k = np.linspace(1, 3, 100)
    b.fill_between(k, 0, 1 / k, color='#3a3f4a', lw=0)
    b.plot(k, k * 0 + 1, '--', color=INK, lw=1.4)
    b.text(1.06, .3, 'excluded by the real-gonal\nPu inequality (R < 1/κ)', color=INK)
    for tw, c, l in ((0, SHEET[0], 'τ keeps sheets'), (1, SHEET[1], 'τ swaps two sheets')):
        P = [r for r in R + rows('degen') + rows('adversary') if ('tw' in r['family']) == tw]
        b.scatter([r['kappa'] for r in P], [r['R_ub'] for r in P], s=60, c=c, label=l,
                  edgecolors=BG, linewidths=1)
    b.set(xlim=(1, 3.05), ylim=(0, 3.1), xlabel='κ (1 = one sheet carries all area, 3 = equal)',
          ylabel='R')
    b.grid()
    b.legend(loc='upper left', labelcolor=INK)
    b.set_title('Minimal area against sheet concentration', loc='left')
    n = len(R) + len(rows('degen')) + len(rows('adversary'))
    fig.suptitle(f'{n} real trigonal curves solved: none falls below the conjectured floor',
                 fontsize=16, x=.02, ha='left')
    fig.savefig(f'{D}/fig4_moduli.png', dpi=300)
    plt.close(fig)


def fig_search():
    dg, ad = rows('degen'), rows('adversary')
    fig, (a, b) = plt.subplots(1, 2, figsize=(16, 6.6))
    fig.subplots_adjust(left=.06, right=.97, top=.84, bottom=.12, wspace=.16)
    a.plot([r['cut_len'] - 1 for r in dg], [r['R_ub'] for r in dg], '-o', color=SHEET[0], lw=2,
           ms=8)
    a.set(xlabel='branch-cut length (mesh faces)', ylabel='R')
    a.set_title('Pinching: branch points pulled together', loc='left')
    x = [r['step'] for r in ad]
    y = [r['R_ub'] for r in ad]
    b.scatter(x, y, s=55, color=SHEET[1], label='trial curve', edgecolors=BG)
    b.step(x, np.minimum.accumulate(y), where='post', color=SHEET[0], lw=2, label='best so far')
    b.set(xlabel='search step', ylabel='R')
    b.set_title('Counterexample hunt: local descent in moduli', loc='left')
    b.legend(labelcolor=INK)
    for ax in (a, b):
        ax.axhline(1, color=INK, ls='--', lw=1.4)
        ax.text(ax.get_xlim()[0], 1.02, ' conjectured floor', color=INK, fontsize=10)
        ax.set_ylim(.9, None)
        ax.grid()
    fig.suptitle('Genus-4 curves with τ swapping two sheets (genus-2 fillings)', fontsize=16,
                 x=.02, ha='left')
    fig.savefig(f'{D}/fig5_search.png', dpi=300)
    plt.close(fig)


def fig_brackets():
    R = rows('sweep')
    fig, axs = plt.subplots(2, 3, figsize=(16, 8.6), sharey=True)
    fig.subplots_adjust(left=.06, right=.97, top=.86, bottom=.08, hspace=.32, wspace=.07)
    cal = json.load(open(f'{D}/calib_L3.json'))['ub']
    for ax, (f, lab) in zip(axs.flat, FAM):
        r = next(r for r in R if r['family'] == f)
        it = [h['it'] for h in r['hist']]
        lo, up = ([h[k] / cal for h in r['hist']] for k in ('lb', 'ub'))
        ax.fill_between(it, lo, up, color='#262b35', lw=0)
        ax.plot(it, up, color=SHEET[1], lw=2, label='upper bound (feasible metric)')
        ax.plot(it, lo, color=SHEET[0], lw=2, label='lower bound (dual certificate)')
        ax.axhline(1, color=INK, ls='--', lw=1.2)
        ax.set_title(lab, loc='left', fontsize=12)
        ax.set_ylim(.8, 3.15)
        ax.grid()
    fig.legend(*axs[0, 0].get_legend_handles_labels(), labelcolor=INK, ncol=2,
               loc='upper right', bbox_to_anchor=(.98, .985))
    axs[1, 1].set_xlabel('cutting-plane iteration')
    axs[0, 0].set_ylabel('R')
    axs[1, 0].set_ylabel('R')
    fig.suptitle('Each discrete optimum is bracketed from both sides', fontsize=16, x=.02,
                 ha='left')
    fig.savefig(f'{D}/fig6_brackets.png', dpi=300)
    plt.close(fig)


if __name__ == '__main__':
    best = sys.argv[1] if len(sys.argv) > 1 else sorted(glob.glob(f'{D}/g4tw_s*_L3.npz'))[0]
    fig_density(best, 'fig1_extremal_swapped.png',
                'Extremal metric on a genus-4 real trigonal curve, τ swapping sheets 1 and 2')
    fig_density(sorted(glob.glob(f'{D}/g4_s*_L3.npz'))[0], 'fig2_extremal_kept.png',
                'Extremal metric on a genus-4 real trigonal curve, τ keeping every sheet')
    fig_arcs(best, 'fig3_systolic_paths.png')
    fig_moduli()
    fig_search()
    fig_brackets()
