/* wallenum.c -- exhaustive enumeration of orientable wallsystems (see src/wallsystem.py)
 *
 * Usage: wallenum n C nloops prune a0 b0 a1 b1 ... a_{n-1} b_{n-1}
 *
 * Enumerates every diagram with the given endpoint matching, `nloops` closed walls and
 * exactly C crossings: every distribution of the 2C crossing occurrences over the walls
 * (with degree >= side-path bound L(gap) when prune=1, loops >= 1), every pairing of
 * occurrences into crossings (self- and repeated crossings included) and every sign
 * vector.  Prints one line:  count  iso_count  genus:count ...  (isometric fillings).
 *
 * prune=2 additionally applies the turning-path lemma while pairing occurrences: walk
 * along one side of arc w from an endpoint to its crossing x with arc u (i walls
 * crossed), then along u (without crossing it) to one of u's endpoints (r more walls).
 * Which u-direction is reachable on which side of w depends on the sign of x, so for
 * at least one sign both sides must satisfy  i + r >= circ(start segment, end segment).
 *
 * Conventions match src/wallsystem.py exactly (rotation system, face tracing, first
 * occurrence = smaller slot index in the concatenation arcs..., loops...).
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define MAXW 16
#define MAXS 64
#define MAXE (MAXS + 64)
#define MAXD (2 * MAXE)

static int n, n2, C, NL, W, prune;
static int A[MAXW], B[MAXW], deg[MAXW], start[MAXW];
static int lab[MAXS], partner[MAXS];
static long long cnt = 0, iso_cnt = 0, genus_cnt[64];
static int lemma_viol = 0;

static int circ(int a, int b) {
    int d = ((a - b) % n2 + n2) % n2;
    return d < n2 - d ? d : n2 - d;
}
static int Lb(int k) { return k == n ? n - 1 : k + 1; }

/* ---- per-pairing static structure ---- */
static int nedges, in_d[MAXS], out_d[MAXS], bwd[32], is_wall[MAXE];
static int rot[MAXD], face[MAXD];

static void build_static(void) {
    nedges = n2;
    for (int k = 0; k < n2; k++) is_wall[k] = 0;
    for (int w = 0; w < W; w++) {
        int s0 = start[w], d = deg[w];
        if (w < n) {
            for (int i = 0; i <= d; i++) {
                int e = nedges++;
                is_wall[e] = 1;
                int f = 2 * e, b = 2 * e + 1;
                if (i == 0) bwd[A[w]] = f; else out_d[s0 + i - 1] = f;
                if (i == d) bwd[B[w]] = b; else in_d[s0 + i] = b;
            }
        } else {
            for (int i = 0; i < d; i++) {
                int e = nedges++;
                is_wall[e] = 1;
                out_d[s0 + i] = 2 * e;
                in_d[s0 + (i + 1) % d] = 2 * e + 1;
            }
        }
    }
    for (int k = 0; k < n2; k++) {
        int tn = 2 * k, tp = 2 * ((k - 1 + n2) % n2) + 1, w = bwd[k];
        rot[tn] = w; rot[w] = tp; rot[tp] = tn;
    }
}

static int nfirst, firsts[MAXS];
static int turn = 0;            /* turning-path pruning on/off */
static int wall_of[MAXS];
static long long pruned_pairs = 0;

/* Turning-path lemma (sign-free necessary condition), see header. */
static int seg_min(int st, int ep) { /* min circ(st, segment adjacent to endpoint ep) */
    int x = circ(st, (ep - 1 + n2) % n2), y = circ(st, ep);
    return x < y ? x : y;
}
static int walk_ok(int s, int t) {
    int w = wall_of[s], u = wall_of[t];
    if (w >= n || u >= n) return 1;
    int i = s - start[w], j = t - start[u];
    for (int dir = 0; dir < 2; dir++) {
        int steps = dir == 0 ? i : deg[w] - 1 - i;
        int sp = dir == 0 ? A[w] : B[w];
        int st[2] = {(sp - 1 + n2) % n2, sp};
        int r[2] = {j, deg[u] - 1 - j}, ep[2] = {A[u], B[u]};
        int any = 0;
        for (int sg = 0; sg < 2 && !any; sg++) {
            int ok = 1;
            for (int k = 0; k < 2; k++) {
                int du = sg ^ k;
                if (steps + r[du] < seg_min(st[k], ep[du])) ok = 0;
            }
            any |= ok;
        }
        if (!any) return 0;
    }
    return 1;
}

static void eval_signs(void) {
    int nd = 2 * nedges;
    for (long long m = 0; m < (1LL << C); m++) {
        for (int i = 0; i < C; i++) {
            int p = firsts[i], q = partner[p];
            int ao = out_d[p], ai = in_d[p], bo = out_d[q], bi = in_d[q];
            if ((m >> i) & 1) { /* sign -1 */
                rot[ao] = bi; rot[bi] = ai; rot[ai] = bo; rot[bo] = ao;
            } else {
                rot[ao] = bo; rot[bo] = ai; rot[ai] = bi; rot[bi] = ao;
            }
        }
        cnt++;
        for (int d = 0; d < nd; d++) face[d] = -1;
        int nf = 0;
        for (int d0 = 0; d0 < nd; d0++) {
            if (face[d0] >= 0) continue;
            int d = d0;
            while (face[d] < 0) { face[d] = nf; d = rot[d ^ 1]; }
            nf++;
        }
        int outer = face[0], ok = 1, oc = 0;
        for (int k = 0; k < n2 && ok; k++) if (face[2 * k] != outer) ok = 0;
        if (!ok) continue;
        for (int d = 0; d < nd; d++) oc += face[d] == outer;
        if (oc != n2) continue;
        /* adjacency (wall edges) */
        static int adjh[MAXD], adjn[2 * MAXD], adjv[2 * MAXD];
        int na = 0;
        for (int f = 0; f < nf; f++) adjh[f] = -1;
        for (int e = 0; e < nedges; e++) {
            int f1 = face[2 * e], f2 = face[2 * e + 1];
            /* connectivity uses all edges; distances only wall edges.  The boundary
               edges only touch the outer face, so the outer face is reached iff some
               segment face is; we check connectivity via wall edges from segments. */
            if (!is_wall[e] || f1 == f2) continue;
            adjv[na] = f2; adjn[na] = adjh[f1]; adjh[f1] = na++;
            adjv[na] = f1; adjn[na] = adjh[f2]; adjh[f2] = na++;
        }
        static int dist[MAXD], q[MAXD];
        int iso = 1;
        for (int a = 0; a < n2 && iso; a++) {
            for (int f = 0; f < nf; f++) dist[f] = -1;
            int src = face[2 * a + 1], qh = 0, qt = 0;
            dist[src] = 0; q[qt++] = src;
            while (qh < qt) {
                int u = q[qh++];
                for (int j = adjh[u]; j >= 0; j = adjn[j]) {
                    int v = adjv[j];
                    if (dist[v] < 0) { dist[v] = dist[u] + 1; q[qt++] = v; }
                }
            }
            if (a == 0) { /* connectivity: every non-outer face reached */
                for (int f = 0; f < nf; f++) if (f != outer && dist[f] < 0) iso = 0;
            }
            for (int b = 0; b < n2 && iso; b++) {
                int x = dist[face[2 * b + 1]];
                if (x < circ(a, b)) iso = 0;
            }
        }
        if (!iso) continue;
        int V = n2 + C, chi = V - nedges + nf, g = (2 - chi) / 2;
        iso_cnt++;
        genus_cnt[g]++;
        for (int w = 0; w < n; w++) if (deg[w] < Lb(circ(A[w], B[w]))) lemma_viol++;
    }
}

static void pairings(int s) {
    while (s < 2 * C && partner[s] >= 0) s++;
    if (s >= 2 * C) {
        /* label crossings in order of first occurrence */
        nfirst = 0;
        for (int i = 0; i < 2 * C; i++) if (partner[i] > i) firsts[nfirst++] = i;
        eval_signs();
        return;
    }
    for (int t = s + 1; t < 2 * C; t++) {
        if (partner[t] >= 0) continue;
        if (turn && !(walk_ok(s, t) && walk_ok(t, s))) { pruned_pairs++; continue; }
        partner[s] = t; partner[t] = s;
        pairings(s + 1);
        partner[s] = -1; partner[t] = -1;
    }
}

static int mins[MAXW];

static void comps(int w, int left) {
    if (w == W - 1) {
        if (left < mins[w]) return;
        deg[w] = left;
        int s = 0;
        for (int i = 0; i < W; i++) {
            start[i] = s;
            for (int k = 0; k < deg[i]; k++) wall_of[s + k] = i;
            s += deg[i];
        }
        build_static();
        for (int i = 0; i < 2 * C; i++) partner[i] = -1;
        pairings(0);
        return;
    }
    int rest = 0;
    for (int i = w + 1; i < W; i++) rest += mins[i];
    for (int x = mins[w]; x <= left - rest; x++) { deg[w] = x; comps(w + 1, left - x); }
}

int main(int argc, char **argv) {
    if (argc < 5) { fprintf(stderr, "usage\n"); return 1; }
    n = atoi(argv[1]); C = atoi(argv[2]); NL = atoi(argv[3]); prune = atoi(argv[4]);
    turn = prune >= 2;
    n2 = 2 * n; W = n + NL;
    for (int i = 0; i < n; i++) { A[i] = atoi(argv[5 + 2 * i]); B[i] = atoi(argv[6 + 2 * i]); }
    for (int w = 0; w < W; w++)
        mins[w] = w < n ? (prune ? Lb(circ(A[w], B[w])) : 0) : 1;
    comps(0, 2 * C);
    printf("%lld %lld %d", cnt, iso_cnt, lemma_viol);
    for (int g = 0; g < 64; g++) if (genus_cnt[g]) printf(" %d:%lld", g, genus_cnt[g]);
    printf("\n");
    return 0;
}
