/* rotplanar.c (coordinator, 2026-12-17): decide `IsPlanar G` exactly as written in
   Erdos64/Planar/Defs.lean, by brute force over all rotation systems, for comparison with an
   independent planarity test (nauty's planarg).

   Definition transcribed from Defs.lean:
   - darts: ordered pairs (u, v) of adjacent vertices; symm (u, v) = (v, u);
   - a rotation system: a permutation `rot` of the darts that keeps the tail of each dart and
     permutes the darts with a given tail in one cycle (one cyclic order per vertex);
   - facePerm = (symm).trans rot, that is, facePerm d = rot (symm d);
   - numFaces = number of classes of SameCycle facePerm = number of orbits (fixed points count);
   - IsConnectedPlanar H: H connected and (H has no edge, or some rotation system has
     #V + numFaces = #E + 2);
   - IsPlanar G: every connected component of G, as an induced subgraph, is IsConnectedPlanar.

   Input: graph6 lines (n <= 62) on stdin. Output: one line per graph, "<graph6> <verdict>",
   verdict P (IsPlanar), N (not IsPlanar), S (skipped: a component has more than LIMIT rotation
   systems). Usage: rotplanar [LIMIT]   (default 20000000) */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define MAXN 62
#define MAXD (MAXN * MAXN)

static int n, adj[MAXN][MAXN], deg[MAXN], nbr[MAXN][MAXN];
static int comp[MAXN];

static int parse_g6(const char *s) {
    int len = (int)strlen(s);
    while (len > 0 && (s[len - 1] == '\n' || s[len - 1] == '\r')) len--;
    if (len < 1) return -1;
    n = s[0] - 63;
    if (n < 0 || n > MAXN) return -1;
    memset(adj, 0, sizeof adj);
    int k = 0;
    for (int j = 1; j < n; j++)
        for (int i = 0; i < j; i++, k++) {
            int byte = 1 + k / 6, bit = 5 - k % 6;
            if (byte >= len) return -1;
            if (((s[byte] - 63) >> bit) & 1) adj[i][j] = adj[j][i] = 1;
        }
    for (int u = 0; u < n; u++) {
        deg[u] = 0;
        for (int v = 0; v < n; v++) if (adj[u][v]) nbr[u][deg[u]++] = v;
    }
    return 0;
}

/* all cyclic orders of the darts at one vertex, as successor maps on local positions */
static int nperm_list(int d) { int f = 1; for (int i = 2; i < d; i++) f *= i; return f; } /* (d-1)! */

static int ncomp_v, cv[MAXN];          /* vertices of the current component */
static int dart_of[MAXN][MAXN];        /* dart id of (u, v), or -1 */
static int dtail[MAXD], dhead[MAXD], ndart;
static int *orders[MAXN];              /* per component vertex: (deg-1)! orders, each deg ints (successor dart id) */
static int norders[MAXN];
static int rot[MAXD], seen[MAXD], stamp;

static void gen_orders(int u, int idx) {
    int d = deg[u];
    int cnt = d >= 1 ? nperm_list(d) : 1;
    norders[idx] = cnt;
    orders[idx] = (int *)malloc(sizeof(int) * (size_t)cnt * (size_t)(d > 0 ? d : 1));
    if (d <= 1) { if (d == 1) orders[idx][0] = dart_of[u][nbr[u][0]]; return; }
    /* permutations of positions 1..d-1, position 0 fixed first */
    int perm[MAXN], c[MAXN];
    for (int i = 0; i < d - 1; i++) { perm[i] = i + 1; c[i] = 0; }
    int m = d - 1, w = 0;
    /* Heap's algorithm over perm[0..m-1] */
    for (;;) {
        int seq[MAXN];
        seq[0] = 0;
        for (int i = 0; i < m; i++) seq[i + 1] = perm[i];
        int *o = orders[idx] + (size_t)w * d;
        /* o[local position p] = successor dart of the dart at local position p */
        for (int i = 0; i < d; i++) o[seq[i]] = dart_of[u][nbr[u][seq[(i + 1) % d]]];
        w++;
        int i = 1;
        while (i < m && c[i] >= i) { c[i] = 0; i++; }
        if (i >= m) break;
        if (i % 2 == 0) { int t = perm[0]; perm[0] = perm[i]; perm[i] = t; }
        else { int t = perm[c[i]]; perm[c[i]] = perm[i]; perm[i] = t; }
        c[i]++;
    }
    if (w != cnt) { fprintf(stderr, "internal error: %d orders, expected %d\n", w, cnt); exit(3); }
}

/* returns 1 if the component is IsConnectedPlanar, 0 if not, -1 if skipped */
static int component_planar(double limit) {
    int ne2 = 0;
    for (int i = 0; i < ncomp_v; i++) ne2 += deg[cv[i]];
    if (ne2 == 0) return 1;                       /* no edge */
    int ne = ne2 / 2;
    ndart = 0;
    for (int i = 0; i < ncomp_v; i++) {
        int u = cv[i];
        for (int j = 0; j < deg[u]; j++) {
            int v = nbr[u][j];
            dart_of[u][v] = ndart; dtail[ndart] = u; dhead[ndart] = v; ndart++;
        }
    }
    double space = 1;
    for (int i = 0; i < ncomp_v; i++) { int d = deg[cv[i]]; if (d >= 2) space *= nperm_list(d); }
    if (space > limit) return -1;
    for (int i = 0; i < ncomp_v; i++) gen_orders(cv[i], i);
    int choice[MAXN];
    for (int i = 0; i < ncomp_v; i++) choice[i] = 0;
    int found = 0;
    for (;;) {
        /* build rot from the chosen cyclic order at each vertex */
        for (int i = 0; i < ncomp_v; i++) {
            int u = cv[i], d = deg[u];
            int *o = orders[i] + (size_t)choice[i] * (d > 0 ? d : 1);
            for (int p = 0; p < d; p++) rot[dart_of[u][nbr[u][p]]] = o[p];
        }
        /* faces: orbits of facePerm d = rot(symm d) */
        stamp++;
        int faces = 0;
        for (int d0 = 0; d0 < ndart; d0++) {
            if (seen[d0] == stamp) continue;
            faces++;
            int d = d0;
            do { seen[d] = stamp; int s = dart_of[dhead[d]][dtail[d]]; d = rot[s]; } while (d != d0);
        }
        if (ncomp_v + faces == ne + 2) { found = 1; break; }
        int i = 0;
        while (i < ncomp_v) { if (++choice[i] < norders[i]) break; choice[i] = 0; i++; }
        if (i == ncomp_v) break;
    }
    for (int i = 0; i < ncomp_v; i++) free(orders[i]);
    return found;
}

int main(int argc, char **argv) {
    double limit = argc > 1 ? atof(argv[1]) : 2e7;
    static char line[8192];
    for (int u = 0; u < MAXN; u++) for (int v = 0; v < MAXN; v++) dart_of[u][v] = -1;
    while (fgets(line, sizeof line, stdin)) {
        if (line[0] == '>' || line[0] == '\n') continue;
        if (parse_g6(line) != 0) { fprintf(stderr, "bad graph6: %s", line); return 2; }
        for (int u = 0; u < n; u++) comp[u] = -1;
        int verdict = 1;   /* 1 planar, 0 not, -1 skipped */
        for (int s = 0; s < n && verdict != 0; s++) {
            if (comp[s] >= 0) continue;
            ncomp_v = 0; cv[ncomp_v++] = s; comp[s] = s;
            for (int h = 0; h < ncomp_v; h++)
                for (int j = 0; j < deg[cv[h]]; j++) { int v = nbr[cv[h]][j]; if (comp[v] < 0) { comp[v] = s; cv[ncomp_v++] = v; } }
            int r = component_planar(limit);
            if (r == 0) verdict = 0; else if (r < 0 && verdict == 1) verdict = -1;
        }
        int len = (int)strlen(line); while (len > 0 && (line[len - 1] == '\n' || line[len - 1] == '\r')) line[--len] = 0;
        printf("%s %c\n", line, verdict == 1 ? 'P' : verdict == 0 ? 'N' : 'S');
    }
    return 0;
}
