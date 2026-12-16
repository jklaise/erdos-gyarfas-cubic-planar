"""S17B stage 2: kill tools MAX, RUN, FAM on the arrangements of s17b_arr.py (spec sections 3, 4).

Status of two f-neighbours (spec section 3): ADJ (consecutive; the two flanks of a 3-face; the two end flanks of a
common-end cluster (R-f); two chain faces of one cluster that share an edge in the type), CNA = certainly
non-adjacent (K3: a 3-face and a face that is not one of its flanks; pair rule a + b - 2 in U7 on known sizes; two
chain faces of one cluster that share no edge in the type), UNC otherwise.
MAX: own extension table (s17b_ext_table.json; also the K3t variant s17b_ext_table_k3t.json, reported apart).
RUN: positions i..i+r-1 (2 <= r <= 15), all sizes known, every pair at run distance 1 consecutive, every pair at
     run distance 2 around an inner 3-face its flank pair, every other pair CNA; boundary
     sum - 2(r - 1) - 2 #inner 3-faces in U7.
FAM: pairwise compatible objects (single faces s - 2; eligible runs boundary - 2r; clusters whose tops are all
     3-faces, values in TEXT_OMEGA cap APP_OMEGA minus 0), compatible = disjoint, not next to each other, every
     cross pair CNA; value sum in {15, -1, 47}.
"""
import sys
import os
import json
import gzip
import time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import s17b_common as C
import s17b_arr as R

K = 17
U7 = C.U7
FULL = (1 << K) - 1
TARGETS = (15, 47)          # -1 impossible: every object value is >= 1


def load_ext(name):
    tab = json.load(open(os.path.join(C.HERE, name)))
    by = {}
    for e in tab:
        by.setdefault(e['X'], []).append([(t, s) for t, s, _ in e['new']])
    return by


EXT = load_ext('s17b_ext_table.json')
EXT_K3T = load_ext('s17b_ext_table_k3t.json')


def cluster_values(key):
    g = C.geo(key)
    if any(g.size[t] != 3 for t in g.tops):
        return ()
    vals = sorted(set(C.TEXT_OMEGA[key]) & set(C.APP_OMEGA[key]) - {0})
    return tuple(vals)


class Arr:
    def __init__(self, cells, clusters, sz):
        self.cells = cells
        self.clusters = clusters
        self.sz = sz
        self.known = [s != 'B' for s in sz]
        self.is3 = [s == 3 for s in sz]
        self.cl = [c[1] if c[0] == 'c' else None for c in cells]
        self.fn = [c[2] if c[0] == 'c' else None for c in cells]
        self._status()

    def _status(self):
        adj = [0] * K
        cna = [0] * K
        sz, is3 = self.sz, self.is3
        endpairs = set()
        for cl in self.clusters:
            kd = R.kind(cl['cls'])
            if kd.common_end:
                a, b = cl['endP0'], cl['endPL']
                endpairs.add((a, b))
                endpairs.add((b, a))
        for p in range(K):
            for q in range(K):
                if p == q:
                    continue
                a = False
                if (q - p) % K in (1, K - 1):
                    a = True
                elif (q - p) % K == 2 and is3[(p + 1) % K]:
                    a = True
                elif (p - q) % K == 2 and is3[(q + 1) % K]:
                    a = True
                elif (p, q) in endpairs:
                    a = True
                elif self.cl[p] is not None and self.cl[p] == self.cl[q]:
                    g = R.kind(self.clusters[self.cl[p]]['cls']).g
                    if self.fn[q] in g.adj[self.fn[p]]:
                        a = True
                if a:
                    adj[p] |= 1 << q
                    continue
                c = False
                if is3[p] or is3[q]:
                    c = True
                elif self.known[p] and self.known[q] and (sz[p] + sz[q] - 2) in U7:
                    c = True
                elif self.cl[p] is not None and self.cl[p] == self.cl[q]:
                    c = True        # same cluster, no type edge (adjacent case handled above)
                if c:
                    cna[p] |= 1 << q
        self.adj = adj
        self.cna = cna

    # ---------------------------------------------------------------- MAX
    def max_kill(self, ext):
        for ci, cl in enumerate(self.clusters):
            key = R.kind(cl['cls']).key
            L = cl['L']
            for pat in ext.get(key, ()):
                ok = True
                for t, s in pat:
                    p = (cl['start'] + t) % K if cl['o'] == 1 else (cl['start'] + L - 1 - t) % K
                    if self.sz[p] != s:
                        ok = False
                        break
                if ok:
                    return (ci, cl['cls'], pat)
        return None

    # ---------------------------------------------------------------- RUN (+ eligible runs for FAM)
    def runs(self):
        out = []        # (mask, positions, boundary)
        for i in range(K):
            if not self.known[i]:
                continue
            pos = [i]
            for r in range(2, 16):
                q = (i + r - 1) % K
                if not self.known[q]:
                    break
                ok = True
                for idx, p in enumerate(pos):
                    d = r - 1 - idx
                    if d == 1:
                        continue
                    if d == 2 and self.is3[pos[idx + 1]]:
                        if not (self.adj[p] >> q & 1):
                            ok = False      # cannot happen (flank pair is ADJ by definition)
                        continue
                    if not (self.cna[p] >> q & 1):
                        ok = False
                        break
                if not ok:
                    break
                pos.append(q)
                tot = sum(self.sz[p] for p in pos)
                inner3 = sum(1 for p in pos[1:-1] if self.is3[p])
                bnd = tot - 2 * (r - 1) - 2 * inner3
                mask = 0
                for p in pos:
                    mask |= 1 << p
                out.append((mask, tuple(pos), bnd))
        return out

    def run_kill(self, runs):
        for mask, pos, bnd in runs:
            if bnd in U7:
                return (pos, bnd)
        return None

    # ---------------------------------------------------------------- FAM
    def fam_kill(self, runs):
        objs = []
        for p in range(K):
            if self.known[p]:
                objs.append((1 << p, (self.sz[p] - 2,), ('face', p)))
        for mask, pos, bnd in runs:
            objs.append((mask, (bnd - 2 * len(pos),), ('run', pos)))
        for ci, cl in enumerate(self.clusters):
            vals = cluster_values(R.kind(cl['cls']).key)
            if vals:
                mask = 0
                for p in cl['pos']:
                    mask |= 1 << p
                objs.append((mask, vals, ('cluster', ci, cl['cls'])))
        prepared = []
        for mask, vals, tag in objs:
            nb = mask | ((mask << 1) | (mask >> (K - 1))) & FULL | ((mask >> 1) | (mask << (K - 1))) & FULL
            comp = FULL & ~nb
            m = mask
            while m:
                low = m & -m
                p = low.bit_length() - 1
                comp &= self.cna[p]
                m ^= low
            low = (mask & -mask).bit_length() - 1
            prepared.append((low, mask, vals, comp, tag))
        prepared.sort(key=lambda o: o[0])
        n = len(prepared)
        cap = (1 << 48) - 1
        chosen = []

        def dfs(j0, allowed, sums):
            for j in range(j0, n):
                low, mask, vals, comp, tag = prepared[j]
                if mask & ~allowed:
                    continue
                ns = 0
                for v in vals:
                    ns |= (sums << v)
                ns &= cap
                if not ns:
                    continue
                chosen.append(j)
                for t in TARGETS:
                    if ns >> t & 1:
                        return t
                r = dfs(j + 1, allowed & comp, ns)
                if r is not None:
                    return r
                chosen.pop()
            return None

        t = dfs(0, FULL, 1)
        if t is None:
            return None
        fam = [prepared[j] for j in chosen]
        # recover one value assignment
        def assign(i, rem):
            if i == len(fam):
                return [] if rem == 0 else None
            for v in fam[i][2]:
                if v <= rem:
                    r = assign(i + 1, rem - v)
                    if r is not None:
                        return [v] + r
            return None
        vals = assign(0, t)
        return (t, [(f[4], v) for f, v in zip(fam, vals)])


def analyse_point(i, x):
    arrs, nsol = R.enumerate_point(x, keep=True)
    res = {}
    for s, (cells, clusters, sz, rot) in arrs.items():
        a = Arr(cells, clusters, sz)
        cp = lambda p: (p - rot) % K      # internal position -> position in the canonical string
        mk = a.max_kill(EXT)
        mk3 = a.max_kill(EXT_K3T)
        rs = a.runs()
        rk = a.run_kill(rs)
        fk = a.fam_kill(rs)
        tools = []
        if mk:
            tools.append('MAX')
        if rk:
            tools.append('RUN')
        if fk:
            tools.append('FAM')
        first = tools[0] if tools else None
        wit = None
        if first == 'MAX':
            cl = clusters[mk[0]]
            wit = ['cluster at %s' % sorted(cp(p) for p in cl['pos']), mk[1], mk[2]]
        elif first == 'RUN':
            wit = [[cp(p) for p in rk[0]], rk[1]]
        elif first == 'FAM':
            objs = []
            for tag, v in fk[1]:
                if tag[0] == 'face':
                    objs.append(['face', [cp(tag[1])], v])
                elif tag[0] == 'run':
                    objs.append(['run', [cp(p) for p in tag[1]], v])
                else:
                    objs.append(['cluster ' + tag[2], sorted(cp(p) for p in clusters[tag[1]]['pos']), v])
            wit = [fk[0], objs]
        res[s] = dict(tools=tools, first=first, wit=wit, max_k3t=bool(mk3))
    return res


def main():
    lo, hi = int(sys.argv[1]), int(sys.argv[2])
    pts = R.load_points()
    outp = os.path.join(C.HERE, 's17b_stage2_%d_%d.jsonl.gz' % (lo, hi))
    t0 = time.time()
    with gzip.open(outp, 'wt') as fh:
        for i in range(lo, hi):
            res = analyse_point(i, pts[i])
            cnt = {}
            for s, r in res.items():
                cnt[r['first']] = cnt.get(r['first'], 0) + 1
            fh.write(json.dumps({'i': i, 'x': pts[i], 'res': res}) + '\n')
            fh.flush()
            print(i, pts[i], len(res), cnt, '%.0fs' % (time.time() - t0), flush=True)


if __name__ == '__main__':
    main()
