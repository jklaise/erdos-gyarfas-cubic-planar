"""S17B stage 3 driver: RUNL, pair certification + FAM2, NC, F4/F4b on the arrangements left by MAX/RUN/FAM.

Order per arrangement (first kill): RUNL, FAM2, NC, F4, F4b.  Local models from s17b_lm.py, results cached by the
window content key (so identical local situations are searched once).
"""
import sys
import os
import json
import gzip
import time
import itertools

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import s17b_common as C
import s17b_arr as R
import s17b_kill as KL
import s17b_lm as LM

K = 17
U7 = C.U7
CACHE = {}
STATS = {'models': 0, 'cache_hits': 0, 'nodes': 0, 'capped': 0, 'base_bad': 0, 'cyc_capped': 0}
CAP = [100000]
L11 = [False]


def wkey(A, window, extra):
    """Content key of a local model: the tokens over window + extents of the clusters meeting it, relative."""
    W = sorted(set(p % K for p in window))
    cis = sorted(set(A.cl[p] for p in W if A.cl[p] is not None))
    rng = set(W) | set((p + 1) % K for p in W) | set((p - 1) % K for p in W)
    for ci in cis:
        rng |= set(A.clusters[ci]['pos'])
        rng |= {A.clusters[ci]['endP0'], A.clusters[ci]['endPL']}
    base = W[0]
    toks = []
    for p in sorted(rng, key=lambda q: (q - base) % K):
        c = A.cells[p]
        if c[0] == 'c':
            cl = A.clusters[c[1]]
            toks.append(((p - base) % K, 'c', cl['cls'], c[2], cis.index(c[1]) if c[1] in cis else -1))
        else:
            toks.append(((p - base) % K, 'g', A.sz[p] if p in W else 'x'))
    return (tuple(toks), tuple((p - base) % K for p in W), extra)


def local_refute(A, window, forced=(), forbid=(), witness_run=None):
    """forced / forbid: tuples of (pos_or_faceid, pos_or_faceid) pairs as face ids of the model."""
    key = wkey(A, window, (tuple(sorted(_rel_ids(A, window, forced))), tuple(sorted(_rel_ids(A, window, forbid))),
                           witness_run is not None, L11[0]))
    if key in CACHE:
        STATS['cache_hits'] += 1
        return CACHE[key]
    st, info = LM.refute(A, window, cap=CAP[0], forced_chords=forced, forbid=forbid, witness_run=witness_run,
                         l11=L11[0])
    STATS['models'] += 1
    STATS['nodes'] += info['nodes'] if info else 0
    if st == 'capped':
        STATS['capped'] += 1
    if st == 'base_bad':
        STATS['base_bad'] += 1
        STATS.setdefault('base_bad_examples', []).append(info['base_bad'])
    if info and info.get('cyc_capped'):
        STATS['cyc_capped'] += 1
    res = (st, info)
    CACHE[key] = res
    return res


def _rel_ids(A, window, pairs):
    """Face ids relative to the window start (for the cache key): chain and gap faces by relative position,
    tops by (window-local cluster index, name)."""
    W = sorted(set(p % K for p in window))
    base = W[0]
    cis = sorted(set(A.cl[p] for p in W if A.cl[p] is not None))
    out = []
    for a, b in pairs:
        out.append(tuple(sorted((_rel(A, a, base, cis), _rel(A, b, base, cis)))))
    return out


def _rel(A, fid, base, cis):
    if fid[0] == 'g':
        return ('p', (int(fid[1:]) - base) % K)
    ci_s, nm = fid[1:].split('.')
    ci = int(ci_s)
    cl = A.clusters[ci]
    g = R.kind(cl['cls']).g
    if nm in g.chain:
        return ('p', (cl['pos'][g.chain.index(nm)] - base) % K)
    return ('top', cis.index(ci) if ci in cis else -1, nm)


def face_id(A, p):
    c = A.cells[p]
    if c[0] == 'c':
        return 'c%d.%s' % (c[1], c[2])
    return 'g%d' % p


# ---------------------------------------------------------------------- RUNL
def runl_candidates(A):
    out = []
    for i in range(K):
        if not A.known[i]:
            continue
        pos = [i]
        for r in range(2, 16):
            q = (i + r - 1) % K
            if not A.known[q]:
                break
            ok = True
            unc = False
            for idx, p in enumerate(pos):
                d = r - 1 - idx
                if d == 1:
                    continue
                if d == 2 and A.is3[pos[idx + 1]]:
                    continue
                if A.adj[p] >> q & 1:
                    ok = False          # extra known adjacency: the boundary formula does not hold
                    break
                if not (A.cna[p] >> q & 1):
                    unc = True
            if not ok:
                break
            pos.append(q)
            # uncertain pairs anywhere inside the run?
            hasunc = any(not (A.cna[a] >> b & 1) and not (A.adj[a] >> b & 1)
                         for a, b in itertools.combinations(pos, 2))
            tot = sum(A.sz[p] for p in pos)
            inner3 = sum(1 for p in pos[1:-1] if A.is3[p])
            bnd = tot - 2 * (r - 1) - 2 * inner3
            if bnd in U7 and hasunc:
                out.append((list(pos), bnd))
    out.sort(key=lambda x: len(x[0]))
    return out


def runl(A):
    for pos, bnd in runl_candidates(A):
        st, info = local_refute(A, pos, witness_run=pos)
        if st == 'refuted':
            return (pos, bnd)
    return None


if __name__ == '__main__':
    pass


# ---------------------------------------------------------------------- blocked families (FAM2, NC clauses)
def fam_objects(A, runs):
    objs = []
    for p in range(K):
        if A.known[p]:
            objs.append((1 << p, (A.sz[p] - 2,), ('face', p)))
    for mask, pos, bnd in runs:
        objs.append((mask, (bnd - 2 * len(pos),), ('run', pos)))
    for ci, cl in enumerate(A.clusters):
        vals = KL.cluster_values(R.kind(cl['cls']).key)
        if vals:
            mask = 0
            for p in cl['pos']:
                mask |= 1 << p
            objs.append((mask, vals, ('cluster', ci, cl['cls'])))
    return objs


def blocked_families(A, max_unc=4, max_fams=3000):
    """Families of objects (disjoint, not next to each other, no ADJ cross pair) whose values can sum to 15 or 47,
    with their sets of UNC cross pairs (each pair = (p, q) positions, p < q).  Only minimal UNC sets are kept."""
    runs = A.runs()
    objs = fam_objects(A, runs)
    FULL = (1 << K) - 1
    prep = []
    for mask, vals, tag in objs:
        nb = mask | ((mask << 1) | (mask >> (K - 1))) & FULL | ((mask >> 1) | (mask << (K - 1))) & FULL
        poss = [p for p in range(K) if mask >> p & 1]
        noadj = FULL
        for p in poss:
            noadj &= ~A.adj[p]
        prep.append(((mask & -mask).bit_length() - 1, mask, vals, FULL & ~nb & noadj, tag, poss))
    prep.sort(key=lambda o: o[0])
    n = len(prep)
    cap = (1 << 48) - 1
    found = []
    chosen = []

    def unc_pairs(poss1, poss2):
        out = []
        for p in poss1:
            for q in poss2:
                if not (A.cna[p] >> q & 1):
                    out.append((min(p, q), max(p, q)))
        return out

    def dfs(j0, allowed, sums, unc):
        if len(found) >= max_fams:
            return
        for j in range(j0, n):
            low, mask, vals, comp, tag, poss = prep[j]
            if mask & ~allowed:
                continue
            new_unc = list(unc)
            for c in chosen:
                new_unc += unc_pairs(prep[c][5], poss)
            new_unc = sorted(set(new_unc))
            if len(new_unc) > max_unc:
                continue
            ns = 0
            for v in vals:
                ns |= (sums << v)
            ns &= cap
            if not ns:
                continue
            chosen.append(j)
            if (ns >> 15 & 1 or ns >> 47 & 1) and new_unc:
                found.append((tuple(new_unc), [prep[c][4] for c in chosen]))
            dfs(j + 1, allowed & comp, ns, new_unc)
            chosen.pop()

    dfs(0, FULL, 1, [])
    # keep minimal UNC sets
    found.sort(key=lambda f: len(f[0]))
    keep = []
    for u, fam in found:
        su = set(u)
        if any(set(k[0]) <= su for k in keep):
            continue
        keep.append((u, fam))
    return keep


# ---------------------------------------------------------------------- pair certification, FAM2
def window_between(p, q):
    """Smallest cyclic window containing positions p and q."""
    d1 = (q - p) % K
    d2 = (p - q) % K
    if d1 <= d2:
        return [(p + i) % K for i in range(d1 + 1)]
    return [(q + i) % K for i in range(d2 + 1)]


def certify(A, p, q, cert):
    key = (p, q)
    if key in cert:
        return cert[key]
    w = window_between(p, q)
    st, info = local_refute(A, w, forced=((face_id(A, p), face_id(A, q)),))
    ok = (st == 'refuted')
    cert[key] = ok
    return ok


def fam2(A, fams, cert):
    for u, fam in fams:
        if all(certify(A, p, q, cert) for p, q in u):
            return (u, fam)
    return None


# ---------------------------------------------------------------------- NC (L10, L11, L12)
def capacity(A):
    """Upper bound on the number of chords of each known f-neighbour: |X| minus the edges known to be shared
    (f-edge, the two spokes, other edges shared in the base model of the whole arrangement)."""
    M = LM.Model(A, range(K))
    S = LM.Search(M, cap=1)
    S.prepare()
    cap = {}
    for fi, f in enumerate(M.faces):
        if f['pos'] is None:
            continue
        p = f['pos']
        cy = f['cyc']
        n = len(cy)
        fv = {M.L_('v%d' % p), M.L_('v%d' % ((p + 1) % K))}
        shared = 0
        for k in range(n):
            a, b = cy[k], cy[(k + 1) % n]
            if a in fv and b in fv:
                shared += 1          # f-edge
                continue
            if a in fv or b in fv:
                shared += 1          # a spoke (always shared with the consecutive face)
                continue
            ra, rb = S.find(a), S.find(b)
            others = [gj for gj in range(len(M.faces)) if gj != fi and
                      ra in S.classes(gj) and rb in S.classes(gj)]
            if others:
                shared += 1
        cap[p] = f['size'] - shared
    return cap


def crosses(c1, c2):
    a, b = c1
    c, d = c2
    if len({a, b, c, d}) < 4:
        return False
    return LM._inside(a, b, c) != LM._inside(a, b, d)


def nc_feasible(clauses, capmap, limit=200000):
    """Is there a set of chords meeting every clause, pairwise non-crossing (L11), within capacity (L12)?
    Returns (feasible: bool or None if the search limit was hit, one solution)."""
    clauses = [tuple(c) for c in clauses]
    cnt = [0]

    def ok_add(ch, S, use):
        for c in S:
            if crosses(c, ch):
                return False
        for p in ch:
            if use.get(p, 0) + 1 > capmap.get(p, 99):
                return False
        return True

    def rec(S, use):
        cnt[0] += 1
        if cnt[0] > limit:
            raise _Lim()
        open_ = [c for c in clauses if not any(x in S for x in c)]
        if not open_:
            return list(S)
        best = None
        for c in open_:
            opts = [x for x in c if ok_add(x, S, use)]
            if best is None or len(opts) < len(best[1]):
                best = (c, opts)
            if not opts:
                return None
        for x in best[1]:
            S.add(x)
            for p in x:
                use[p] = use.get(p, 0) + 1
            r = rec(S, use)
            if r is not None:
                return r
            S.discard(x)
            for p in x:
                use[p] -= 1
        return None
    try:
        r = rec(set(), {})
    except _Lim:
        return None, None
    return (r is not None), r


class _Lim(Exception):
    pass


def hitting_sets(clauses, capmap, maxn=200):
    """Minimal chord sets meeting every clause, non-crossing, within capacity (up to maxn)."""
    clauses = [tuple(c) for c in clauses]
    out = []

    def rec(S, use, idx):
        if len(out) >= maxn:
            raise _Lim()
        open_ = [c for c in clauses if not any(x in S for x in c)]
        if not open_:
            for x in S:          # minimality: no element can be dropped
                if all(any(y in c for y in S if y != x) for c in clauses):
                    return
            out.append(frozenset(S))
            return
        c = min(open_, key=len)
        for x in c:
            if any(crosses(x, y) for y in S):
                continue
            if any(use.get(p, 0) + 1 > capmap.get(p, 99) for p in x):
                continue
            S2 = set(S)
            S2.add(x)
            use2 = dict(use)
            for p in x:
                use2[p] = use2.get(p, 0) + 1
            rec(frozenset(S2), use2, idx)
    try:
        rec(frozenset(), {}, 0)
    except _Lim:
        return None
    return sorted(set(out), key=len)


def window_cover(positions):
    """Smallest cyclic window containing all positions."""
    ps = sorted(set(positions))
    if len(ps) == 1:
        return ps
    best = None
    for i in range(len(ps)):
        start = ps[i]
        end = ps[i - 1]
        L = (end - start) % K + 1
        if best is None or L < best[0]:
            best = (L, start)
    return [(best[1] + j) % K for j in range(best[0])]


def forced_model(A, chords):
    """One local model over the smallest window containing the chords, chords forced, interleaving pairs 'none'."""
    pos = [p for c in chords for p in c]
    w = window_cover(pos)
    forced = tuple((face_id(A, a), face_id(A, b)) for a, b in chords)
    forbid = []
    for a in w:
        for b in w:
            if a < b and A.known[a] and A.known[b] and any(crosses((a, b), c) for c in chords):
                forbid.append((face_id(A, a), face_id(A, b)))
    st, info = local_refute(A, w, forced=forced, forbid=tuple(forbid))
    return st, w


# ---------------------------------------------------------------------- driver
def analyse(A):
    """First stage-3 kill: ('RUNL', ...), ('FAM2', ...), ('NC', ...), ('F4', ...), ('F4b', ...) or (None, reason)."""
    r = runl(A)
    if r:
        return 'RUNL', {'run': r[0], 'boundary': r[1]}
    fams = blocked_families(A)
    cert = {}
    r = fam2(A, fams, cert)
    if r:
        return 'FAM2', {'unc': r[0], 'family': [list(t) if isinstance(t, tuple) else t for t in r[1]]}
    clauses = []
    for u, fam in fams:
        c = tuple(pq for pq in u if not cert.get(pq, False))
        if c:
            clauses.append(c)
    if not clauses:
        return None, 'no blocked family'
    capmap = capacity(A)
    feas, sol = nc_feasible(clauses, capmap)
    if feas is False:
        return 'NC', {'clauses': len(clauses)}
    if feas is None:
        nc_note = 'NC search limit'
    else:
        nc_note = 'NC feasible'
    forced = sorted(set(c[0] for c in clauses if len(c) == 1))
    if forced:
        st, w = forced_model(A, forced)
        if st == 'refuted':
            return 'F4', {'chords': forced, 'window': w}
    hs = hitting_sets(clauses, capmap)
    if hs:
        allref = True
        for H in hs:
            st, w = forced_model(A, sorted(H))
            if st != 'refuted':
                allref = False
                break
        if allref:
            return 'F4b', {'hitting_sets': len(hs)}
    return None, '%s; clauses %d; hitting sets %s' % (nc_note, len(clauses), None if hs is None else len(hs))


def main():
    lo, hi = int(sys.argv[1]), int(sys.argv[2])
    CAP[0] = int(sys.argv[3]) if len(sys.argv) > 3 else 30000
    L11[0] = True
    nmax = int(sys.argv[4]) if len(sys.argv) > 4 else None
    pts = R.load_points()
    surv = {}
    with gzip.open(os.path.join(C.HERE, 's17b_stage2_survivors.jsonl.gz'), 'rt') as fh:
        for line in fh:
            r = json.loads(line)
            surv[r['i']] = r['survivors']
    tag = '%d_%d' % (lo, hi) + ('_n%d' % nmax if nmax else '')
    outp = os.path.join(C.HERE, 's17b_stage3_%s.jsonl.gz' % tag)
    t0 = time.time()
    with gzip.open(outp, 'wt') as fh:
        for i in range(lo, hi):
            ss = surv.get(i, [])
            if nmax:
                ss = ss[:nmax]
            if not ss:
                fh.write(json.dumps({'i': i, 'x': pts[i], 'res': {}}) + '\n')
                continue
            arrs, _ = R.enumerate_point(pts[i], keep=True)
            res = {}
            cnt = {}
            for s in ss:
                cells, clusters, sz, rot = arrs[s]
                A = KL.Arr(cells, clusters, sz)
                tool, info = analyse(A)
                res[s] = {'tool': tool, 'info': info, 'rot': rot}
                cnt[tool] = cnt.get(tool, 0) + 1
            fh.write(json.dumps({'i': i, 'x': pts[i], 'res': res}, default=str) + '\n')
            fh.flush()
            st = {k: v for k, v in STATS.items() if k != 'base_bad_examples'}
            print(i, pts[i], len(ss), cnt, st, '%.0fs' % (time.time() - t0), flush=True)


if __name__ == '__main__':
    main()
