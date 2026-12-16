"""K21 driver: the pair (27,27) at one face length K as ORun texts (RCert trees) for `R3P.r_pairAt_of_runs`.

The CTC generator `CTC/scripts/ctc_pairgen.py` (read only, exec'd as S14's s14_ctc27.py does) in mode D, every
overlapping class that is not rigid, T1 budget 200000 (as S14/S2024). `survivor` is wrapped: at a complete state
where the CTC generator finds no leaf (a FAIL state of S2024), the leaf is a t1f leaf (T1 with free f-positions,
`RCert.t1f`). The cycle is found by my own search on the Lean labelling and checked by my own model of the Lean
`t1fCheck` (`HK/S4/R3Cert.lean`, with `faceList`, `labFace`, `lkp` of `HK/S3/TreeCore.lean`); R3P's code is not used.
The CCert run texts become ORun texts by renaming `CCert.` to `RCert.` (same node / nodeR / x / dl clauses in
`chkC` and `chkR`; `ORun` has the fields of `CRun`).
Usage: k21_gen.py K OUT.pkl [S2024_FAILS.pkl]"""
import sys, time, collections, pickle, re
CTCS = '/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/CTC/scripts/'
_ARGV_K = list(sys.argv)
sys.argv = ['x']
exec(open(CTCS + 'ctc_pairgen.py').read().rsplit("if __name__ == '__main__':", 1)[0])
sys.argv = _ARGV_K
LV2.BUDGET = 200000
U7 = (4, 8, 16, 32, 64, 128)
SEARCH_BUDGET = 10 ** 7


# ---- my model of the Lean definitions ----
def lean_faceList(P):
    """faceList P = (0, range L) :: (faces1.map (1, .) ++ faces2.map (2, .))."""
    fl = [(s, list(F)) for (s, F) in P.faces]
    assert fl[0] == (0, list(range(P.L))), 'face 0 is not f'
    sides = [s for s, _ in fl[1:]]
    assert all(s in (1, 2) for s in sides) and sides == sorted(sides), 'faces1 then faces2'
    return fl


def lean_lkp(st, key):
    for k, x in st:
        if k == key:
            return x
    return None


def lean_labFace(st, fc):
    s, cyc = fc
    return [v if s == 0 else lean_lkp(st, (s, v)) for v in cyc]


def lean_edgeOKf(FL, st, x, y, w):
    i, p = w
    if not (0 <= i < len(FL)):
        return False
    s, cyc = FL[i]
    n = len(cyc)
    if not (p < n):
        return False
    lab = lean_labFace(st, (s, cyc))
    a, b = lab[p], lab[(p + 1) % n]
    return (a == x and b == y) or (a == y and b == x)


def lean_t1fCheck(FL, st, w):
    cyc, edges = w['cyc'], w['edges']
    n = len(cyc)
    return (n in U7 and len(set(cyc)) == n and len(edges) == n and
            all(lean_edgeOKf(FL, st, cyc[q], cyc[(q + 1) % n], edges[q]) for q in range(n)))


def k21_t1f_search(FL, st):
    """A simple cycle of the labelled union graph with a length in U7 (shortest first), with one edge witness
    (face index, position) per edge, or None."""
    adj = collections.defaultdict(dict)
    for i, fc in enumerate(FL):
        lab = lean_labFace(st, fc)
        n = len(lab)
        for k in range(n):
            x, y = lab[k], lab[(k + 1) % n]
            if x is None or y is None or x == y:
                continue
            adj[x].setdefault(y, (i, k))
            adj[y].setdefault(x, (i, k))
    verts = sorted(adj)
    for length in U7:
        if len(verts) < length:
            break
        steps = 0
        for s0 in verts:
            stack = [(s0, (s0,))]
            while stack:
                v, path = stack.pop()
                steps += 1
                if steps > SEARCH_BUDGET:
                    raise RuntimeError('search budget')
                if len(path) == length:
                    if s0 in adj[v]:
                        cyc = list(path)
                        return {'cyc': cyc, 'edges': [adj[cyc[q]][cyc[(q + 1) % length]] for q in range(length)]}
                    continue
                for u in adj[v]:
                    if u > s0 and u not in path:
                        stack.append((u, path + (u,)))
    return None


def t1f_text(w):
    return 'RCert.t1f { cyc := [%s], edges := [%s] }' % (
        ', '.join(str(x) for x in w['cyc']), ', '.join('(%d, %d)' % (e[0], e[1]) for e in w['edges']))


_surv_orig = survivor
FAILS = []


def survivor(P, st, mode):  # noqa: F811 (rebinds the global used by emit_c)
    r = _surv_orig(P, st, mode)
    if r is not None:
        return r
    FL = lean_faceList(P)
    w = k21_t1f_search(FL, st)
    rec = {'st': list(st), 'w': w}
    FAILS.append(rec)
    if w is None:
        return ('fail', 'FAIL')
    assert lean_t1fCheck(FL, st, w)
    lab_st = {lab for _, lab in st}
    rec['free_f'] = sorted(x for x in w['cyc'] if x < P.L and x not in lab_st)
    rec['fresh'] = sorted(x for x in w['cyc'] if x >= P.L)
    return ('t1f', t1f_text(w))


_surv_text_orig = surv_text


def surv_text(surv):  # noqa: F811
    if surv[0] == 't1f':
        return surv[1]
    if surv[0] == 'fail':
        return 'FAIL'
    return _surv_text_orig(surv)


def count_leaves(t):
    return len(re.findall(r'RCert\.(x|dl|t1f)\b', t))


K = int(sys.argv[1])
out = sys.argv[2]
m = len(em.T[27]['path'])
res = {}
t0 = time.time()
for o in range(4):
    for a in range(K):
        if not (a < m or K < a + m):
            continue
        if rig(27, 27, o, a):
            continue
        FAILS.clear()
        r = try_emit_c(27, 27, o, K, a, 'D')
        assert r is not None
        nl, text, mode, t = r
        assert 'FAIL' not in text, ('open state', o, a)
        rtext = text.replace('CCert.', 'RCert.')
        assert 'CCert' not in rtext
        nleaf = count_leaves(rtext)
        nt1f = rtext.count('RCert.t1f')
        assert nleaf == nl + nt1f, (nleaf, nl, nt1f)
        assert nt1f == len(FAILS)
        res[(o, a)] = {'nl': nleaf, 'text': rtext, 'fails': [dict(f) for f in FAILS], 'nt1f': nt1f}
        print(o, a, 'leaves', nleaf, 't1f', nt1f, round(time.time() - t0, 1), flush=True)
pickle.dump(res, open(out, 'wb'))
tot = sum(v['nl'] for v in res.values())
print('K', K, 'runs', len(res), 'leaves', tot, 't1f', sum(v['nt1f'] for v in res.values()),
      'm', m, 'time', round(time.time() - t0, 1))
lens = collections.Counter(len(f['w']['cyc']) for v in res.values() for f in v['fails'])
print('t1f cycle lengths', dict(sorted(lens.items())))
nfree = collections.Counter(len(f['free_f']) for v in res.values() for f in v['fails'])
print('free (unoccupied) f-positions per cycle', dict(sorted(nfree.items())))
if len(sys.argv) > 3:
    old = pickle.load(open(sys.argv[3], 'rb'))
    norm = lambda s: sorted(((tuple(e[0]), e[1]) for e in s))
    for k, rec in old.items():
        mine = [norm(f['st']) for f in res[k]['fails']]
        theirs = [norm(s) for s in rec['fails']]
        print('S2024 compare', k, 'S2024', len(theirs), 'mine', len(mine), 'same list', mine == theirs)
    others = [k for k, v in res.items() if v['nt1f'] and k not in old]
    print('classes with t1f leaves not in S2024 pickle', others)
