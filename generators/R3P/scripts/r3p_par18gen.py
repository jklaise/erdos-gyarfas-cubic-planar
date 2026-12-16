"""R3P PAR pairs at one size (12-08): exact runs (mode D, production leaf set) of every P-disjoint placement at n for
the pairs (2,11), (7,12), (11,11), (11,12); a complete state that no leaf closes gets a PAR leaf (Lean `RPCert.par`,
HK/S4/R3ParCert.lean; the witness is checked here by a mirror of `parChk`). Runs with a PAR leaf are `RPRun`s
(`RPCert` nodes on the paths to the PAR leaves, `RPCert.r` around every other subtree); the other runs are `RRun`s.
Modules (into OUTDIR): parts R3XP_<k1>_<k2>_n<N>_pNN (plain runs, as r3p_prod.pack) and the pair module
R3P<N>_<k1>_<k2> with `r3P<N>_<k1>_<k2>_pair` (r3_pairAt_of_runsP). Record: wd/prod_P<N>.jsonl.
Usage: r3p_par18gen.py OUTDIR N k1,k2 [...]"""
import sys, os, json, collections, itertools
_ARGS_PG = list(sys.argv)
sys.argv = ['x']
exec(open('/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/R3P/scripts/r3p_survext18.py').read().rsplit(
    "if __name__ == '__main__':", 1)[0])
sys.argv = _ARGS_PG


def edge_has(LB, x, y, i, p):
    if i >= len(LB):
        return False
    lab = LB[i]
    n = len(lab)
    if p >= n:
        return False
    a, b = lab[p], lab[(p + 1) % n]
    if a is None or b is None:
        return False
    return (a, b) == (x, y) or (a, b) == (y, x)


def distinct_chk(P, i, j):
    if i == j or i >= len(P.faces) or j >= len(P.faces):
        return False
    (si, Fi), (sj, Fj) = P.faces[i], P.faces[j]
    return (i == 0 and sj != 0) or (j == 0 and si != 0) or (si != 0 and si == sj) or len(Fi) != len(Fj)


def dl_dist(LB, i, j, k):
    if i == 0 or j == 0 or any(l is None for l in LB[j]) or k >= len(LB[i]) or LB[i][k] is None:
        return False
    return LB[i][k] not in LB[j]


def par_dist(P, LB, i, j, k):
    return distinct_chk(P, i, j) or dl_dist(LB, i, j, k) or dl_dist(LB, j, i, k)


def find_k(P, LB, i, j):
    for k in range(max(len(LB[i]), len(LB[j]))):
        if par_dist(P, LB, i, j, k):
            return k
    return None


def par_check(P, LB, a, b, c, ks, eab, eac, ebc, cyc, edges):
    """Mirror of parChk (HK/S4/R3ParCert.lean)."""
    kab, kac, kbc = ks
    ok = par_dist(P, LB, a, b, kab) and par_dist(P, LB, a, c, kac) and par_dist(P, LB, b, c, kbc)
    ok = ok and edge_has(LB, eab[0], eab[1], a, eab[2]) and edge_has(LB, eab[0], eab[1], b, eab[3])
    ok = ok and edge_has(LB, eac[0], eac[1], a, eac[2]) and edge_has(LB, eac[0], eac[1], c, eac[3])
    ok = ok and edge_has(LB, ebc[0], ebc[1], b, ebc[2]) and edge_has(LB, ebc[0], ebc[1], c, ebc[3])
    n = len(cyc)
    ok = ok and n >= 3 and len(set(cyc)) == n and len(edges) == n
    ok = ok and all(edge_has(LB, cyc[q], cyc[(q + 1) % n], edges[q][0], edges[q][1]) for q in range(n))
    ok = ok and cyc[:2] == [eab[0], eab[1]]
    ok = ok and (eac[0] not in cyc or eac[1] not in cyc) and (ebc[0] not in cyc or ebc[1] not in cyc)
    return ok


def bfs(adj, u, v, banned_e, banned_v):
    prev = {u: None}
    dq = collections.deque([u])
    while dq:
        x = dq.popleft()
        if x == v:
            break
        for y in sorted(adj[x]):
            if frozenset((x, y)) in banned_e or y in prev or (y in banned_v and y != v):
                continue
            prev[y] = x
            dq.append(y)
    if v not in prev:
        return None
    p = [v]
    while prev[p[-1]] is not None:
        p.append(prev[p[-1]])
    return p[::-1]


def par_lean(P, st):
    """A PAR witness as Lean text (`RPCert.par ...`), or None."""
    nf = len(P.faces)
    LB = [g.lab_face(P, st, i) for i in range(nf)]
    FE = []
    for i in range(nf):
        d = {}
        lab = LB[i]
        n = len(lab)
        for p in range(n):
            x, y = lab[p], lab[(p + 1) % n]
            if x is None or y is None or x == y:
                continue
            d.setdefault(frozenset((x, y)), p)
        FE.append(d)
    adj = collections.defaultdict(set)
    for d in FE:
        for e in d:
            x, y = tuple(e)
            adj[x].add(y)
            adj[y].add(x)
    for tri in itertools.combinations(range(nf), 3):
        for (a, b, c) in [(tri[0], tri[1], tri[2]), (tri[0], tri[2], tri[1]), (tri[1], tri[2], tri[0])]:
            ks = (find_k(P, LB, a, b), find_k(P, LB, a, c), find_k(P, LB, b, c))
            if None in ks:
                continue
            Eab = sorted(set(FE[a]) & set(FE[b]), key=sorted)
            Eac = sorted(set(FE[a]) & set(FE[c]), key=sorted)
            Ebc = sorted(set(FE[b]) & set(FE[c]), key=sorted)
            for e1 in Eab:
                for e2 in Eac:
                    for e3 in Ebc:
                        if len({e1, e2, e3}) < 3:
                            continue
                        for (x1, y1) in [tuple(sorted(e1)), tuple(sorted(e1))[::-1]]:
                            for z2 in sorted(e2 - {x1, y1}):
                                for z3 in sorted(e3 - {x1, y1}):
                                    path = bfs(adj, y1, x1, {e1, e2, e3}, {z2, z3})
                                    if path is None:
                                        continue
                                    cyc = [x1] + path[:-1]
                                    n = len(cyc)
                                    edges = []
                                    for q in range(n):
                                        u, v = cyc[q], cyc[(q + 1) % n]
                                        w = next(((i, FE[i][frozenset((u, v))]) for i in range(nf)
                                                  if frozenset((u, v)) in FE[i]), None)
                                        edges.append(w)
                                    if None in edges:
                                        continue
                                    x2, y2 = sorted(e2)
                                    x3, y3 = sorted(e3)
                                    eab = (x1, y1, FE[a][e1], FE[b][e1])
                                    eac = (x2, y2, FE[a][e2], FE[c][e2])
                                    ebc = (x3, y3, FE[b][e3], FE[c][e3])
                                    if not par_check(P, LB, a, b, c, ks, eab, eac, ebc, cyc, edges):
                                        continue
                                    return ('RPCert.par %d %d %d %d %d %d (%d, %d, %d, %d) (%d, %d, %d, %d) '
                                            '(%d, %d, %d, %d) { cyc := [%s], edges := [%s] }') % (
                                        a, b, c, ks[0], ks[1], ks[2], *eab, *eac, *ebc,
                                        ', '.join(str(x) for x in cyc),
                                        ', '.join('(%d, %d)' % e for e in edges))
    return None


_orig_full_D = _rleaf_full_D
PARCOUNT = collections.Counter()


def _full_D_par(P, st2):
    r = _orig_full_D(P, st2)
    if r is not None:
        return r
    w = par_lean(P, st2)
    if w is not None:
        PARCOUNT['par'] += 1
        return ('par', w)
    return None


_rleaf_full_D = _full_D_par


def has_par(t):
    if isinstance(t, str):
        return t.startswith('RPCert.par')
    return any(has_par(k) for k in t[4])


def rp_text(t):
    if isinstance(t, str):
        return t if t.startswith('RPCert.par') else 'RPCert.r (%s)' % t
    if not has_par(t):
        return 'RPCert.r (%s)' % ttext(t)
    return '%s [%s]' % (t[1].replace('RCert.', 'RPCert.'), ', '.join(rp_text(k) for k in t[4]))


def par_pair(k1, k2, n, outdir):
    m1, m2 = len(em.T[k1]['path']), len(em.T[k2]['path'])
    plain, parr, nopen = [], [], 0
    for o in range(4):
        for a in range(m1, n - m2 + 1):
            r = gen_run(k1, k2, o, n, a, 'D')
            nopen += r['open']
            (parr if has_par(r['tree']) else plain).append(r)
    rec = {'pair': [k1, k2], 'n': n, 'runs': len(plain) + len(parr), 'par_runs': [(r['o'], r['a']) for r in parr],
           'leaves': sum(r['leaves'] for r in plain + parr), 'par_leaves': sum(r['leaves'] for r in parr),
           'xopen': nopen}
    if nopen:
        return rec
    mods = []
    nmX = 'r3XP_%d_%d_n%d' % (k1, k2, n)
    partsX, namesX, oksX = pack(plain, nmX, k1, k2, 'X', n) if plain else ([], [], [])
    for pi, (body, pl) in enumerate(partsX, 1):
        mname = 'R3XP_%d_%d_n%d_p%02d' % (k1, k2, n, pi)
        text = HEADS % (k1, k2, ', exact runs without PAR at face length %d, part %d of %d (%d leaves)' % (
            n, pi, len(partsX), pl), 'public import Erdos64.Planar.HK.S4.R3Cert')
        text += '\n' + '\n'.join(body) + '\nend Erdos64.Planar.HK.S3.Tree\n\nend\n'
        open(os.path.join(outdir, mname + '.lean'), 'w').write(text)
        mods.append(mname)
    nmQ = 'r3QP_%d_%d_n%d' % (k1, k2, n)
    imports = ['public import Erdos64.Planar.HK.S4.R3ParSound'] + [
        'public import Erdos64.Planar.HK.S4.R3S.%s' % m for m in mods]
    text = HEADS % (k1, k2, ': all P-disjoint placements at face length %d, with PAR leaves' % n, '\n'.join(imports))
    text += '\nvariable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]\n\n'
    text += '\n'.join(chunk_list(nmX, 'RRun', namesX, 'r3RunChk %d %d %d' % (k1, k2, n))) + '\n'
    text += 'set_option maxRecDepth 8000 in\ndef %s : List RPRun := [\n  %s]\n\n' % (
        nmQ, ',\n  '.join(run_text(r, rp_text(r['tree'])) for r in parr))
    text += 'theorem %s_ok : (%s).all (rpRunChk %d %d %d) = true := by decide +kernel\n\n' % (nmQ, nmQ, k1, k2, n)
    text += 'theorem %s_cov : r3CoverAtP %d %d %d %s %s = true := by decide +kernel\n\n' % (nmX, k1, k2, n, nmX, nmQ)
    thm = 'r3P%d_%d_%d_pair' % (n, k1, k2)
    text += ('/-- **R3 for the pair (%d,%d) at face length %d** (exact runs, PAR leaves). -/\n'
             'theorem %s (H : HK.HKData G) :\n    %s :=\n'
             '  r3_pairAt_of_runsP H %d %d %d %s %s %s_ok %s_ok %s_cov (by decide) (by decide)\n\n') % (
        k1, k2, n, thm, STATEMENT % (k1, k2, str(n), k1, k2, str(n)), n, k1, k2, nmX, nmQ, nmX, nmQ, nmX)
    text += 'end Erdos64.Planar.HK.S3.Tree\n\nend\n\n#print axioms Erdos64.Planar.HK.S3.Tree.%s\n' % thm
    fname = 'R3P%d_%d_%d' % (n, k1, k2)
    open(os.path.join(outdir, fname + '.lean'), 'w').write(text)
    mods.append(fname)
    rec.update({'modules': mods, 'theorems': [thm], 'sleaves': 0, 'xleaves': {str(n): rec['leaves']},
                'max_run': max(r['leaves'] for r in plain + parr)})
    return rec


def main():
    outdir, n = sys.argv[1], int(sys.argv[2])
    os.makedirs(outdir, exist_ok=True)
    out = os.path.join(WD, 'prod_P%d.jsonl' % n)
    for pr in sys.argv[3:]:
        k1, k2 = map(int, pr.split(','))
        PARCOUNT.clear()
        rec = par_pair(k1, k2, n, outdir)
        rec['par_leaves_count'] = PARCOUNT['par']
        with open(out, 'a') as fo:
            fo.write(json.dumps(rec) + '\n')
        print(json.dumps({k: rec.get(k) for k in ('pair', 'runs', 'par_runs', 'leaves', 'par_leaves',
                                                  'par_leaves_count', 'xopen', 'max_run', 'modules')}), flush=True)


if __name__ == '__main__':
    main()
