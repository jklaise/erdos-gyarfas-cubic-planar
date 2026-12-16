"""TDX pilot: emit the runs of one unordered key pair (k1 <= k2) for the hybrid core tdx_pairOK_of_runs2 and write
the Lean pair file. Direct classes (3, m1, m2 <= K <= m1 + m2 + 1, overlapping a, not rigidity classes) get any leaf
kind (face 0 allowed, sub1, h22, h233, t4). Shortened classes get the xOK kinds only (Cert, t1, sub, h231/h232/h234
off face 0). Usage: tdx_pairgen.py k1 k2 OUT.lean [GROUPSIZE]"""
import collections, sys, re, time
TDX = '/private/tmp/claude-501/-Users-janis-klaise-git-collatz/39a370fc-91a0-42cb-9c28-f0b2dc2d6cbf/scratchpad/tdx'
src = open(TDX + '/cost_k6.py').read().split("base = json.load")[0]
ns = {'__name__': 'k6', '__file__': TDX + '/cost_k6.py'}
exec(compile(src, 'cost_k6_head', 'exec'), ns)
cs, em, g = ns['cs'], ns['em'], ns['g']
orig = ns['orig']
CL = dict(t23=ns['find_t23_c'], t233=ns['find_t233_c'], t234=ns['find_t234_c'])
T22_ORIG = em.t22_witness
OO = ['nn', 'nm', 'mn', 'mm']

class Unclosed(Exception):
    pass

def set_mode(mode):
    if mode == 'S':
        em.find_t23, em.find_t234 = CL['t23'], CL['t234']
        em.find_t233 = lambda P, st: None
    else:
        em.find_t23, em.find_t233, em.find_t234 = orig['t23'], orig['t233'], orig['t234']

def t4_text(P, st):
    w = cs.sw.t4_witness(P, st)
    if w is None:
        return None
    ti, a, res = w
    img = [(ci, r) for (k, ci, r) in sorted(res, key=lambda z: z[0])]
    return 'XCert.t4 { t := %d, a := %d, img := [%s] }' % (ti, a, ', '.join('(%d, %d)' % p for p in img))

def survivor(P, st, mode):
    w = em.sub_witness(P, st)
    if w is not None:
        cov, i0 = w
        return ('sub', 'XCert.sub [%s] %d' % (', '.join('(%d, %d, %d, %d)' % t for t in cov), i0))
    if mode == 'S':
        return None
    w = em.sub1_witness(P, st)
    if w is not None:
        cov, i0 = w
        return ('sub1', 'XCert.sub1 [%s] %d' % (', '.join('(%d, %d, %d, %d)' % t for t in cov), i0))
    w = T22_ORIG(P, st)
    if w is not None:
        m, idx = w
        return ('h22', 'XCert.h22 %d [%s]' % (m, ', '.join(str(i) for i in idx)))
    t = t4_text(P, st)
    if t is not None:
        return ('t4', t)
    return None

def emit(P, st, depth, mode, stats):
    s, v = P.order[depth]
    kids = []
    for lab in g.cands(P, st, s, depth):
        st2 = [((s, v), lab)] + st
        leaf = em.partial_leaf(P, st2, 2)
        if leaf is not None:
            stats[leaf[0]] += 1
            kids.append(('XCert.leaf (%s)' % leaf[1]) if leaf[0] == 'leaf' else leaf[1])
            continue
        if depth + 1 == len(P.order):
            surv = survivor(P, st2, mode)
            if surv is None:
                raise Unclosed()
            stats[surv[0]] += 1
            kids.append(surv[1])
            continue
        stats['nodes'] += 1
        kids.append(emit(P, st2, depth + 1, mode, stats))
    return 'XCert.node [%s]' % ', '.join(kids)

def tree_text(P, mode, stats):
    st0 = g.init_state(P)
    root = em.partial_leaf(P, st0, 2)
    if root is not None:
        stats['root_' + root[0]] += 1
        return ('XCert.leaf (%s)' % root[1]) if root[0] == 'leaf' else root[1]
    if not P.order:
        surv = survivor(P, st0, mode)
        if surv is None:
            raise Unclosed()
        stats['root_' + surv[0]] += 1
        return surv[1]
    stats['nodes'] += 1
    return emit(P, st0, 0, mode, stats)

def E1(m1, m2, a): return a + m2 - 1 if m1 <= a + m2 else m1 - 1
def E2(m1, m2, r): return m2 - 1 - r if m1 <= m2 - r else m1 - 1

def classes(k1, k2, m1, m2):
    D, S = set(), set()
    for o in range(4):
        for K in range(max(3, m1, m2), m1 + m2 + 2):
            for a in range(K):
                if not (a < m1 or K < a + m2): continue
                if k1 == k2 and o in (0, 3) and a == 0: continue
                D.add((o, K, a))
        for a in range(m1):
            if k1 == k2 and o in (0, 3) and a == 0: continue
            S.add((o, E1(m1, m2, a) + 3, a))
        for r in range(1, m2):
            e = E2(m1, m2, r)
            S.add((o, e + 3 + r, e + 3))
    return D, S

LEAFKINDS = r'XCert\.(leaf \(Cert\.m2|leaf \(Cert\.t3|leaf \(Cert\.l13|t1|sub1|sub|h22|h231|h232|h233|h234|t4)\b'

def main():
    k1, k2, out = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
    gsize = int(sys.argv[4]) if len(sys.argv) > 4 else 400
    m1, m2 = len(em.T[k1]['path']), len(em.T[k2]['path'])
    D, S = classes(k1, k2, m1, m2)
    allc = sorted(D | S)
    t0 = time.time()
    runs, unclosed, kinds = [], [], collections.Counter()
    for (o, K, a) in allc:
        mode = 'S' if (o, K, a) in S else 'D'
        set_mode(mode)
        P = em.mkP(k1, k2, OO[o], K, a)
        stats = collections.Counter()
        try:
            t = tree_text(P, mode, stats)
        except Unclosed:
            unclosed.append((o, K, a, mode))
            if mode == 'S':
                # retry in full mode only to report what kind would close it
                set_mode('D')
                st2 = collections.Counter()
                try:
                    tree_text(P, 'D', st2)
                    unclosed[-1] = (o, K, a, mode, 'closes with full kinds: %s' % dict((k, v) for k, v in st2.items() if k in ('sub1', 'h22', 't4', 'h233', 'h231', 'h232', 'h234')))
                except Unclosed:
                    unclosed[-1] = (o, K, a, mode, 'open even with full kinds')
            continue
        nl = len(re.findall(LEAFKINDS, t))
        kinds.update(re.findall(LEAFKINDS, t))
        order = ', '.join('(%d, %d)' % sv for sv in P.order)
        runs.append((nl, '⟨%d, %d, %d, [%s], %s⟩' % (o, K, a, order, t), mode))
    secs = time.time() - t0
    nleaves = sum(r[0] for r in runs)
    print('pair', k1, k2, 'm', m1, m2, 'classes D', len(D), 'S', len(S), 'union', len(allc), 'runs', len(runs),
          'leaves', nleaves, 'secs %.1f' % secs)
    print('kinds', dict(kinds))
    print('unclosed', len(unclosed), unclosed[:20])
    # face-0 checks in shortened runs
    bad = 0
    for nl, text, mode in runs:
        if mode != 'S': continue
        for m in re.finditer(r'XCert\.(h231|h232) (\d+) (\d+) ', text):
            if '0' in (m.group(2), m.group(3)): bad += 1
        for m in re.finditer(r'XCert\.h234 \d+ (\d+) \d+ (\d+) \d+ (\d+)', text):
            if '0' in m.groups(): bad += 1
        if re.search(r'XCert\.(t4|sub1|h22|h233)\b', text): bad += 1
    print('xOK violations in shortened runs:', bad)
    # groups
    groups, cur, curl = [], [], 0
    for nl, text, mode in runs:
        if cur and curl + nl > gsize:
            groups.append(cur); cur, curl = [], 0
        cur.append(text); curl += nl
    if cur: groups.append(cur)
    nm = 'tdxR_%d_%d' % (k1, k2)
    L = []
    L.append('/-\nErdős Problem 64 for cubic planar graphs: the pair (%d,%d) for every face length (Track TDX pilot, generated by\n`tdx_pairgen.py`; %d runs, %d leaves).\n-/' % (k1, k2, len(runs), nleaves))
    L.append('module\n\npublic import Erdos64.Planar.HK.S3.TdxPairCore2\n\n@[expose] public section\n')
    L.append('namespace Erdos64.Planar.HK.S3.Tree\n\nopen SimpleGraph Finset Erdos64.Planar Erdos64.Planar.HK.S3\n')
    L.append('variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]\n')
    for gi, gr in enumerate(groups, 1):
        L.append('def %s_g%03d : List Run612 := [\n  %s]\n' % (nm, gi, ',\n  '.join(gr)))
        L.append('theorem %s_g%03d_ok : (%s_g%03d).all (tdxRunChkD %d %d) = true := by decide +kernel\n' % (nm, gi, nm, gi, k1, k2))
    L.append('def %s : List Run612 := %s\n' % (nm, ' ++ '.join('%s_g%03d' % (nm, gi) for gi in range(1, len(groups) + 1))))
    L.append('theorem %s_ok : (%s).all (tdxRunChkD %d %d) = true := by\n  simp only [%s, List.all_append, %s]\n' % (
        nm, nm, k1, k2, nm, ', '.join(['%s_g%03d_ok' % (nm, gi) for gi in range(1, len(groups) + 1)] + ['Bool.and_self'])))
    L.append('theorem %s_covD : tdxCoverD %d %d %s = true := by decide +kernel\n' % (nm, k1, k2, nm))
    L.append('theorem %s_covS : tdxCoverS %d %d %s = true := by decide +kernel\n' % (nm, k1, k2, nm))
    L.append('theorem %s_dat : tdxPairData %d %d = true := by decide +kernel\n' % (nm, k1, k2))
    L.append('/-- **The pair (%d,%d)** for every face length. -/\ntheorem tdx_pairOK_%d_%d (H : HK.HKData G) (Lmin : ℕ) : TdxPairOK H Lmin %d %d :=\n  tdx_pairOK_of_runs2 H Lmin %d %d %s %s_ok %s_covD %s_covS %s_dat (by decide)\n' % (
        k1, k2, k1, k2, k1, k2, k1, k2, nm, nm, nm, nm, nm))
    L.append('#print axioms tdx_pairOK_%d_%d\n\nend Erdos64.Planar.HK.S3.Tree\n' % (k1, k2))
    open(out, 'w').write('\n'.join(L))
    print('groups', len(groups), 'written', out)

if __name__ == '__main__':
    main()
