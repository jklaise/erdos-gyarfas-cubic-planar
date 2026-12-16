"""R3P generator: RCert trees for R3PairAt H n k1 k2 (P-disjoint placements at one exact face length n).

For every orientation o < 4 and every P-disjoint placement a (tdxM k1 <= a, a + tdxM k2 <= n) one run (o, a) with
a decision order, a no-contact list nc (row witnesses, as the CTC generator) and an RCert tree:
* nodes as CCert (plain node: cands, f-labels dropped for an nc vertex when L >= 4; nodeR at the face with the
  fewest kids, exactly the CTC `restrict`);
* refutation leaves: the CTC partial leaves (m2, t3, l13, h231..h234, anchored t1), dl, the full-state survivor
  leaves (sub, sub1, h22, t4, dl), and the new kinds h235 (2.3(5), two adjacent 9-faces), wl2 (a vertex off f with
  two f-neighbours at non-consecutive f-positions), t1f (T1 cycle with free f-positions; exact length only);
* the accepting leaf acc at a complete state where no label >= L is used by both sides.
Everything else (types, candidates, nc list, partial leaves, survivors) is the CTC generator
`CTC/scripts/ctc_pairgen.py` (read only, exec'd up to its main).
Usage: r3p_gen.py OUTDIR N ORDER(late|c1c2) T1F(0|1) k1,k2 [k1,k2 ...]"""
import sys, os, json, time, re, collections, pickle, itertools
CTCS = '/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/R3P/engine/ctc/'  # 12-08: private engine copy (scratchpad cleanup); r3p_gen_1204.py = the production version
_ARGV_R = list(sys.argv)
sys.argv = ['x']
exec(open(CTCS + 'ctc_pairgen.py').read().rsplit("if __name__ == '__main__':", 1)[0])
sys.argv = _ARGV_R
LV2.BUDGET = 200000
U7L = (4, 8, 16, 32, 64, 128)


def shared(P, st):
    l1 = {lab for (key, lab) in st if key[0] == 1 and lab >= P.L}
    l2 = {lab for (key, lab) in st if key[0] == 2 and lab >= P.L}
    return bool(l1 & l2)


def t1f_witness(P, st):
    """s12.t1_witness without the anchoring of f-edges (TreeT1 edgeOK minus anchoredB)."""
    adj = collections.defaultdict(dict)
    for i in range(len(P.faces)):
        lab = g.lab_face(P, st, i)
        n = len(lab)
        for k in range(n):
            x, y = lab[k], lab[(k + 1) % n]
            if x is None or y is None or x == y:
                continue
            adj[x].setdefault(y, (i, k))
            adj[y].setdefault(x, (i, k))
    verts = sorted(adj)
    for length in U7L:
        if len(verts) < length:
            continue
        steps = 0
        for s0 in verts:
            stack = [(s0, (s0,))]
            while stack:
                v, path = stack.pop()
                steps += 1
                if steps > LV2.BUDGET:
                    break
                if len(path) == length:
                    if s0 in adj[v]:
                        cyc = list(path)
                        edges = [adj[cyc[q]][cyc[(q + 1) % length]] for q in range(length)]
                        return {'cyc': cyc, 'edges': edges}
                    continue
                for w in adj[v]:
                    if w in path or w < s0:
                        continue
                    stack.append((w, path + (w,)))
            if steps > LV2.BUDGET:
                break
    return None


def wl2_witness(P, st):
    """(u, x, i1, p1, y, i2, p2): label u >= L of the state, f-labels x, y with x, y not consecutive mod L, and the
    union edges u-x (face i1, position p1) and u-y (face i2, position p2)."""
    L = P.L
    nb = collections.defaultdict(dict)
    for i in range(1, len(P.faces)):
        lab = g.lab_face(P, st, i)
        n = len(lab)
        for k in range(n):
            x, y = lab[k], lab[(k + 1) % n]
            if x is None or y is None or x == y:
                continue
            if x >= L and y < L:
                nb[x].setdefault(y, (i, k))
            if y >= L and x < L:
                nb[y].setdefault(x, (i, k))
    for u in sorted(nb):
        fs = sorted(nb[u])
        for x, y in itertools.combinations(fs, 2):
            if not (y == (x + 1) % L or x == (y + 1) % L):
                return (u, x, nb[u][x][0], nb[u][x][1], y, nb[u][y][0], nb[u][y][1])
    return None


def h235_witness(P, st):
    return em.find_t23(P, st, 9)


def xtext(leaf):
    kind, text = leaf
    if kind == 'leaf':
        return 'RCert.x (XCert.leaf (%s))' % text
    return 'RCert.x (%s)' % text


T1F_PARTIAL = [False]


LEAF_ORDER = ['old']


def cheap_leaf(P, st2):
    """em.partial_leaf without its final T1 search (same kinds and texts, same order)."""
    w = g.find_m2(P, st2)
    if w is not None:
        return ('leaf', 'Cert.m2 ' + ' '.join(str(x) for x in w))
    w = g.find_t3(P, st2)
    if w is not None:
        return ('leaf', 'Cert.t3 ' + ' '.join(str(x) for x in w))
    w = g.find_l13(P, st2)
    if w is not None:
        return ('leaf', 'Cert.l13 ' + ' '.join(str(x) for x in w))
    w = em.find_t23(P, st2, 3)
    if w is not None:
        return ('h231', 'XCert.h231 %d %d %d %d' % w)
    w = em.find_t23(P, st2, 5)
    if w is not None:
        return ('h232', 'XCert.h232 %d %d %d %d' % w)
    w = em.find_t233(P, st2)
    if w is not None:
        return ('h233', 'XCert.h233 %d %d %d %d %d %d %d' % w)
    w = em.find_t234(P, st2)
    if w is not None:
        return ('h234', 'XCert.h234 ' + ' '.join(str(x) for x in w))
    return None


def rleaf_partial(P, st2):
    """A refutation leaf at a partial or complete state, or None: (kind, text)."""
    if LEAF_ORDER[0] == 'cheap':
        r = cheap_leaf(P, st2)
        if r is not None:
            return (r[0], xtext(r))
        w = h235_witness(P, st2)
        if w is not None:
            return ('h235', 'RCert.h235 %d %d %d %d' % w)
        w = wl2_witness(P, st2)
        if w is not None:
            return ('wl2', 'RCert.wl2 %d %d %d %d %d %d %d' % w)
        w = find_dl(P, st2)
        if w is not None:
            return ('dl', 'RCert.dl %d %d %d %d %d %d %d' % w)
        w = em.s12.t1_witness(P, st2)
        if w is not None:
            return ('t1', xtext(('t1', 'XCert.t1 { cyc := [%s], edges := [%s] }' % (
                ', '.join(str(x) for x in w['cyc']), ', '.join('(%d, %d)' % (e[0], e[1]) for e in w['edges'])))))
        if T1F_PARTIAL[0]:
            w = t1f_witness(P, st2)
            if w is not None:
                return ('t1f', t1f_text(w))
        return None
    r = em.partial_leaf(P, st2, 2)
    if r is not None:
        return (r[0], xtext(r))
    w = h235_witness(P, st2)
    if w is not None:
        return ('h235', 'RCert.h235 %d %d %d %d' % w)
    w = wl2_witness(P, st2)
    if w is not None:
        return ('wl2', 'RCert.wl2 %d %d %d %d %d %d %d' % w)
    w = find_dl(P, st2)
    if w is not None:
        return ('dl', 'RCert.dl %d %d %d %d %d %d %d' % w)
    if T1F_PARTIAL[0]:
        w = t1f_witness(P, st2)
        if w is not None:
            return ('t1f', t1f_text(w))
    return None


def t1f_text(w):
    return 'RCert.t1f { cyc := [%s], edges := [%s] }' % (', '.join(str(x) for x in w['cyc']),
                                                         ', '.join('(%d, %d)' % (e[0], e[1]) for e in w['edges']))


def rleaf_full(P, st2):
    """At a complete state with a shared label: survivor kinds, then t1f; None if open."""
    s = survivor(P, st2, 'D')
    if s is not None:
        kind, text = s
        if kind == 'dl':
            return ('dl', text.replace('YCert.dl', 'RCert.dl'))
        return (kind, 'RCert.x (%s)' % text)
    w = t1f_witness(P, st2)
    if w is not None:
        return ('t1f', t1f_text(w))
    return None


class Budget(Exception):
    pass


NODECAP = [10 ** 7]


def emit_r(P, st, depth, ncset, stats, opens):
    s, v = P.order[depth]
    cl = g.cands(P, st, s, depth)
    head = 'RCert.node'
    if (s, v) in ncset and P.L >= 4:
        cl = [l for l in cl if l >= P.L]
        stats['nodeF'] += 1
    elif P.L >= 1:
        r = restrict(P, st, s, v, cl)
        if r is not None and len(r[1]) < len(cl):
            head = 'RCert.nodeR %d' % r[0]
            cl = r[1]
            stats['nodeR'] += 1
    kids = []
    for lab in cl:
        st2 = [((s, v), lab)] + st
        full = depth + 1 == len(P.order)
        if full and not shared(P, st2):
            stats['acc'] += 1
            kids.append('RCert.acc')
            continue
        leaf = rleaf_partial(P, st2)
        if leaf is None and full:
            leaf = rleaf_full(P, st2)
            if leaf is None:
                stats['OPEN'] += 1
                opens.append(list(st2))
                kids.append('RCert.open')
                continue
        if leaf is not None:
            stats[leaf[0]] += 1
            kids.append(leaf[1])
            continue
        stats['nodes'] += 1
        if stats['nodes'] > NODECAP[0]:
            raise Budget()
        kids.append(emit_r(P, st2, depth + 1, ncset, stats, opens))
    return ('N', head, (s, v), list(cl), kids)


def ttext(t):
    if isinstance(t, str):
        return t
    return '%s [%s]' % (t[1], ', '.join(ttext(k) for k in t[4]))


def tleaves(t):
    if isinstance(t, str):
        return 1
    return sum(tleaves(k) for k in t[4])


def c1c2_order(P, ncset):
    c1 = [sv for sv in P.order if sv[0] == 1]
    c2 = [sv for sv in P.order if sv[0] == 2]
    return [sv for sv in c1 if sv in ncset] + [sv for sv in c1 if sv not in ncset] + \
        [sv for sv in c2 if sv in ncset] + [sv for sv in c2 if sv not in ncset]


def run_r3(k1, k2, o, n, a, order_kind):
    set_mode('D')
    P = em.mkP(k1, k2, OO[o], n, a)
    nc = row_wits(P)
    ncset = set(sv for sv, _ in nc)
    P.order = late_order(P, ncset) if order_kind == 'late' else c1c2_order(P, ncset)
    stats = collections.Counter()
    opens = []
    st0 = g.init_state(P)
    if not P.order:
        if not shared(P, st0):
            t = 'RCert.acc'
            stats['acc'] += 1
        else:
            t = 'RCert.open'
            stats['OPEN'] += 1
    else:
        root = rleaf_partial(P, st0)
        if root is not None:
            stats['root_' + root[0]] += 1
            t = root[1]
        else:
            stats['nodes'] += 1
            t = emit_r(P, st0, 0, ncset, stats, opens)
    assert len(st0) + len(P.order) == P.n1 + P.n2
    order = ', '.join('(%d, %d)' % sv for sv in P.order)
    nct = ', '.join('((%d, %d), (%d, %d))' % (sv[0], sv[1], w[0], w[1]) for sv, w in nc)
    leaves = sum(c for k, c in stats.items() if k not in ('nodes', 'nodeF', 'nodeR'))
    assert leaves == tleaves(t)
    return {'o': o, 'a': a, 'order': order, 'nc': nct, 'tree': t, 'stats': dict(stats), 'leaves': leaves,
            'opens': opens, 'bytes': len(ttext(t))}


def main():
    outdir, n, order_kind, t1fp = sys.argv[1], int(sys.argv[2]), sys.argv[3], sys.argv[4] == '1'
    if os.environ.get('R3P_LEAF') == 'cheap':
        LEAF_ORDER[0] = 'cheap'
    T1F_PARTIAL[0] = t1fp
    os.makedirs(outdir, exist_ok=True)
    summ = {}
    for pr in sys.argv[5:]:
        k1, k2 = map(int, pr.split(','))
        m1, m2 = len(em.T[k1]['path']), len(em.T[k2]['path'])
        t0 = time.process_time()
        runs = []
        for o in range(4):
            for a in range(m1, n - m2 + 1):
                runs.append(run_r3(k1, k2, o, n, a, order_kind))
        tot = collections.Counter()
        for r in runs:
            tot.update(r['stats'])
        rec = {'pair': [k1, k2], 'n': n, 'order': order_kind, 't1f_partial': t1fp, 'runs': len(runs),
               'leaves': sum(r['leaves'] for r in runs), 'max_run_leaves': max(r['leaves'] for r in runs) if runs else 0,
               'kinds': dict(tot), 'bytes': sum(r['bytes'] for r in runs),
               'open_runs': [(r['o'], r['a'], r['stats'].get('OPEN', 0)) for r in runs if r['stats'].get('OPEN')],
               'cpu_s': round(time.process_time() - t0, 1)}
        summ['%d,%d' % (k1, k2)] = rec
        pickle.dump(runs, open(os.path.join(outdir, 'runs_%d_%d_n%d_%s_t%d.pkl' % (k1, k2, n, order_kind, t1fp)), 'wb'))
        print(json.dumps(rec), flush=True)
    json.dump(summ, open(os.path.join(outdir, 'summary_n%d_%s_t%d.json' % (n, order_kind, t1fp)), 'w'), indent=1)


if __name__ == '__main__':
    main()
