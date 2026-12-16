"""P2525 generator for the pair (25,25): the runs of the CTC core `ctc_pairOK_of_runs` (CtcCore.lean) with
(1) decision order A: for each cluster its no-contact (row) vertices and the interior vertices 10, 11 first (cluster 1
    then cluster 2), then the contact candidates of the top faces (cluster 1, then cluster 2);
(2) the DL leaf (`chkDL`, Lemma 1.3 for two cluster faces distinct by labels) and the cluster-face h22 leaf tried at
    partial states, after the CTC partial leaves (m2, t3, l13, h23x, t1).
Everything else (candidates, nodeR choice, nc list, survivors, covers) is the CTC generator
`CTC/scripts/ctc_pairgen.py` (read only, exec'd). Output: a JSON summary and the runs (pickle) for the module writer.
Usage: p2525_gen.py OUTDIR"""
import sys, os, json, time, re, collections, pickle
CTCS = '/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/CTC/scripts/'
_ARGV_P = list(sys.argv)
sys.argv = ['x']
exec(open(CTCS + 'ctc_pairgen.py').read().rsplit("if __name__ == '__main__':", 1)[0])
sys.argv = _ARGV_P
LV2.BUDGET = 200000

ORDER_A = ([(1, v) for v in (6, 3, 7, 5, 4, 9, 8, 10, 11)] + [(2, v) for v in (6, 3, 7, 5, 4, 9, 8, 10, 11)] +
           [(1, v) for v in (15, 16, 17, 12, 13, 14, 18, 19)] + [(2, v) for v in (15, 16, 17, 12, 13, 14, 18, 19)])


def order_a(P):
    o = [sv for sv in ORDER_A if sv in P.order]
    return o + [sv for sv in P.order if sv not in set(o)]


def pleaf(P, st2):
    r = em.partial_leaf(P, st2, 2)
    if r is not None:
        return r
    w = find_dl(P, st2)
    if w is not None:
        return ('dl', 'CCert.dl %d %d %d %d %d %d %d' % w)
    w = cs.t22_cluster(P, st2)
    if w is not None:
        m, idx = w
        if 0 not in idx:
            return ('h22', 'XCert.h22 %d [%s]' % (m, ', '.join(str(i) for i in idx)))
    return None


def ltext(leaf):
    return leaf[1] if leaf[0] == 'dl' else leaf_text(leaf)


def emit_p(P, st, depth, mode, ncset, stats):
    s, v = P.order[depth]
    cl = g.cands(P, st, s, depth)
    head = 'CCert.node'
    if (s, v) in ncset and P.L >= 4:
        cl = [l for l in cl if l >= P.L]
        stats['nodeF'] += 1
    elif P.L >= 1:
        r = restrict(P, st, s, v, cl)
        if r is not None and len(r[1]) < len(cl):
            head = 'CCert.nodeR %d' % r[0]
            cl = r[1]
            stats['nodeR'] += 1
    kids = []
    for lab in cl:
        st2 = [((s, v), lab)] + st
        leaf = pleaf(P, st2)
        if leaf is not None:
            stats[leaf[0]] += 1
            kids.append(ltext(leaf))
            continue
        if depth + 1 == len(P.order):
            surv = survivor(P, st2, mode)
            if surv is None:
                raise Unclosed()
            stats[surv[0]] += 1
            kids.append(surv_text(surv))
            continue
        stats['nodes'] += 1
        kids.append(emit_p(P, st2, depth + 1, mode, ncset, stats))
    return '%s [%s]' % (head, ', '.join(kids))


def tree_p(P, mode, ncset, stats):
    st0 = g.init_state(P)
    root = pleaf(P, st0)
    if root is not None:
        stats['root_' + root[0]] += 1
        return ltext(root)
    if not P.order:
        surv = survivor(P, st0, mode)
        if surv is None:
            raise Unclosed()
        return surv_text(surv)
    stats['nodes'] += 1
    return emit_p(P, st0, 0, mode, ncset, stats)


def try_emit_p(k1, k2, o, K, a, mode):
    set_mode(mode)
    P = em.mkP(k1, k2, OO[o], K, a)
    nc = row_wits(P)
    ncset = set(sv for sv, _ in nc)
    P.order = order_a(P)
    stats = collections.Counter()
    try:
        t = tree_p(P, mode, ncset, stats)
    except Unclosed:
        return None
    order = ', '.join('(%d, %d)' % sv for sv in P.order)
    nct = ', '.join('((%d, %d), (%d, %d))' % (sv[0], sv[1], w[0], w[1]) for sv, w in nc)
    nl = len(re.findall(LEAFRE, t))
    return (nl, '⟨%d, %d, %d, [%s], [%s], %s⟩' % (o, K, a, order, nct, t), mode, t)


if __name__ == '__main__':
    outdir = sys.argv[1]
    os.makedirs(outdir, exist_ok=True)
    try_emit_c = try_emit_p          # gen_c calls try_emit_c by name
    t0 = time.process_time()
    rl, dmax, unresolved, open_direct = gen_c(25, 25)
    secs = time.process_time() - t0
    leaves = [r[0] for r in rl]
    modes = collections.Counter(r[2] for r in rl)
    runs = []
    for r in rl:
        m = re.match(r'⟨(\d+), (\d+), (\d+),', r[1])
        runs.append({'o': int(m.group(1)), 'K': int(m.group(2)), 'a': int(m.group(3)), 'mode': r[2], 'leaves': r[0],
                     'bytes': len(r[1].encode())})
    summ = {'pair': [25, 25], 'dmax': dmax, 'unresolved': unresolved, 'open_direct': open_direct,
            'runs': len(rl), 'leaves': sum(leaves), 'max_run_leaves': max(leaves), 'modes': dict(modes),
            'runs_over_400': sum(1 for x in leaves if x > 400), 'leaves_in_runs_over_400': sum(x for x in leaves if x > 400),
            'bytes': sum(len(r[1].encode()) for r in rl), 'cpu_s': round(secs, 1)}
    json.dump(summ, open(os.path.join(outdir, 'gen_summary.json'), 'w'), indent=1)
    json.dump(runs, open(os.path.join(outdir, 'gen_runs.json'), 'w'))
    pickle.dump((rl, dmax), open(os.path.join(outdir, 'gen_rl.pkl'), 'wb'))
    print(json.dumps(summ))
