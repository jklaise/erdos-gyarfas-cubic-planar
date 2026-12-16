"""R10F run 23: check the acc states of an R3 pair run (read-only use of R3P's r3p_gen.py).

r3p_gen.emit_r returns RCert.acc at a complete state where the two clusters share no label >= L, before any
refutation test. For an =F pair (pair kill, no composition in Lean) every such state must be refuted. This wrapper
re-runs r3p_gen's runs with the same settings and, at each acc state, also calls rleaf_partial (the cheap kinds,
incl. t1 and t1f when T1F_PARTIAL), t1f_witness and rleaf_full, and records the results.
Usage: r10f_acc511.py OUTDIR N k1,k2
Writes only OUTDIR/acc_k1_k2_nN.json. R3P's, CTC's and LGI's files are only read."""
import sys, os, json, collections, time

R3P = '/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/R3P/scripts/r3p_gen.py'
_ARGV_W = list(sys.argv)
exec(open(R3P).read().rsplit("if __name__ == '__main__':", 1)[0])
sys.argv = _ARGV_W

CUR = [None]
ACC = []


def emit_r(P, st, depth, ncset, stats, opens):
    """r3p_gen.emit_r, unchanged except for the extra checks at an acc state."""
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
            rec = {'o': CUR[0][0], 'a': CUR[0][1], 'state': [[list(sv), l] for sv, l in st2]}
            rp = rleaf_partial(P, st2)
            rec['partial'] = rp[0] if rp is not None else None
            rec['partial_text'] = rp[1] if rp is not None else None
            w = t1f_witness(P, st2)
            rec['t1f_len'] = len(w['cyc']) if w is not None else None
            rec['t1f_cyc'] = w['cyc'] if w is not None else None
            try:
                rf = rleaf_full(P, st2)
                rec['full'] = rf[0] if rf is not None else None
            except Exception as e:
                rec['full'] = 'ERR ' + repr(e)
            ACC.append(rec)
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


def wmain():
    outdir, n = sys.argv[1], int(sys.argv[2])
    k1, k2 = map(int, sys.argv[3].split(','))
    LEAF_ORDER[0] = 'cheap'
    T1F_PARTIAL[0] = True
    os.makedirs(outdir, exist_ok=True)
    m1, m2 = len(em.T[k1]['path']), len(em.T[k2]['path'])
    t0 = time.process_time()
    tot = collections.Counter()
    nruns = 0
    leaves = 0
    for o in range(4):
        for a in range(m1, n - m2 + 1):
            CUR[0] = (o, a)
            r = run_r3(k1, k2, o, n, a, 'late')
            tot.update(r['stats'])
            nruns += 1
            leaves += r['leaves']
    refuted = sum(1 for rec in ACC if rec['partial'] is not None or rec['t1f_len'] is not None
                  or (rec['full'] is not None and not str(rec['full']).startswith('ERR')))
    summ = {'pair': [k1, k2], 'n': n, 'runs': nruns, 'leaves': leaves, 'kinds': dict(tot), 'acc': len(ACC),
            'acc_refuted': refuted,
            'acc_partial_kinds': dict(collections.Counter(str(rec['partial']) for rec in ACC)),
            'acc_t1f_lens': dict(collections.Counter(str(rec['t1f_len']) for rec in ACC)),
            'acc_full_kinds': dict(collections.Counter(str(rec['full']) for rec in ACC)),
            'cpu_s': round(time.process_time() - t0, 2)}
    json.dump({'summary': summ, 'acc': ACC}, open(os.path.join(outdir, 'acc_%d_%d_n%d.json' % (k1, k2, n)), 'w'),
              indent=1)
    print(json.dumps(summ), flush=True)
    for rec in ACC:
        print(rec['o'], rec['a'], rec['partial'], rec['t1f_len'], rec['full'], flush=True)


wmain()
