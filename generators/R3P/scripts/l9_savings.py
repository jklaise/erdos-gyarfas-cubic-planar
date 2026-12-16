"""L9 savings levers (12-10).
A (`factor`): on the 81 sample certificates (wd/l9/certs.json), the certificate size when the chord options of a node
   that fail at their FIRST merge share one witness per first merge (a0, x0) (the first merge depends only on (a0, x0)
   and the state; a T4 failure there never involves the pair being decided).
B (`used`): the local models that S17B's stage 3 really used (RUNL: the first refuting window of each leftover
   arrangement; FAM2: the uncertain pairs of the first certified family), deduplicated by S17B's content key; for each
   distinct model one search (S17B's program, read only: cap 30,000, L11, witness prune for RUNL): search nodes.
Usage: l9_savings.py factor | used"""
import sys, os, json, gzip, collections, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
WD = '/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/R3P/wd/l9'


def factor():
    import l9_mirror as X
    import l9_cert as LC
    models = json.load(open(os.path.join(WD, 'models.json')))
    certs = json.load(open(os.path.join(WD, 'certs.json')))
    tot = collections.Counter()

    def walk(m, pre, k, s, c, acc):
        acc['nodes'] += 1
        if c[0] != 'node':
            return
        opts = LC.optsOf(m, pre, s, k)
        p = m.order[k]
        groups = set()
        for o, kid in zip(opts, c[1]):
            if o is None:
                if kid[0] == 'fm':
                    acc['nodes'] += 1
                else:
                    s2 = LC.PS(s.par, s.msk, s.fl, s.relN | {p}, s.relE, s.ch)
                    walk(m, pre, k + 1, s2, kid, acc)
                continue
            if kid[0] == 'fm':
                acc['nodes'] += 1
                if kid[1] in (1, 2, 3, 4, 5, 6) and kid[2][0] == 1:
                    acc['m1fail'] += 1
                    groups.add((o[0][0], o[1][0]))
                continue
            s1 = LC.chordPre(m, s, p, o)
            walk(m, pre, k + 1, LC.umerge(LC.umerge(s1, o[0][0], o[1][0]), o[0][1], o[1][1]), kid, acc)
        acc['m1groups'] += len(groups)

    per = []
    for idx, d in enumerate(models):
        m = X.M(d)
        pre, _ = X.lmPrep(m)
        cert = LC.tuple_of(certs[str(idx)]['cert'])
        acc = collections.Counter()
        walk(m, pre, 0, LC.to_ps(m, pre), cert, acc)
        new = acc['nodes'] - acc['m1fail'] + acc['m1groups']
        per.append((idx, d['stats']['nodes'], acc['nodes'], new))
        tot['snodes'] += d['stats']['nodes']
        tot['cnodes'] += acc['nodes']
        tot['factored'] += new
        tot['m1fail'] += acc['m1fail']
        tot['m1groups'] += acc['m1groups']
    print(json.dumps(dict(tot)))
    print('ratio cert/search %.2f, factored/search %.2f, saving %.1f%%' % (
        tot['cnodes'] / tot['snodes'], tot['factored'] / tot['snodes'], 100 * (1 - tot['factored'] / tot['cnodes'])))
    json.dump({'total': dict(tot), 'per': per}, open(os.path.join(WD, 'savings_factor.json'), 'w'))


def used():
    S17B = '/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/S17B'
    sys.path.insert(0, S17B)
    import s17b_arr as R
    import s17b_kill as KL
    import s17b_lm as LM
    import s17b_st3 as ST
    pts = R.load_points()
    res = {}
    for fn in ['s17b_stage3_0_4', 's17b_stage3_4_25', 's17b_stage3_25_74', 's17b_stage3_74_118']:
        with gzip.open(os.path.join(S17B, fn + '.jsonl.gz'), 'rt') as fh:
            for line in fh:
                r = json.loads(line)
                res[r['i']] = r['res']
    seen = {}
    uses = collections.Counter()
    stats = collections.Counter()
    t0 = time.time()
    for i in sorted(res):
        rr = res[i]
        if not rr:
            continue
        arrs, _ = R.enumerate_point(pts[i], keep=True)
        for s, v in rr.items():
            cells, clusters, sz, rot = arrs[s]
            A = KL.Arr(cells, clusters, sz)
            if v['tool'] == 'RUNL':
                pos = v['info']['run']
                todo = [(pos, (), pos)]
            elif v['tool'] == 'FAM2':
                todo = []
                for p, q in v['info']['unc']:
                    w = ST.window_between(p, q)
                    todo.append((w, ((ST.face_id(A, p), ST.face_id(A, q)),), None))
            else:
                stats['other_' + str(v['tool'])] += 1
                continue
            for w, forced, wr in todo:
                key = ST.wkey(A, w, (tuple(sorted(ST._rel_ids(A, w, forced))), (), wr is not None, True))
                uses[v['tool']] += 1
                if key in seen:
                    continue
                st, info = LM.refute(A, w, cap=30000, forced_chords=forced, witness_run=wr, l11=True)
                seen[key] = (v['tool'], st, info['nodes'] if info else 0)
                stats[v['tool'] + '_models'] += 1
                stats[v['tool'] + '_nodes'] += info['nodes'] if info else 0
                stats['status_' + st] += 1
        if i % 10 == 0:
            print(i, dict(stats), '%.0f s' % (time.time() - t0), flush=True)
    stats['uses_RUNL'] = uses['RUNL']
    stats['uses_FAM2'] = uses['FAM2']
    print(json.dumps(dict(stats)))
    nodes = sorted(v[2] for v in seen.values())
    print('distinct models', len(nodes), 'search nodes', sum(nodes), 'median', nodes[len(nodes) // 2] if nodes else 0,
          'max', nodes[-1] if nodes else 0)
    json.dump({'stats': dict(stats), 'nodes': nodes}, open(os.path.join(WD, 'savings_used.json'), 'w'))


if __name__ == '__main__':
    {'factor': factor, 'used': used}[sys.argv[1]]()
