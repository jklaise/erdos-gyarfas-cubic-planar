"""R3P (12-11): analyse a gap use of repair step (c) (wd/l9/prod/repair.jsonl, "fix": "GAP").
  l9_gap.py N   the N-th gap record: builds the model of the use's own window, runs the generator (both orders),
                walks the certificate with the checker mirror to the first rejected leaf, and prints the generator's
                leaf state (its witness, its neighbour sets and 'linked' set) next to the checker's view (leaf edges,
                tags, linkedV) and an exhaustive search for a checker-valid leaf witness."""
import sys, os, json, itertools
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import l9_mirror as X
import l9_cert as CE
import l9_prod as PR
import l9_prodlib as PL
import l9_lmof as LO
import l9_verify as VF
import s17b_st3 as ST
WD = '/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/R3P/wd/l9/prod'


def walk_gen(m, pre, path):
    """The generator's LS state along a path of option indices (gen's own transitions)."""
    st = pre['st']
    for k, t in enumerate(path):
        p = m.order[k]
        i, j = p
        opts = []
        if p not in m.forcedCh:
            opts.append(None)
        if not X.l11Blocked(m, st, i, j):
            opts += list(X.chordsOf(pre, i, j))
        o = opts[t]
        if o is None:
            st = st.copy(rel=[(p, None)] + st.rel)
        else:
            pi, pj = m.fcp[i], m.fcp[j]
            ch2 = st.ch if (pi == 0 or pj == 0) else [(pi, pj)] + st.ch
            st1 = st.copy(rel=[(p, o[0])] + st.rel, ch=ch2)
            st2, w = CE.mergeW(m, st1, o[0][0], o[1][0], 1)
            st, w2 = CE.mergeW(m, st2, o[0][1], o[1][1], 2)
            print('  step', k, 'pair', p, 'chord', o, 'merge witnesses', w, w2)
    return st


def walk_chk(m, pre, path):
    s = CE.to_ps(m, pre)
    for k, t in enumerate(path):
        p = m.order[k]
        opts = CE.optsOf(m, pre, s, k)
        o = opts[t]
        if o is None:
            s = CE.PS(s.par, s.msk, s.fl, s.relN | {p}, s.relE, s.ch)
        else:
            s1 = CE.chordPre(m, s, p, o)
            s = CE.umerge(CE.umerge(s1, o[0][0], o[1][0]), o[0][1], o[1][1])
    return s


def kid_at(c, path):
    for t in path:
        c = c[1][t]
    return c


def summary():
    """For every GAP record: the first rejected leaf of the own-window model (both orders) and the shape of the
    generator's witness there (t6 rule, path classes, whether the two ends coincide)."""
    gaps = [json.loads(l) for l in open(os.path.join(WD, 'repair2.jsonl')) if '"GAP"' in l]
    ST.L11[0] = True
    pts = LO.R.load_points()
    cache = {}
    out = open(os.path.join(WD, 'gap_shapes.jsonl'), 'w')
    for n, g in enumerate(gaps):
        u = g['use']
        if 'leaf' in u:
            import l9_unm2
            cells, clusters, sz = l9_unm2.rebuild(dict(u['leaf']))
        else:
            if u['i'] not in cache:
                cache[u['i']] = LO.R.enumerate_point(pts[u['i']], keep=True)[0]
            cells, clusters, sz, rot = cache[u['i']][u['s']]
        A = LO.KL.Arr(cells, clusters, sz)
        res = PL.build(A, (cells, clusters, sz), u['w'], [tuple(f) for f in u['forced']], u['run'])
        rec = dict(n=n, model=g['id'], point=u['i'], a=u['a'], w=u['w'], forced=u['forced'])
        if res is None:
            rec['shape'] = 'no model'
        else:
            d, m, pre, a, W, mm = res
            m2 = X.M(d)
            pre2, why = X.lmPrep(m2)
            c = CE.gen(m2, pre2, pre2['st'], 0)
            if c is None:
                rec['shape'] = 'generator: no certificate'
            else:
                c = CE.tuple_of(c)
                bad = VF.first_bad(m2, pre2, 0, CE.to_ps(m2, pre2), c)
                if bad is None:
                    rec['shape'] = 'accepted now'
                else:
                    leaf = kid_at(c, bad[0])
                    s = walk_chk(m2, pre2, bad[0])
                    Xs = [CE.pfind(s.par, x) for x in leaf[2]] if leaf[0] == 't6' else None
                    rec.update(path=bad[0], leaf=list(leaf[:2]) + [list(leaf[2])] if leaf[0] == 't6' else str(leaf)[:80],
                               classes=Xs, ends_equal=(Xs is not None and len(Xs) > 1 and Xs[0] == Xs[-1]),
                               nodup=(Xs is not None and len(set(Xs)) == len(Xs)))
                    if leaf[0] == 't6' and leaf[1] == 1:
                        ae = CE.leafEdges(m2, s)

                        def tags(A, B):
                            return X.dedup([t[1] for t in ae if t[0] == X.ordP(A, B)])

                        def linked(V):
                            nb = X.dedup([t[0][1] if t[0][0] == V else t[0][0] for t in ae if t[0][0] == V or t[0][1] == V])
                            nf = sum(1 for i in range(len(m2.faces)) if s.msk[V] >> i & 1) + (1 if s.fl[V] != 0 else 0)
                            return len(nb) == 3 and nf == 2 and sum(1 for W2 in nb if len(tags(V, W2)) == 1) == 2
                        rec['single_tags'] = all(len(tags(Xs[t], Xs[t + 1])) == 1 for t in range(len(Xs) - 1))
                        rec['inner_linked'] = [linked(V) for V in Xs[1:-1]]
                        rec['end_tags'] = [tags(Xs[0], Xs[1]), tags(Xs[-2], Xs[-1])]
                    rec['shape'] = 't6 r=%s ends_equal=%s nodup=%s single=%s linked=%s' % (
                        leaf[1] if leaf[0] == 't6' else '-', rec['ends_equal'], rec['nodup'],
                        rec.get('single_tags'), rec.get('inner_linked'))
        out.write(json.dumps(rec) + '\n')
        out.flush()
        print(n, rec['model'], rec['shape'], flush=True)


def main():
    if sys.argv[1] == 'summary':
        return summary()
    n = int(sys.argv[1])
    gaps = [json.loads(l) for l in open(os.path.join(WD, 'repair.jsonl')) if '"GAP"' in l]
    u = gaps[n]['use']
    print('gap', n, 'model', gaps[n]['id'], 'use', u['tool'], 'point', u['i'], 'window', u['w'], 'forced', u['forced'])
    print('  arrangement', u['s'])
    print('  a =', u['a'])
    ST.L11[0] = True
    pts = LO.R.load_points()
    arrs = LO.R.enumerate_point(pts[u['i']], keep=True)[0]
    cells, clusters, sz, rot = arrs[u['s']]
    A = LO.KL.Arr(cells, clusters, sz)
    res = PL.build(A, (cells, clusters, sz), u['w'], [tuple(f) for f in u['forced']], u['run'])
    d, m, pre, a, W, mm = res
    print('  model: nl', d['nl'], 'faces', d['faces'])
    print('  fpos', d['fpos'], 'fedges', d['fedges'], 'fcp', [q for q in d['fpos_face']], 'forced chords',
          d['forced_chords'], 'order', d['order'])
    for oname, order in (('A', [tuple(p) for p in d['order']]), ('C', PR.order_C(d, pre))):
        dd = dict(d)
        dd['order'] = [list(p) for p in order]
        m2 = X.M(dd)
        pre2, why = X.lmPrep(m2)
        c = CE.gen(m2, pre2, pre2['st'], 0)
        if c is None:
            print('order', oname, ': generator gives NO certificate')
            continue
        c = CE.tuple_of(c)
        bad = VF.first_bad(m2, pre2, 0, CE.to_ps(m2, pre2), c)
        print('order', oname, ':', CE.count(c), 'nodes, first rejected leaf', bad)
        if bad is None:
            continue
        path = bad[0]
        leaf = kid_at(c, path)
        print('  certificate leaf', leaf)
        stg = walk_gen(m2, pre2, path)
        te, es, nbr = CE.leaf_graph(m2, stg)
        print('  generator leaf witness (leafW):', CE.leafW(m2, stg))
        print('  generator classes', [X.gR(stg, x) for x in range(m2.nl)])
        print('  generator tagged class edges', sorted(set((tuple(t[0]), t[1]) for t in te)))
        s = walk_chk(m2, pre2, path)
        print('  checker classes  ', [CE.pfind(s.par, x) for x in range(m2.nl)])
        ae = CE.leafEdges(m2, s)
        print('  checker leaf edges', sorted(set((tuple(t[0]), t[1]) for t in ae)))
        if leaf[0] == 't6':
            Xs = [CE.pfind(s.par, x) for x in leaf[2]]
            print('  witness classes', Xs)
            for V in Xs:
                nb = X.dedup([t[0][1] if t[0][0] == V else t[0][0] for t in ae if t[0][0] == V or t[0][1] == V])
                nf = sum(1 for i in range(len(m2.faces)) if s.msk[V] >> i & 1) + (1 if s.fl[V] != 0 else 0)
                single = [W2 for W2 in nb if len(X.dedup([t[1] for t in ae if t[0] == X.ordP(V, W2)])) == 1]
                print('   class', V, 'checker: nbrs', nb, 'known faces', nf, 'single-tag nbrs', single,
                      '| generator nbrs', sorted(nbr.get(V, ())))
        # exhaustive checker search at the leaf
        found = None
        for w in CE.leaf_candidates(m2, s) if hasattr(CE, 'leaf_candidates') else []:
            if CE.chkLC(m2, pre2, len(m2.order), s, w):
                found = w
                break
        print('  checker-valid witness found by leaf_candidates:', found)


if __name__ == '__main__':
    main()
