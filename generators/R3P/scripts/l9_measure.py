"""R3P STEP D (12-10, coordinator 21:4x, item 1): certificate nodes of all local models used by S17B's stage 3
(RUNL run windows, FAM2 pair windows), built by the Lean builder's mirror (l9_lmof.lmOf), with and without the L11
rule and the T6 leaves. The certificate tree is the one of l9_cert.gen (counted, not stored).

For each used model: S17B's Model and Search give the order (sorted UNC pairs, S17B's priority) and the RUNL witness
(boundary labels); the mirror model keeps the face indices; the witness is mapped to the mirror labels.
Variants: base (L11 on, T6 on) and new (L11 off, T6 off). A per-model budget of certificate nodes (CAP) stops a run;
a capped or unrefuted model is reported.
Usage: l9_measure.py MODE NMAX CAP OUT   (MODE: base, new or both; NMAX: models, 0 = all)"""
import sys, os, json, gzip, time, collections
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import l9_lmof as LO
import l9_cert as CE
import l9_mirror as X
S17B = '/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/S17B'
import s17b_st3 as ST
WD = '/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/R3P/wd/l9'
sys.setrecursionlimit(100000)


class Cap(Exception):
    pass


def leaf_ok(m, st, t6):
    te, es, nbr = CE.leaf_graph(m, st)
    if CE.t7W(m, st, nbr) is not None:
        return 't7'
    if CE.t3W(m, st, nbr) is not None:
        return 't3'
    if t6 and CE.t6W(m, st, te, nbr) is not None:
        return 't6'
    return None


def count(m, pre, st, k, l11, t6, budget, kinds):
    budget[0] -= 1
    if budget[0] < 0:
        raise Cap()
    if X.witPrune(m, pre, st, k) and X.inU7(len(m.wit)):
        kinds['pr'] += 1
        return 1
    if k >= len(m.order):
        r = leaf_ok(m, st, t6)
        if r is None:
            return None
        kinds[r] += 1
        return 1
    p = m.order[k]
    i, j = p
    total = 1
    if p not in m.forcedCh:
        if X.commonC(m, st, i, j):
            kinds['fm'] += 1
            total += 1
        else:
            sub = count(m, pre, st.copy(rel=[(p, None)] + st.rel), k + 1, l11, t6, budget, kinds)
            if sub is None:
                return None
            total += sub
    if not (l11 and X.l11Blocked(m, st, i, j)):
        pi, pj = m.fcp[i], m.fcp[j]
        ch2 = st.ch if (pi == 0 or pj == 0) else [(pi, pj)] + st.ch
        for ab in X.chordsOf(pre, i, j):
            st1 = st.copy(rel=[(p, ab[0])] + st.rel, ch=ch2)
            st2, w = CE.mergeW(m, st1, ab[0][0], ab[1][0], 1)
            if w:
                kinds['fm'] += 1
                total += 1
                continue
            st3, w = CE.mergeW(m, st2, ab[0][1], ab[1][1], 2)
            if w:
                kinds['fm'] += 1
                total += 1
                continue
            ra, rb = X.gR(st3, ab[0][0]), X.gR(st3, ab[0][1])
            if [c for c in X.commonC(m, st3, i, j) if c not in (ra, rb)]:
                kinds['fm'] += 1
                total += 1
                continue
            sub = count(m, pre, st3, k + 1, l11, t6, budget, kinds)
            if sub is None:
                return None
            total += sub
    return total


def used_models():
    pts = LO.R.load_points()
    res = {}
    for fn in ['s17b_stage3_0_4', 's17b_stage3_4_25', 's17b_stage3_25_74', 's17b_stage3_74_118']:
        with gzip.open(os.path.join(S17B, fn + '.jsonl.gz'), 'rt') as fh:
            for line in fh:
                r = json.loads(line)
                res[r['i']] = r['res']
    seen = set()
    for i in sorted(res):
        rr = res[i]
        if not rr:
            continue
        arrs, _ = LO.R.enumerate_point(pts[i], keep=True)
        for s, v in rr.items():
            cells, clusters, sz, rot = arrs[s]
            A = LO.KL.Arr(cells, clusters, sz)
            if v['tool'] == 'RUNL':
                todo = [(v['info']['run'], (), v['info']['run'])]
            elif v['tool'] == 'FAM2':
                todo = [(ST.window_between(p, q), ((ST.face_id(A, p), ST.face_id(A, q)),), None)
                        for p, q in v['info']['unc']]
            else:
                continue
            for w, forced, wr in todo:
                key = ST.wkey(A, w, (tuple(sorted(ST._rel_ids(A, w, forced))), (), wr is not None, True))
                if key in seen:
                    continue
                seen.add(key)
                yield i, s, v['tool'], A, (cells, clusters, sz), w, forced, wr


def mirror_model(A, raw, w, forced, wr):
    cells, clusters, sz = raw
    M = LO.LM.Model(A, w)
    S = LO.LM.Search(M, cap=10)
    S.forced_chords = set(tuple(sorted((M.fid[a], M.fid[b]))) for a, b in forced)
    S.witness_positions = wr
    if not S.prepare():
        return None, 'base_bad'
    order = sorted(S.unc, key=S._prio)
    wit = S.boundary_labels(wr) if wr else []
    a = LO.arr_of_s17b(cells, clusters, sz)
    W = sorted(set(p % 17 for p in w))
    mm = LO.lmOf(a, W)
    freeof = {}
    for f in M.faces:
        if f['kind'] == 'gap':
            freeof[f['pos']] = sum(1 for x in f['cyc'] if M.names[x][0] == 'g')
    idx_of = {x: k for k, x in enumerate(mm['names'])}
    witm = [idx_of[LO.map_label(M.names[x], A, freeof)] for x in (wit or [])]
    d = dict(nl=mm['nl'], faces=mm['faces'], fpos=[list(t) for t in mm['fpos']], allow=[list(t) for t in mm['allow']],
             fedges=[list(t) for t in mm['fedges']], forced=[list(t) for t in mm['forced']],
             cna=[list(t) for t in mm['cna']], order=[list(p) for p in order],
             fpos_face=[None if q == 0 else q - 1 for q in mm['fcp']],
             forced_chords=[list(p) for p in sorted(S.forced_chords)], witness=witm, szat=mm['szat'], hints=[])
    m = X.M(d)
    pre, why = X.lmPrep(m)
    if pre is None:
        return None, 'prep ' + str(why)
    return (m, pre), None


def main():
    mode, nmax, cap, out = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), sys.argv[4]
    variants = {'base': [(True, True)], 'new': [(False, False)], 'both': [(True, True), (False, False)]}[mode]
    tot = collections.Counter()
    rows = []
    t0 = time.time()
    n = 0
    for i, s, tool, A, raw, w, forced, wr in used_models():
        if nmax and n >= nmax:
            break
        n += 1
        mp, why = mirror_model(A, raw, w, forced, wr)
        if mp is None:
            tot['skip_' + why.split()[0]] += 1
            rows.append([i, s, tool, w, why])
            continue
        m, pre = mp
        row = [i, s, tool, w]
        for l11, t6 in variants:
            tag = ('L' if l11 else 'l') + ('T' if t6 else 't')
            kinds = collections.Counter()
            budget = [cap]
            try:
                c = count(m, pre, pre['st'], 0, l11, t6, budget, kinds)
                st = 'refuted' if c is not None else 'survivor'
            except Cap:
                c, st = None, 'capped'
            tot[tag + '_' + st] += 1
            if c is not None:
                tot[tag + '_cnodes'] += c
                for kk, vv in kinds.items():
                    tot[tag + '_' + kk] += vv
            row.append([tag, st, c])
        rows.append(row)
        if n % 100 == 0:
            print(n, dict(tot), '%.0f s' % (time.time() - t0), flush=True)
    tot['models'] = n
    tot['seconds'] = int(time.time() - t0)
    print(json.dumps(dict(tot)), flush=True)
    json.dump({'total': dict(tot), 'rows': rows, 'cap': cap, 'mode': mode}, open(out, 'w'))


if __name__ == '__main__':
    main()
