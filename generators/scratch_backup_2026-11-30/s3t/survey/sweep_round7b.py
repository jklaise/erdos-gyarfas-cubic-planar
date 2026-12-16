"""Round 7b closure sweep (supersedes sweep_round7.py for T1 and for the maximality split).

Changes against sweep_round7.py:
  1. T1 uses only exact union edges. Cluster-face edges are exact. A face-0 edge (p, p+1) is exact only
     when both p and p+1 are anchored: a label below K that some decided or path vertex carries.
     Compressed segments of the shortened face have unanchored endpoints, so they are excluded.
  2. Every open full run (K, a) is stored. No maximality rule is hard-coded. The analysis classifies the
     open placements afterwards.
  3. Every T1 cycle used is re-checked against the exact edges (simple, right length, exact edges).
Base tools (M2, T3, L13) are unchanged. PAR is unchanged (it never connects).
"""
import sys, json, collections, time, itertools
SURVEY = '/private/tmp/claude-501/-Users-janis-klaise-git-collatz/39a370fc-91a0-42cb-9c28-f0b2dc2d6cbf/scratchpad/s3t/survey'
sys.path.insert(0, SURVEY)
import probe_par_t1 as pp   # gen_probe (base only), par_counts, BASE, FULL, SAMPLE, T
import leafvariants2 as lv2
import s3t_gen as g

T = pp.T
OUT = SURVEY + '/sweep_round7b.json'
U7 = (4, 8, 16, 32, 64, 128)


def anchored(st, K):
    return {lab for (_, lab) in st if lab < K}


def exact_adj(P, st):
    K = P.L
    anch = anchored(st, K)
    adj = collections.defaultdict(set)
    for i in range(len(P.faces)):
        s, cyc = P.faces[i]
        lab = g.lab_face(P, st, i)
        n = len(lab)
        for k in range(n):
            x, y = lab[k], lab[(k + 1) % n]
            if x is None or y is None or x == y:
                continue
            if s == 0 and not (x in anch and y in anch):
                continue
            adj[x].add(y)
            adj[y].add(x)
    return adj


def exact_edges(P, st):
    adj = exact_adj(P, st)
    return {frozenset((x, y)) for x in adj for y in adj[x]}


def t1_exact(P, st):
    adj = exact_adj(P, st)
    verts = sorted(adj)
    for length in U7:
        if len(verts) < length:
            continue
        steps = 0
        for s0 in verts:
            stack = [(s0, (s0,))]
            while stack:
                v, path = stack.pop()
                steps += 1
                if steps > lv2.BUDGET:
                    break
                if len(path) == length:
                    if s0 in adj[v]:
                        return (length, list(path))
                    continue
                for w in adj[v]:
                    if w in path or w < s0:
                        continue
                    stack.append((w, path + (w,)))
            if steps > lv2.BUDGET:
                break
    return None


def verify_exact(P, st, c):
    length, cyc = c
    n = len(cyc)
    if n != length or len(set(cyc)) != n:
        return False
    E = exact_edges(P, st)
    return all(frozenset((cyc[q], cyc[(q + 1) % n])) in E for q in range(n))


def gen_surv2(P, st, depth, stats, tools, rec_t1, survivors):
    stats['nodes'] += 1
    if depth >= len(P.order):
        if len(survivors) < 1:
            survivors.append([[list(k), y] for k, y in st])
        return None
    s, v = P.order[depth]
    kids = []
    for lab in g.cands(P, st, s, depth):
        st2 = [((s, v), lab)] + st
        leaf = None
        if 'M2' in tools:
            w = g.find_m2(P, st2)
            if w is not None:
                leaf = ('m2', w)
        if leaf is None and 'T3' in tools:
            w = g.find_t3(P, st2)
            if w is not None:
                leaf = ('t3', w)
        if leaf is None and 'L13' in tools:
            w = g.find_l13(P, st2)
            if w is not None:
                leaf = ('l13', w)
        if leaf is None and 'T1A' in tools:
            c = t1_exact(P, st2)
            if c is not None:
                leaf = ('t1', c[0])
                rec_t1.append((st2, c))
        if leaf is None and 'PAR' in tools:
            stats['par_attempts'] += 1
            triples, found = pp.par_counts(P, st2)
            if triples > 0:
                stats['par_states_with_triple'] += 1
            if found is not None:
                stats['par_connected'] += 1
                leaf = ('par', found)
        if leaf is not None:
            kids.append(leaf)
            stats[leaf[0]] += 1
        else:
            sub = gen_surv2(P, st2, depth + 1, stats, tools, rec_t1, survivors)
            if sub is None:
                stats['survivor'] += 1
                return None
            kids.append(sub)
    return ('node', kids)


def sweep_one(k1, k2, o1, o2):
    t1o = g.mirror(T[k1]) if o1 == 'm' else T[k1]
    t2o = g.mirror(T[k2]) if o2 == 'm' else T[k2]
    n1, m1 = T[k1]['n'], len(T[k1]['path'])
    n2, m2 = T[k2]['n'], len(T[k2]['path'])
    lo, hi = max(m1, m2), 3 * (n1 + n2)
    res = collections.Counter()
    opens = []
    first_surv = None
    t1_bad = 0
    for K in range(lo, hi + 1):
        alist = sorted({a % K for a in range(-(m2 - 1), m1)})
        for a in alist:
            P = g.LPair(t1o, t2o, K, a)
            st = g.init_state(P)
            tb = pp.gen_probe(P, st, 0, collections.Counter(), pp.BASE, [])
            stats = collections.Counter()
            rec = []
            survivors = []
            tf = gen_surv2(P, st, 0, stats, pp.FULL, rec, survivors)
            res['runs'] += 1
            res['closed_base'] += tb is not None
            res['closed_full'] += tf is not None
            for (st2, c) in rec:
                res['t1_leaves'] += 1
                if not verify_exact(P, st2, c):
                    t1_bad += 1
            for kk, vv in stats.items():
                res['leaf_' + kk] += vv
            if tf is None:
                opens.append([K, a])
                if first_surv is None:
                    first_surv = {'K': K, 'a': a, 'survivor_decisions_and_labels': survivors[0] if survivors else None}
    res['t1_leaves_FAILED_check'] = t1_bad
    return dict(res), opens, first_surv


if __name__ == '__main__':
    out = {}
    for (k1, k2) in pp.SAMPLE:
        for oo in ['nn', 'nm', 'mn', 'mm']:
            key = '%d,%d,%s' % (k1, k2, oo)
            t0 = time.time()
            res, opens, first = sweep_one(k1, k2, oo[0], oo[1])
            out[key] = {'m1m2': [len(T[k1]['path']), len(T[k2]['path'])], 'counts': res,
                        'open_full_all': opens, 'first_survivor': first,
                        'secs': round(time.time() - t0, 1)}
            print(key, res, 'open', len(opens), 'secs', out[key]['secs'], flush=True)
            json.dump(out, open(OUT, 'w'), indent=1, default=str)
    print('DONE', flush=True)
