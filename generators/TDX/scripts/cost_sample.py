"""TDX cost sample. For a pair (k1, k2): every orientation, every signed offset class, every face length K from
max(m1, m2) to K'(class) = |arc union| + 2 (the shortened lengths of the row-only route). Emit the XCert tree with
the emit_xcert leaves (phase 2, SUB first), h22 restricted to cluster faces, T4 as the last survivor leaf, and a root
leaf when the initial state is refuted. Report leaves, nodes, failures (unclosed survivor), budget stops.
Usage: cost_sample.py OUTJSON k1,k2 [k1,k2 ...]   (env-free; per-run node budget NB, per-pair time cap TCAP s)."""
import importlib.util, io, contextlib, collections, json, sys, time, math
S3L = '/private/tmp/claude-501/-Users-janis-klaise-git-collatz/39a370fc-91a0-42cb-9c28-f0b2dc2d6cbf/scratchpad/s3l'
spec = importlib.util.spec_from_file_location('em', S3L + '/emit_xcert.py')
em = importlib.util.module_from_spec(spec)
with contextlib.redirect_stdout(io.StringIO()):
    spec.loader.exec_module(em)
g, s12 = em.g, em.s12
sw = s12.sw
NB = 400000
TCAP = 300.0

def t22_cluster(P, st, cap=200000):
    """emit_xcert.t22_witness restricted to cluster faces (index >= 1)."""
    TARGETS = em.TARGETS
    nf = len(P.faces)
    cand = {}
    for i in range(1, nf):
        if not em.face_done(P, st, i):
            continue
        l = em.labs(P, st, i); n = len(l)
        es = frozenset(frozenset((l[p], l[(p + 1) % n])) for p in range(n))
        if es not in cand:
            cand[es] = i
    if not cand:
        return None
    keys = list(cand); idxs = [cand[k] for k in keys]
    W = [len(P.faces[i][1]) - 2 for i in idxs]
    adj = [set() for _ in keys]
    for a_ in range(len(keys)):
        for b_ in range(a_ + 1, len(keys)):
            if keys[a_] & keys[b_]:
                adj[a_].add(b_); adj[b_].add(a_)
    maxw = max(TARGETS)
    frontier = [(v,) for v in range(len(keys)) if W[v] <= maxw]
    seen = set(frozenset(t) for t in frontier); count = 0
    while frontier:
        nxt = []
        for S in frontier:
            Sset = set(S); wS = sum(W[v] for v in S)
            if wS in TARGETS:
                return int(round(math.log2(wS + 2))), [idxs[v] for v in S]
            for u in range(len(keys)):
                if u in Sset or wS + W[u] > maxw or len(adj[u] & Sset) != 1:
                    continue
                S2 = S + (u,); fs = frozenset(S2)
                if fs in seen: continue
                seen.add(fs); nxt.append(S2); count += 1
                if count > cap: return None
        frontier = nxt
    return None

def same_faces(P, st):
    nf = len(P.faces)
    s1 = set(frozenset(em.labs(P, st, i)) for i in range(nf) if P.faces[i][0] == 1)
    s2 = set(frozenset(em.labs(P, st, i)) for i in range(nf) if P.faces[i][0] == 2)
    return s1 == s2

def survivor_kind(P, st):
    if same_faces(P, st): return 'same'
    if em.sub_witness(P, st) is not None: return 'sub'
    if em.sub1_witness(P, st) is not None: return 'sub1'
    if t22_cluster(P, st) is not None: return 'h22'
    if sw.t4_witness(P, st) is not None: return 't4'
    return None

class Budget(Exception):
    pass

def count_tree(P, st, depth, stats, deadline):
    s, v = P.order[depth]
    for lab in g.cands(P, st, s, depth):
        st2 = [((s, v), lab)] + st
        leaf = em.partial_leaf(P, st2, 2)
        if leaf is not None:
            stats['leaves'] += 1; stats[leaf[0]] += 1
            continue
        if depth + 1 == len(P.order):
            k = survivor_kind(P, st2)
            if k is None:
                stats['unclosed'] += 1; stats['leaves'] += 1
            else:
                stats['leaves'] += 1; stats[k] += 1
            continue
        stats['nodes'] += 1
        if stats['nodes'] > NB or time.time() > deadline:
            raise Budget()
        count_tree(P, st2, depth + 1, stats, deadline)

def run(k1, k2, oo, K, a, deadline):
    P = em.mkP(k1, k2, oo, K, a)
    st0 = g.init_state(P)
    stats = collections.Counter()
    root = em.partial_leaf(P, st0, 2)
    if root is not None:
        stats['leaves'] = 1; stats['root_' + root[0]] = 1
        return stats
    if not P.order:
        k = survivor_kind(P, st0)
        stats['leaves'] = 1; stats[k or 'unclosed'] += 1
        return stats
    stats['nodes'] = 1
    try:
        count_tree(P, st0, 0, stats, deadline)
    except Budget:
        stats['budget'] = 1
    return stats

def pair_runs(k1, k2):
    T = em.T
    m1, m2 = len(T[k1]['path']), len(T[k2]['path'])
    out = []
    for oo in ['nn', 'nm', 'mn', 'mm']:
        for K in range(max(m1, m2), m1 + m2 + 2):
            seen = set()
            for rel in range(-(m2 - 1), m1):
                arc = max(m1 - 1, rel + m2 - 1) - min(0, rel) + 1
                if arc + 2 < K:
                    continue
                a = rel % K
                if (oo, a) in seen: continue
                seen.add((oo, a))
                out.append((oo, K, a, rel))
    return out

if __name__ == '__main__':
    outp = sys.argv[1]
    res = {}
    for pr in sys.argv[2:]:
        k1, k2 = map(int, pr.split(','))
        t0 = time.time(); deadline = t0 + TCAP
        tot = collections.Counter(); per = []
        runs = pair_runs(k1, k2)
        for (oo, K, a, rel) in runs:
            if time.time() > deadline:
                tot['runs_skipped_time'] += 1; continue
            st = run(k1, k2, oo, K, a, deadline)
            per.append([oo, K, a, rel, dict(st)])
            tot['runs'] += 1
            for k, v in st.items(): tot[k] += v
            if any(k.startswith('root_') for k in st): tot['root_runs'] += 1
        res['%d,%d' % (k1, k2)] = {'tot': dict(tot), 'secs': round(time.time() - t0, 1), 'nruns': len(runs), 'per': per}
        print(k1, k2, 'nruns', len(runs), dict(tot), 'secs', round(time.time() - t0, 1), flush=True)
        json.dump(res, open(outp, 'w'))
    print('DONE', flush=True)
