"""Round 7 probes: PAR positive control and counts, T1 cycle hand-check, label bound L + |order| <= 255.

Read-only with respect to the project. Writes one JSON summary next to this script.
"""
import sys, json, collections, itertools, types
SURVEY = '/private/tmp/claude-501/-Users-janis-klaise-git-collatz/39a370fc-91a0-42cb-9c28-f0b2dc2d6cbf/scratchpad/s3t/survey'
sys.path.insert(0, '/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/S3T')
sys.path.insert(0, SURVEY)
import s3t_gen as g
import leafvariants2 as lv2

U7 = (4, 8, 16, 32, 64, 128)
BASE = {'M2', 'T3', 'L13'}
T1ONLY = BASE | {'T1A'}
FULL = T1ONLY | {'PAR'}
SAMPLE = [(1, 1), (1, 21), (11, 3), (21, 21), (6, 12), (21, 30)]
summary = {}


def is_real_edge(P, st, x, y):
    """Return the (face index, position) pairs at which {x, y} is a consecutive labelled pair."""
    hits = []
    for i in range(len(P.faces)):
        lab = g.lab_face(P, st, i)
        n = len(lab)
        for k in range(n):
            a, b = lab[k], lab[(k + 1) % n]
            if a is not None and b is not None and a != b and {a, b} == {x, y}:
                hits.append((i, k))
    return hits


def t1_cycle(P, st):
    """Same search order and budget as leafvariants2.find_t1all, but returns (length, cycle)."""
    adj = lv2.union_adj(P, st)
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


def par_counts(P, st):
    """Count triples of faces with three distinct pairwise shared edges, and report one that passes
    the connectivity test (same test as leafvariants2.find_par)."""
    faces_edges = []
    for i in range(len(P.faces)):
        lab = g.lab_face(P, st, i)
        n = len(lab)
        E = set()
        for k in range(n):
            x, y = lab[k], lab[(k + 1) % n]
            if x is not None and y is not None and x != y:
                E.add(frozenset((x, y)))
        faces_edges.append(E)
    adj = lv2.union_adj(P, st)
    triples = 0
    found = None
    for i, j, k in itertools.combinations(range(len(faces_edges)), 3):
        Eij = faces_edges[i] & faces_edges[j]
        Eik = faces_edges[i] & faces_edges[k]
        Ejk = faces_edges[j] & faces_edges[k]
        for e12 in Eij:
            for e13 in Eik:
                for e23 in Ejk:
                    T = {e12, e13, e23}
                    if len(T) < 3:
                        continue
                    triples += 1
                    if found is None:
                        for e in T:
                            x, y = tuple(e)
                            if lv2.connected(adj, x, y, T):
                                found = (i, j, k)
                                break
    return triples, found


# ---------- (a) PAR positive control: synthetic configuration ----------
# Four faces (all side 1, labels equal vertex ids). Faces 0, 1, 2 pairwise share one edge:
# {0,1} (faces 0,1), {1,2} (faces 0,2), {1,3} (faces 1,2). Edges 0-4 and 4-1 link 0 and 1
# outside those three edges, so the connectivity test should pass.
synthetic = types.SimpleNamespace(faces=[(1, [0, 1, 2]), (1, [0, 1, 3]), (1, [1, 2, 3]), (1, [0, 4, 1])])
st_syn = [((1, v), v) for v in range(5)]
tri_syn, found_syn = par_counts(synthetic, st_syn)
summary['par_positive_control'] = {'triples': tri_syn, 'found': found_syn}
print('PAR positive control: triples', tri_syn, 'found', found_syn, flush=True)

# Negative control: same faces without the edge 0-4-1 path. Connectivity must fail.
synthetic_neg = types.SimpleNamespace(faces=[(1, [0, 1, 2]), (1, [0, 1, 3]), (1, [1, 2, 3])])
tri_neg, found_neg = par_counts(synthetic_neg, [((1, v), v) for v in range(4)])
summary['par_negative_control'] = {'triples': tri_neg, 'found': found_neg}
print('PAR negative control: triples', tri_neg, 'found', found_neg, flush=True)

# ---------- (b) label bound over all ordered pairs ----------
T = g.read_types()
keys = sorted(T)
worst = []
max_tot = -1
argmax = None
n_over = 0
order_check_ok = True
for k1 in keys:
    for k2 in keys:
        t1, t2 = T[k1], T[k2]
        n1, n2 = t1['n'], t2['n']
        m1, m2 = len(t1['path']), len(t2['path'])
        hi = 3 * (n1 + n2)
        P = g.LPair(t1, t2, hi, 0)
        if len(P.order) != (n1 - m1) + (n2 - m2):
            order_check_ok = False
        tot = hi + len(P.order)
        if tot > 255:
            n_over += 1
        if tot > max_tot:
            max_tot, argmax = tot, (k1, k2, hi, len(P.order))
for k1, k2 in SAMPLE:
    t1, t2 = T[k1], T[k2]
    n1, n2 = t1['n'], t2['n']
    m1, m2 = len(t1['path']), len(t2['path'])
    hi = 3 * (n1 + n2)
    P = g.LPair(t1, t2, hi, 0)
    worst.append({'pair': [k1, k2], 'n': [n1, n2], 'm': [m1, m2], 'hi_L': hi, 'order_len': len(P.order),
                  'L_plus_order': hi + len(P.order)})
summary['label_bound'] = {'ordered_pairs': len(keys) ** 2, 'max_L_plus_order': max_tot,
                          'argmax_(k1,k2,L,|order|)': argmax, 'pairs_over_255': n_over,
                          'order_is_nonpath_count': order_check_ok, 'sample': worst}
print('label bound: max L+|order| =', max_tot, 'at', argmax, '; pairs over 255:', n_over,
      '; order = non-path count:', order_check_ok, flush=True)
for w in worst:
    print('  sample', w, flush=True)

# ---------- (c) T1 hand-check and PAR counts on the sampled pairs, orientation nn ----------


def gen_probe(P, st, depth, stats, tools, rec_t1):
    stats['nodes'] += 1
    if depth >= len(P.order):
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
            c = t1_cycle(P, st2)
            if c is not None:
                leaf = ('t1', c[0])
                rec_t1.append((depth, st2, c))
                stats['t1'] += 1
        if leaf is None and 'PAR' in tools:
            stats['par_attempts'] += 1
            triples, found = par_counts(P, st2)
            if triples > 0:
                stats['par_states_with_triple'] += 1
            if found is not None:
                stats['par_connected'] += 1
                leaf = ('par', found)
        if leaf is not None:
            kids.append(leaf)
            stats[leaf[0]] += 1
        else:
            sub = gen_probe(P, st2, depth + 1, stats, tools, rec_t1)
            if sub is None:
                stats['survivor'] += 1
                return None
            kids.append(sub)
    return ('node', kids)


def run_pair(k1, k2, o1='n', o2='n', tools=FULL, want_t1_example=False):
    t1o = g.mirror(T[k1]) if o1 == 'm' else T[k1]
    t2o = g.mirror(T[k2]) if o2 == 'm' else T[k2]
    n1, m1 = T[k1]['n'], len(T[k1]['path'])
    n2, m2 = T[k2]['n'], len(T[k2]['path'])
    lo, hi = max(m1, m2), 3 * (n1 + n2)
    tot = collections.Counter()
    ex = None
    for K in range(lo, hi + 1):
        alist = sorted({a % K for a in range(-(m2 - 1), m1)})
        for a in alist:
            P = g.LPair(t1o, t2o, K, a)
            st = g.init_state(P)
            stats = collections.Counter()
            rec_t1 = []
            tree = gen_probe(P, st, 0, stats, tools, rec_t1)
            tot['runs'] += 1
            tot['closed'] += tree is not None
            for kk, vv in stats.items():
                tot[kk] += vv
            if want_t1_example and tree is not None and ex is None:
                base_tree = gen_probe(P, st, 0, collections.Counter(), BASE, [])
                if base_tree is None and rec_t1:
                    depth0, st2, c = rec_t1[0]
                    length, cyc = c
                    n = len(cyc)
                    edges = []
                    for q in range(n):
                        x, y = cyc[q], cyc[(q + 1) % n]
                        edges.append({'edge': [x, y], 'realised_at': is_real_edge(P, st2, x, y)})
                    ex = {'K': K, 'a': a, 'depth_of_t1_leaf': depth0, 'cycle': cyc, 'length': length,
                          'distinct': len(set(cyc)) == n, 'all_edges_real': all(e['realised_at'] for e in edges),
                          'edges': edges, 'decision_prefix': [[[e[0][0], e[0][1]], e[1]] for e in st2[:depth0 + 1]]}
    return dict(tot), ex


if __name__ == '__main__':
    out = {}
    for (k1, k2) in SAMPLE:
        t0 = __import__('time').time()
        tot, ex = run_pair(k1, k2, 'n', 'n', FULL, want_t1_example=True)
        key = '%d,%d,nn' % (k1, k2)
        out[key] = {'counts': tot, 'T1_example': ex, 'secs': round(__import__('time').time() - t0, 1)}
        print(key, {k: v for k, v in tot.items()}, 'secs', out[key]['secs'], flush=True)
        json.dump({'summary': summary, 'pairs': out}, open(SURVEY + '/probe_par_t1.json', 'w'), indent=1,
                  default=str)
    t0 = __import__('time').time()
    tot, ex = run_pair(21, 21, 'n', 'm', FULL, want_t1_example=True)
    out['21,21,nm'] = {'counts': tot, 'T1_example': ex, 'secs': round(__import__('time').time() - t0, 1)}
    print('21,21,nm', tot, 'secs', out['21,21,nm']['secs'], flush=True)
    summary['pairs'] = out
    json.dump({'summary': summary, 'pairs': out}, open(SURVEY + '/probe_par_t1.json', 'w'), indent=1, default=str)
    print('DONE', flush=True)
