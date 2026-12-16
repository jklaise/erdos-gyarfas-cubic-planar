"""Round 10 closure sweep on the six pairs, with the HK 2.3 (1) to (4) leaves (sweep12). Leaves: M2, T3, L13 and T1 (base leaves, closed without survivors),
and T4 at each complete survivor. T1 is the exact cycle search of sweep_round7b (step budget as in leafvariants2),
with an explicit witness: the cycle of labels and, for each edge, a face index and a position (the form that
the Lean check `t1Check` reads). T6 and the tree-level SAME leaf are not included.
A run is closed_leaves (no survivor), closed_T4 (every survivor has a T4 witness), or open.
"""
import collections, json, sys, time
SURVEY = '/private/tmp/claude-501/-Users-janis-klaise-git-collatz/39a370fc-91a0-42cb-9c28-f0b2dc2d6cbf/scratchpad/s3t/survey'
sys.path.insert(0, SURVEY)
import sweep_round9 as sw
import s3t_gen as g
import leafvariants2 as lv2
import sweep_round7b as s7
T = sw.T
OUT = SURVEY + '/sweep12.json'
U7 = (4, 8, 16, 32, 64, 128)


def t1_witness(P, st):
    """A T1 witness (cycle, edges) or None. edges[q] = (i, k): face index i and position k such that the labels of
    face i at k and k+1 (modulo the length) are the two labels of the cycle edge q, in some order."""
    K = P.L
    anch = s7.anchored(st, K)
    adj = collections.defaultdict(dict)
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
            adj[x].setdefault(y, (i, k))
            adj[y].setdefault(x, (i, k))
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
                        edges = []
                        cyc = list(path)
                        for q in range(length):
                            x, y = cyc[q], cyc[(q + 1) % length]
                            edges.append(adj[x][y])
                        return {'cyc': cyc, 'edges': edges, 'length': length}
                    continue
                for w in adj[v]:
                    if w in path or w < s0:
                        continue
                    stack.append((w, path + (w,)))
            if steps > lv2.BUDGET:
                break
    return None


def find_t6_23_1(P, st):
    """HK 2.3 (1), item23_one: two distinct 3-faces are not adjacent. Two distinct triangles that share two labels
    share the edge between those labels (every pair of vertices of a triangle is an edge), so they are adjacent."""
    nf = len(P.faces)
    labs = [g.lab_face(P, st, i) for i in range(nf)]
    tri = [i for i in range(nf) if len(P.faces[i][1]) == 3]
    for x_i, i in enumerate(tri):
        for j in tri[x_i + 1:]:
            if not g.distinct(P, i, j):
                continue
            common = set(l for l in labs[i] if l is not None) & set(l for l in labs[j] if l is not None)
            if len(common) >= 2:
                return (i, j, sorted(common)[:2])
    return None


def edges_of(P, st, i):
    """Undirected edges of face i (frozensets of two labels) with both labels determined and consecutive."""
    l = g.lab_face(P, st, i)
    n = len(l)
    out = set()
    for p in range(n):
        a, b = l[p], l[(p + 1) % n]
        if a is None or b is None or a == b:
            continue
        out.add(frozenset((a, b)))
    return out


def find_t6_adj_same_len(P, st):
    """HK 2.3 (1) and (2), item23_one and item23_two: two distinct faces of length 3 (or two of length 5) are not
    adjacent. Adjacent means a common edge (FaceAdj, HK Base.lean). Returns the leaf kind or None."""
    nf = len(P.faces)
    E = [edges_of(P, st, i) for i in range(nf)]
    for i in range(nf):
        Li = len(P.faces[i][1])
        if Li not in (3, 5):
            continue
        for j in range(i + 1, nf):
            if len(P.faces[j][1]) != Li or not g.distinct(P, i, j):
                continue
            if E[i] & E[j]:
                return 't6_23_1' if Li == 3 else 't6_23_2'
    return None


def find_t6_23_3(P, st):
    """HK 2.3 (3), item23_three: a 6-face is adjacent to at most one 3-face. Two distinct 3-faces that are both
    adjacent to one 6-face give a contradiction (the Lean conclusion is g = h)."""
    nf = len(P.faces)
    E = [edges_of(P, st, i) for i in range(nf)]
    for f in range(nf):
        if len(P.faces[f][1]) != 6:
            continue
        adj3 = [h for h in range(nf) if len(P.faces[h][1]) == 3 and E[f] & E[h]]
        for x_i, a_ in enumerate(adj3):
            for b_ in adj3[x_i + 1:]:
                if g.distinct(P, a_, b_):
                    return 't6_23_3'
    return None


def find_t6_23_4(P, st):
    """HK 2.3 (4) via item22_two with m = 3: the three corner faces at a vertex have length sum 6 + 2^3 = 14 when
    their lengths are 3, 5, 6 in any order. A vertex lies on exactly three faces (cubic, one corner per face), so
    three faces of lengths 3, 5, 6 through a label are the three corner faces at that vertex."""
    nf = len(P.faces)
    labs = [g.lab_face(P, st, i) for i in range(nf)]
    verts = set(l for lab in labs for l in lab if l is not None)
    for x in sorted(verts):
        inc = [i for i in range(nf) if x in labs[i]]
        if len(inc) != 3:
            continue
        if sorted(len(P.faces[i][1]) for i in inc) == [3, 5, 6]:
            return 't6_23_4'
    return None


def find_t6(P, st):
    """Returns the T6 leaf kind that fires on the state, or None."""
    for fn in (find_t6_adj_same_len, find_t6_23_3, find_t6_23_4):
        kind = fn(P, st)
        if kind is not None:
            return kind
    return None


def collect10(P, st, depth, stats, survivors, t1s):
    """Returns True when the subtree closes with M2, T3, L13 or T1 leaves only."""
    stats['nodes'] += 1
    if depth >= len(P.order):
        survivors.append(st)
        return False
    s, v = P.order[depth]
    closed = True
    for lab in g.cands(P, st, s, depth):
        st2 = [((s, v), lab)] + st
        leaf = None
        if g.find_m2(P, st2) is not None:
            leaf = 'm2'
        if leaf is None and g.find_t3(P, st2) is not None:
            leaf = 't3'
        if leaf is None and g.find_l13(P, st2) is not None:
            leaf = 'l13'
        if leaf is None:
            leaf = find_t6(P, st2)
        if leaf is None:
            w = t1_witness(P, st2)
            if w is not None:
                leaf = 't1'
                t1s.append({'state': [[list(e[0]), e[1]] for e in st2], 'witness': w})
        if leaf is not None:
            stats[leaf] += 1
            continue
        if not collect10(P, st2, depth + 1, stats, survivors, t1s):
            closed = False
    return closed


def probe10(k1, k2, o1, o2, K, a):
    t1o = g.mirror(T[k1]) if o1 == 'm' else T[k1]
    t2o = g.mirror(T[k2]) if o2 == 'm' else T[k2]
    P = g.LPair(t1o, t2o, K, a)
    st = g.init_state(P)
    stats = collections.Counter()
    survivors, t1s = [], []
    if collect10(P, st, 0, stats, survivors, t1s):
        return 'closed_leaves', {'leaves': dict(stats), 't1': t1s}
    wits, unrefuted = [], None
    for s_ in survivors:
        w = sw.t4_witness(P, s_)
        if w is None:
            if unrefuted is None:
                unrefuted = s_
        else:
            wits.append({'K': K, 'a': a, 'state': [[list(e[0]), e[1]] for e in s_], 'type_index': w[0],
                         'anchor': w[1], 'img': [[ci, r] for (k, ci, r) in sorted(w[2], key=lambda z: z[0])]})
    if unrefuted is None:
        return 'closed_T4', {'survivors': len(survivors), 'witnesses': wits, 'leaves': dict(stats), 't1': t1s}
    return 'open', {'K': K, 'a': a, 'survivors': len(survivors), 'refuted': len(wits),
                    'example_state': [[list(e[0]), e[1]] for e in unrefuted], 'leaves': dict(stats)}


def sweep10(k1, k2, o1, o2):
    n1, m1 = T[k1]['n'], len(T[k1]['path'])
    n2, m2 = T[k2]['n'], len(T[k2]['path'])
    lo, hi = max(m1, m2), 3 * (n1 + n2)
    res = collections.Counter()
    open_runs, witnesses, t1_count = [], [], 0
    for K in range(lo, hi + 1):
        for a in sorted({x % K for x in range(-(m2 - 1), m1)}):
            status, info = probe10(k1, k2, o1, o2, K, a)
            res['runs'] += 1
            res[status] += 1
            if status == 'closed_T4':
                res['survivors_T4'] += info['survivors']
                witnesses.extend(info['witnesses'])
            if status == 'open':
                res['survivors_open'] += info['survivors']
                open_runs.append(info)
            if status == 'closed_leaves' or status == 'closed_T4':
                t1_count += len(info.get('t1', []))
    return dict(res), open_runs, witnesses, t1_count


if __name__ == '__main__':
    out = {}
    pairs = sw.PAIRS
    for (k1, k2) in pairs:
        for oo in sw.ORIENTS:
            key = '%d,%d,%s' % (k1, k2, oo)
            t0 = time.time()
            counts, open_runs, witnesses, t1n = sweep10(k1, k2, oo[0], oo[1])
            out[key] = {'counts': counts, 'open_runs': open_runs, 'T4_witnesses': witnesses, 'T1_leaves_in_closed': t1n,
                        'secs': round(time.time() - t0, 1)}
            print(key, counts, 'T1 leaves', t1n, 'secs', out[key]['secs'], flush=True)
            json.dump(out, open(OUT, 'w'), default=str)
    print('DONE', flush=True)
