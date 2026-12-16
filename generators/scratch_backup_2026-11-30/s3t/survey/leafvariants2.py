import sys, time, json, collections, itertools
sys.path.insert(0, '/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/S3T')
import s3t_gen as g
sys.path.insert(0, '/private/tmp/claude-501/-Users-janis-klaise-git-collatz/39a370fc-91a0-42cb-9c28-f0b2dc2d6cbf/scratchpad/s3t/survey')
import leafvariants as lv   # reuses gen3's base tools and same_check via its own helpers

BUDGET = 3000        # DFS steps per (state, cycle length); exceeding it is recorded
U7 = (4, 8, 16, 32, 64, 128)
budget_hits = collections.Counter()

def union_adj(P, st):
    adj = collections.defaultdict(set)
    for i in range(len(P.faces)):
        lab = g.lab_face(P, st, i)
        n = len(lab)
        for k in range(n):
            x, y = lab[k], lab[(k + 1) % n]
            if x is not None and y is not None and x != y:
                adj[x].add(y); adj[y].add(x)
    return adj

def find_t1all(P, st):
    adj = union_adj(P, st)
    verts = sorted(adj)
    for length in U7:
        if len(verts) < length:
            continue
        steps = 0
        hit = False
        for s0 in verts:
            stack = [(s0, (s0,))]
            while stack and not hit:
                v, path = stack.pop()
                steps += 1
                if steps > BUDGET:
                    budget_hits[length] += 1
                    break
                if len(path) == length:
                    if s0 in adj[v]:
                        return ('t1', length)
                    continue
                for w in adj[v]:
                    if w in path or w < s0:
                        continue
                    stack.append((w, path + (w,)))
            if steps > BUDGET:
                break
    return None

def connected(adj, x, y, banned):
    seen = {x}; q = [x]
    while q:
        v = q.pop()
        if v == y:
            return True
        for w in adj[v]:
            e = frozenset((v, w))
            if e in banned or w in seen:
                continue
            seen.add(w); q.append(w)
    return False

def find_par(P, st):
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
    adj = union_adj(P, st)
    nf = len(faces_edges)
    for i, j, k in itertools.combinations(range(nf), 3):
        Eij = faces_edges[i] & faces_edges[j]
        Eik = faces_edges[i] & faces_edges[k]
        Ejk = faces_edges[j] & faces_edges[k]
        for e12 in Eij:
            for e13 in Eik:
                for e23 in Ejk:
                    T = {e12, e13, e23}
                    if len(T) < 3:
                        continue
                    for e in T:
                        x, y = tuple(e)
                        if connected(adj, x, y, T):
                            return ('par', (i, j, k))
    return None

def gen4(P, st, depth, stats, tools):
    stats['nodes'] += 1
    if depth >= len(P.order):
        if 'SAME' in tools and lv.same_check(P, st):
            return ('same', None)
        return None
    s, v = P.order[depth]
    kids = []
    for lab in g.cands(P, st, s, depth):
        st2 = [((s, v), lab)] + st
        leaf = None
        if 'M2' in tools:
            w = g.find_m2(P, st2)
            if w is not None: leaf = ('m2', w)
        if leaf is None and 'T3' in tools:
            w = g.find_t3(P, st2)
            if w is not None: leaf = ('t3', w)
        if leaf is None and 'L13' in tools:
            w = g.find_l13(P, st2)
            if w is not None: leaf = ('l13', w)
        if leaf is None and 'T1A' in tools:
            w = find_t1all(P, st2)
            if w is not None: leaf = w
        if leaf is None and 'PAR' in tools:
            w = find_par(P, st2)
            if w is not None: leaf = w
        if leaf is not None:
            kids.append(leaf); stats[leaf[0]] += 1
        else:
            sub = gen4(P, st2, depth + 1, stats, tools)
            if sub is None:
                stats['survivor'] += 1
                return None
            kids.append(sub)
    return ('node', kids)

def tree_leaves(t):
    if t[0] == 'node':
        c = collections.Counter()
        for k in t[1]:
            c.update(tree_leaves(k))
        return c
    return collections.Counter({t[0]: 1})

if __name__ == '__main__':
    outpath = sys.argv[1]
    orients = sys.argv[2].split(',')
    pairs = [tuple(map(int, p.split(','))) for p in sys.argv[3:]]
    T = g.read_types()
    variants = {'T1A': {'M2', 'T3', 'L13', 'T1A'}, 'full': {'M2', 'T3', 'L13', 'T1A', 'PAR'}}
    out = {}
    for (k1, k2) in pairs:
        n1, m1 = T[k1]['n'], len(T[k1]['path']); n2, m2 = T[k2]['n'], len(T[k2]['path'])
        lo, hi = max(m1, m2), 3 * (n1 + n2)
        for o1, o2 in [(a, b) for a in 'nm' for b in 'nm']:
            key = '%d,%d,%s%s' % (k1, k2, o1, o2)
            if key.split(',')[2] not in orients:
                continue
            t0 = time.time()
            rec = {v: collections.Counter() for v in variants}
            examples = {v: [] for v in variants}
            for K in range(lo, hi + 1):
                alist = sorted({a % K for a in range(-(m2 - 1), m1)})
                for a in alist:
                    for name, tools in variants.items():
                        t1 = g.mirror(T[k1]) if o1 == 'm' else T[k1]
                        t2 = g.mirror(T[k2]) if o2 == 'm' else T[k2]
                        P = g.LPair(t1, t2, K, a)
                        st = g.init_state(P)
                        stats = collections.Counter()
                        tree = gen4(P, st, 0, stats, tools)
                        rec[name]['runs'] += 1
                        if tree is not None:
                            rec[name]['closed'] += 1
                            lvv = tree_leaves(tree)
                            rec[name]['closed_leaves'] += sum(lvv.values())
                            for kk, vv in lvv.items():
                                rec[name]['closed_leaves_' + kk] += vv
                        else:
                            rec[name]['open'] += 1
                            if len(examples[name]) < 3:
                                examples[name].append({'K': K, 'a': a, 'survivor_state': [[list(x), y] for x, y in st]})
            out[key] = {'lo': lo, 'hi': hi, 'variants': {k: dict(v) for k, v in rec.items()},
                        'examples': examples, 'budget_hits': dict(budget_hits), 'secs': round(time.time() - t0, 1)}
            json.dump(out, open(outpath, 'w'), indent=1)
            print(key, {k: (v['runs'], v.get('closed', 0)) for k, v in rec.items()}, 'secs %.0f' % (time.time() - t0), flush=True)
