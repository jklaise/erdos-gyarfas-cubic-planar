import sys, time, json, collections
sys.path.insert(0, '/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/S3T')
import s3t_gen as g

def consecutive(lab, x, y):
    n = len(lab)
    for i in range(n):
        if (lab[i] == x and lab[(i + 1) % n] == y) or (lab[i] == y and lab[(i + 1) % n] == x):
            return True
    return False

def f_edge_match(P, labs_i, labs_j):
    for k in range(P.L):
        if consecutive(labs_i, k, (k + 1) % P.L) and consecutive(labs_j, k, (k + 1) % P.L):
            return k
    return None

def same_check(P, st):
    labs = {fi: g.lab_face(P, st, fi) for fi in range(1, len(P.faces))}
    c1 = [fi for fi in labs if P.faces[fi][0] == 1]
    c2 = [fi for fi in labs if P.faces[fi][0] == 2]
    ok1 = all(any(f_edge_match(P, labs[i], labs[j]) is not None for j in c2) for i in c1)
    ok2 = all(any(f_edge_match(P, labs[j], labs[i]) is not None for i in c1) for j in c2)
    return ok1 and ok2

def find_t1(P, st):
    adj = collections.defaultdict(set)
    for i in range(len(P.faces)):
        lab = g.lab_face(P, st, i)
        n = len(lab)
        for k in range(n):
            x, y = lab[k], lab[(k + 1) % n]
            if x is not None and y is not None and x != y:
                adj[x].add(y); adj[y].add(x)
    verts = sorted(adj)
    for length in (4, 8):
        if len(verts) < length:
            continue
        for s0 in verts:
            stack = [(s0, [s0])]
            while stack:
                v, path = stack.pop()
                if len(path) == length:
                    if s0 in adj[v]:
                        return ('t1', length)
                    continue
                for w in adj[v]:
                    if w in path or w < s0:
                        continue
                    stack.append((w, path + [w]))
    return None

def gen3(P, st, depth, stats, tools):
    stats['nodes'] += 1
    if depth >= len(P.order):
        if 'SAME' in tools and same_check(P, st):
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
        if leaf is None and 'T1' in tools:
            w = find_t1(P, st2)
            if w is not None: leaf = ('t1', w)
        if leaf is not None:
            kids.append(leaf); stats[leaf[0]] += 1
        else:
            sub = gen3(P, st2, depth + 1, stats, tools)
            if sub is None:
                stats['survivor'] += 1
                return None
            kids.append(sub)
    return ('node', kids)

def tree_leaves(t):
    if t[0] == 'node':
        return collections.Counter({k: v for k, v in sum((tree_leaves(c) for c in t[1]), collections.Counter()).items()})
    return collections.Counter({t[0]: 1})

if __name__ == '__main__':
    outpath = sys.argv[1]
    pairs = [tuple(map(int, p.split(','))) for p in sys.argv[2:]]
    T = g.read_types()
    variants = {'base': {'M2', 'T3', 'L13'}, 'T1': {'M2', 'T3', 'L13', 'T1'},
                'SAME': {'M2', 'T3', 'L13', 'SAME'}, 'T1SAME': {'M2', 'T3', 'L13', 'T1', 'SAME'}}
    out = {}
    for (k1, k2) in pairs:
        n1, m1 = T[k1]['n'], len(T[k1]['path']); n2, m2 = T[k2]['n'], len(T[k2]['path'])
        lo, hi = max(m1, m2), 3 * (n1 + n2)
        rec = {v: collections.Counter() for v in variants}
        t0 = time.time()
        for K in range(lo, hi + 1):
            alist = sorted({a % K for a in range(-(m2 - 1), m1)})
            for a in alist:
                for name, tools in variants.items():
                    P = g.LPair(T[k1], T[k2], K, a)
                    st = g.init_state(P)
                    stats = collections.Counter()
                    tree = gen3(P, st, 0, stats, tools)
                    rec[name]['runs'] += 1
                    if tree is not None:
                        rec[name]['closed'] += 1
                        lv = tree_leaves(tree)
                        rec[name]['closed_leaves'] += sum(lv.values())
                        for kk, vv in lv.items():
                            rec[name]['closed_leaves_' + kk] += vv
                    else:
                        rec[name]['open'] += 1
        out['%d,%d' % (k1, k2)] = {'lo': lo, 'hi': hi, 'nn_only': True,
                                  'variants': {k: dict(v) for k, v in rec.items()},
                                  'secs': round(time.time() - t0, 1)}
        json.dump(out, open(outpath, 'w'), indent=1)
        print((k1, k2), {k: (v['runs'], v.get('closed', 0)) for k, v in rec.items()}, 'secs %.0f' % (time.time() - t0), flush=True)
