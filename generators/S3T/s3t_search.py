"""Track S3T prototype: decision tree over vertex identities for a pair of cluster types.

Setting. Face f has labels f_0..f_{L-1} (cyclic). Cluster 1 has type t1 with path P1 placed at
f_0..f_{m1-1} (forward). Cluster 2 has type t2 with path P2 placed at f_a..f_{a+m2-1} (forward, mod
L). Every non-path vertex of either cluster is branched in BFS order. Its label is an f-label, a
label already given to a vertex of the other cluster (identification), or a fresh label.
Vertices of one cluster never share a label.

Refutation tools at a node (each is sound for the real graph; see the report):
  T3    a label with four distinct union neighbours (cubic graph);
  M2    an edge consecutive in three pairwise distinct faces;
  L13   two distinct faces with two common labels that are not consecutive in one of them;
  T1    a cycle of length in U7 in the union graph (cycB);
  FE    a cluster-1 face and a cluster-2 face through one f-edge of different lengths;
  MAX   at a complete node: every cluster-1 face equals a cluster-2 face through an f-edge, and a
        cluster-2 face differs from all cluster-1 faces (cluster 1 is not maximal).
A complete node with no refutation is SAME (equal face sets) or SURVIVOR.
"""
import sys, collections, itertools, time

U7 = {4, 8, 16, 32, 64, 128}
FRESH0 = 1000


def bfs_order(t):
    """Non-path vertices of a type in BFS order from the path."""
    adj = collections.defaultdict(set)
    for F in t['faces']:
        for i in range(len(F)):
            x, y = F[i], F[(i + 1) % len(F)]
            adj[x].add(y)
            adj[y].add(x)
    seen = list(t['path'])
    q = collections.deque(t['path'])
    while q:
        x = q.popleft()
        for y in sorted(adj[x]):
            if y not in seen:
                seen.append(y)
                q.append(y)
    return [v for v in seen if v not in t['path']]


class Pair:
    def __init__(self, t1, t2, L, a):
        self.L = L
        self.a = a % L
        self.t = {1: t1, 2: t2}
        self.m = {1: len(t1['path']), 2: len(t2['path'])}
        assert self.m[1] <= L and self.m[2] <= L
        # face 0 is f (cycle of f-labels); then the faces of cluster 1; then of cluster 2
        self.kind = ['f'] + ['c1'] * len(t1['faces']) + ['c2'] * len(t2['faces'])
        self.cyc = [list(range(L))] + [list(F) for F in t1['faces']] + [list(F) for F in t2['faces']]
        self.order = [(1, v) for v in bfs_order(t1)] + [(2, v) for v in bfs_order(t2)]


def labelled_face(P, state, fi):
    """Labels of face fi; None for an undecided vertex."""
    if fi == 0:
        return list(range(P.L))
    side = 1 if P.kind[fi] == 'c1' else 2
    return [state.get((side, v)) for v in P.cyc[fi]]


def consecutive(lab, x, y):
    n = len(lab)
    for i in range(n):
        if (lab[i] == x and lab[(i + 1) % n] == y) or (lab[i] == y and lab[(i + 1) % n] == x):
            return True
    return False


def complete(lab):
    return all(x is not None for x in lab)


def distinct_faces(P, state, i, j):
    """True when faces i and j are known to be different real faces."""
    if i == j:
        return False
    ki, kj = P.kind[i], P.kind[j]
    if ki == 'f' or kj == 'f' or ki == kj:
        return True
    li, lj = labelled_face(P, state, i), labelled_face(P, state, j)
    if not complete(li) or not complete(lj):
        return False
    return set(li) != set(lj)


def union_edges(P, state):
    E = set()
    for fi in range(len(P.cyc)):
        lab = labelled_face(P, state, fi)
        n = len(lab)
        for k in range(n):
            x, y = lab[k], lab[(k + 1) % n]
            if x is not None and y is not None and x != y:
                E.add(frozenset((x, y)))
    return E


def check_T3(P, state):
    nb = collections.defaultdict(set)
    for e in union_edges(P, state):
        x, y = tuple(e)
        nb[x].add(y)
        nb[y].add(x)
    for x in sorted(nb):
        if len(nb[x]) >= 4:
            return ('T3', {'vertex': x, 'nbrs': sorted(nb[x])[:4]})
    return None


def check_M2(P, state):
    edge_faces = collections.defaultdict(list)
    for fi in range(len(P.cyc)):
        lab = labelled_face(P, state, fi)
        n = len(lab)
        for k in range(n):
            x, y = lab[k], lab[(k + 1) % n]
            if x is not None and y is not None:
                edge_faces[frozenset((x, y))].append(fi)
    for e, fs in sorted(edge_faces.items(), key=lambda kv: sorted(kv[0])):
        fs = sorted(set(fs))
        if len(fs) >= 3:
            for i, j, k in itertools.combinations(fs, 3):
                if distinct_faces(P, state, i, j) and distinct_faces(P, state, i, k) and distinct_faces(P, state, j, k):
                    return ('M2', {'edge': sorted(e), 'faces': [i, j, k]})
    return None


def check_L13(P, state):
    nf = len(P.cyc)
    labs = [labelled_face(P, state, fi) for fi in range(nf)]
    for i in range(nf):
        for j in range(i + 1, nf):
            if not distinct_faces(P, state, i, j):
                continue
            common = [x for x in labs[i] if x is not None and x in labs[j]]
            for x, y in itertools.combinations(common, 2):
                if not (consecutive(labs[i], x, y) and consecutive(labs[j], x, y)):
                    return ('L13', {'faces': [i, j], 'pair': [x, y]})
    return None


def check_T1(P, state):
    adj = collections.defaultdict(set)
    for e in union_edges(P, state):
        x, y = tuple(e)
        adj[x].add(y)
        adj[y].add(x)
    verts = sorted(adj)
    for length in (4, 8):
        if len(verts) < length:
            continue
        for s in verts:
            stack = [(s, [s])]
            while stack:
                v, path = stack.pop()
                if len(path) == length:
                    if s in adj[v]:
                        return ('T1', {'cycle': path, 'length': length})
                    continue
                for w in adj[v]:
                    if w in path or w < s:
                        continue
                    stack.append((w, path + [w]))
    return None


def check_FE(P, state):
    """A cluster-1 face and a cluster-2 face through one f-edge, of different lengths."""
    c1 = [fi for fi in range(1, len(P.cyc)) if P.kind[fi] == 'c1']
    c2 = [fi for fi in range(1, len(P.cyc)) if P.kind[fi] == 'c2']
    for i in c1:
        li = labelled_face(P, state, i)
        for j in c2:
            lj = labelled_face(P, state, j)
            if len(li) == len(lj):
                continue
            for k in range(P.L):
                if consecutive(li, k, (k + 1) % P.L) and consecutive(lj, k, (k + 1) % P.L):
                    return ('FE', {'faces': [i, j], 'fedge': k})
    return None


def f_edge_match(P, labs_i, labs_j):
    for k in range(P.L):
        if consecutive(labs_i, k, (k + 1) % P.L) and consecutive(labs_j, k, (k + 1) % P.L):
            return k
    return None


def check_MAX(P, state):
    """Cluster 1 not maximal. Needs every cluster-1 face matched to a cluster-2 face through an f-edge,
    and a cluster-2 face distinct from all cluster-1 faces."""
    labs = {fi: labelled_face(P, state, fi) for fi in range(1, len(P.cyc))}
    if not all(complete(labs[fi]) for fi in labs):
        return None
    c1 = [fi for fi in labs if P.kind[fi] == 'c1']
    c2 = [fi for fi in labs if P.kind[fi] == 'c2']
    matched = {}
    for i in c1:
        for j in c2:
            k = f_edge_match(P, labs[i], labs[j])
            if k is not None:
                matched[i] = (j, k)
                break
        if i not in matched:
            return None
    extra = [j for j in c2 if all(distinct_faces(P, state, j, i) for i in c1)]
    if extra:
        return ('MAX', {'matches': [[i, matched[i][0], matched[i][1]] for i in c1], 'extra': extra[0]})
    return None


def check_SAME(P, state):
    """Equal face sets: every face of each cluster matched to a face of the other through an f-edge."""
    labs = {fi: labelled_face(P, state, fi) for fi in range(1, len(P.cyc))}
    c1 = [fi for fi in labs if P.kind[fi] == 'c1']
    c2 = [fi for fi in labs if P.kind[fi] == 'c2']
    ok1 = all(any(f_edge_match(P, labs[i], labs[j]) is not None for j in c2) for i in c1)
    ok2 = all(any(f_edge_match(P, labs[j], labs[i]) is not None for i in c1) for j in c2)
    return ok1 and ok2


def refute(P, state, final):
    for fn in (check_T3, check_M2, check_L13, check_T1, check_FE):
        r = fn(P, state)
        if r is not None:
            return r
    if final:
        r = check_MAX(P, state)
        if r is not None:
            return r
    return None


def search(P, state, stats, depth, fresh):
    """Depth-first search over the decisions. Returns the next fresh counter (unchanged here)."""
    stats['nodes'] += 1
    stats['maxdepth'] = max(stats['maxdepth'], depth)
    if depth == len(P.order):
        r = refute(P, state, True)
        if r is not None:
            stats['leaves'][r[0]] += 1
            stats['samples'].setdefault(r[0], (dict(state), r[1]))
        elif check_SAME(P, state):
            stats['leaves']['SAME'] += 1
            stats['samples'].setdefault('SAME', (dict(state), None))
        else:
            stats['leaves']['SURVIVOR'] += 1
            stats['samples'].setdefault('SURVIVOR', (dict(state), None))
        return fresh
    side, v = P.order[depth]
    if side == 1:
        used = {lab for (s, _), lab in state.items() if s == 1}
        cand = [j for j in range(P.L) if j not in used]
    else:
        used = {lab for (s, _), lab in state.items() if s == 2}
        pool = list(range(P.L)) + sorted({lab for (s, _), lab in state.items() if s == 1})
        cand = [x for x in dict.fromkeys(pool) if x not in used]
    options = cand + ['fresh']
    for opt in options:
        if opt == 'fresh':
            lab = FRESH0 + fresh
            nxt = fresh + 1
        else:
            lab = opt
            nxt = fresh
        state[(side, v)] = lab
        r = refute(P, state, False)
        if r is not None:
            stats['leaves'][r[0]] += 1
            stats['samples'].setdefault(r[0], (dict(state), r[1]))
        else:
            nxt = search(P, state, stats, depth + 1, nxt)
        del state[(side, v)]
        fresh = max(fresh, nxt)
    return fresh


def run(t1, t2, L, a):
    P = Pair(t1, t2, L, a)
    stats = {'nodes': 0, 'maxdepth': 0, 'leaves': collections.Counter(), 'samples': {}}
    state = {}
    for i, v in enumerate(t1['path']):
        state[(1, v)] = i
    for i, v in enumerate(t2['path']):
        state[(2, v)] = (P.a + i) % L
    t0 = time.time()
    search(P, state, stats, 0, 0)
    stats['time'] = round(time.time() - t0, 3)
    return stats
