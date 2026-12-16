"""RP27 class route tables (Step 3): for the class states of one survivor pair at one length (from rp27_cgen.py runs),
the route patterns of Top/RP27ClsRoute.lean: pattern = (o, ids, rows), ids = the pairs (v, w) with a common label
>= n in a class state, rows = (w1, w2, Q1, Q2) for every t <= M = keyMW k1 + keyMW k2.
Routes: a Python mirror of ClusterType.routeOK (HK/S4/MrowRoute.lean: consecOB, adjB, chainB, safe0B, safe1B,
safe2B, safeB) on the oriented types of R3P's Pair data (em.mkP; the same vertex numbering as Lean's pairOf of
tdxT1 k1 o, tdxT2 k2 o), all routes enumerated by DFS. Sanity check: the mirror accepts the text routes of
HK/S4/MrowKeyTab.lean (rtabK) for the keys of the pair.
Usage: rp27_routes.py RUNS.pkl K1 K2 N OUT.json"""
import sys, os, json, pickle, re, itertools
R3G = '/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/R3P/scripts/r3p_gen.py'
_ARGV_RP = list(sys.argv)
sys.argv = ['x']
exec(open(R3G).read().rsplit("if __name__ == '__main__':", 1)[0])
sys.argv = _ARGV_RP

KEYMW = {2: 3, 5: 4, 8: 4, 28: 8, 30: 7}


class RT:
    """Mirror of the Lean route check for one oriented type (faces, path, number of vertices)."""

    def __init__(self, faces, path, nv):
        self.F, self.path, self.n = [list(f) for f in faces], list(path), nv

    def consec(self, m, a, b):
        f = self.F[m]
        L = len(f)
        return any((f[j] == a and f[(j + 1) % L] == b) or (f[j] == b and f[(j + 1) % L] == a) for j in range(L))

    def adj(self, a, b):
        return any(self.consec(m, a, b) for m in range(len(self.F)))

    def safe0(self, v):
        if v in self.path:
            return False
        return any(v in self.F[m] and any(self.consec(m, self.path[k], self.path[k + 1])
                                          for k in range(len(self.path) - 1)) for m in range(len(self.F)))

    def safe1(self, v):
        return sum(1 for f in self.F if v in f) >= 3

    def base(self, v):
        return self.safe0(v) or self.safe1(v)

    def safe2(self, v):
        for f in self.F:
            if v not in f:
                continue
            L = len(f)
            if all((f[j] != v or self.base(f[(j + 1) % L])) and (f[(j + 1) % L] != v or self.base(f[j]))
                   for j in range(L)):
                return True
        return False

    def safe(self, v):
        return v in self.path or self.base(v) or self.safe2(v)

    def ok(self, Q):
        return (len(Q) >= 2 and len(set(Q)) == len(Q) and all(0 <= x < self.n for x in Q) and Q[0] == self.path[0]
                and Q[-1] == self.path[-1] and all(self.adj(Q[i], Q[i + 1]) for i in range(len(Q) - 1))
                and all(self.safe(x) for x in Q))

    def all_routes(self):
        """All routes Q with value w = |Q| - |P| > 0: {w: [Q, ...]} (DFS over safe vertices)."""
        S = [v for v in range(self.n) if self.safe(v)]
        nb = {v: [u for u in S if u != v and self.adj(v, u)] for v in S}
        out = {}
        s, t = self.path[0], self.path[-1]

        def dfs(path):
            v = path[-1]
            if v == t:
                w = len(path) - len(self.path)
                if w > 0:
                    out.setdefault(w, []).append(list(path))
                return
            for u in nb[v]:
                if u not in path:
                    path.append(u)
                    dfs(path)
                    path.pop()
        if s in nb:
            dfs([s])
        return out


def rtabK_routes(k):
    """The text routes ((mirror, w), Q) of key k from MrowKeyTab.lean."""
    txt = open('/Users/janis.klaise/git/collatz/erdos64/lean/Erdos64/Planar/HK/S4/MrowKeyTab.lean').read()
    m = re.search(r'def rtabK%02d : List \(\(Bool × ℕ\) × List ℕ\) := \[(.*)\]\n' % k, txt)
    if not m:
        return []
    return [((b == 'true', int(w)), [int(x) for x in q.split(', ')])
            for b, w, q in re.findall(r'\(\((true|false), (\d+)\), \[([0-9, ]*)\]\)', m.group(1))]


def main():
    pkl, k1, k2, n, outp = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), sys.argv[5]
    runs = pickle.load(open(pkl, 'rb'))
    m1, m2 = len(em.T[k1]['path']), len(em.T[k2]['path'])
    M = KEYMW[k1] + KEYMW[k2]
    # oriented types per o, from the Pair data of the runs' placement (any a)
    types = {}
    for o in range(4):
        P = em.mkP(k1, k2, OO[o], n, m1)
        types[o] = (RT(P.faces1, P.path1, P.n1), RT(P.faces2, P.path2, P.n2))
    # sanity: the text routes of the keys pass the mirror on some orientation
    sanity = {}
    for k, side in ((k1, 0), (k2, 1)):
        rs = rtabK_routes(k)
        okc = 0
        for (mir, w), Q in rs:
            if any(types[o][side].ok(Q) and len(Q) - len(types[o][side].path) == w for o in range(4)):
                okc += 1
        sanity[str(k)] = [okc, len(rs)]
    routes = {o: (types[o][0].all_routes(), types[o][1].all_routes()) for o in range(4)}
    # classes and patterns
    cl = []
    for r in runs:
        for st in r['opens']:
            cl.append((r['o'], r['a'], st))
    pats = {}
    for o, a, st in cl:
        lab1 = {sv[1]: l for sv, l in st if sv[0] == 1}
        lab2 = {sv[1]: l for sv, l in st if sv[0] == 2}
        ids = sorted((v, w) for v, l in lab1.items() for w, l2 in lab2.items() if l == l2 and l >= n)
        pats.setdefault((o, tuple(ids)), 0)
        pats[(o, tuple(ids))] += 1
    out_pats, fails = [], []
    for (o, ids), cnt in sorted(pats.items()):
        R1, R2 = routes[o]
        idset = set(ids)
        rows = []
        for t in range(M + 1):
            row = None
            if t == 0:
                row = (0, 0, [], [])
            if row is None and t in R1:
                row = (t, 0, R1[t][0], [])
            if row is None and t in R2:
                row = (0, t, [], R2[t][0])
            if row is None:
                for w1 in sorted(R1):
                    w2 = t - w1
                    if w2 <= 0 or w2 not in R2:
                        continue
                    for Q1 in R1[w1]:
                        s1 = set(Q1)
                        for Q2 in R2[w2]:
                            if not any(v in s1 and w in Q2 for v, w in idset):
                                row = (w1, w2, Q1, Q2)
                                break
                        if row:
                            break
                    if row:
                        break
            if row is None:
                fails.append({'o': o, 'ids': ids, 't': t})
            else:
                rows.append(row)
        out_pats.append({'o': o, 'ids': [list(x) for x in ids], 'classes': cnt, 'rows': [list(r) for r in rows]})
    res = {'pair': [k1, k2], 'n': n, 'M': M, 'classes': len(cl), 'patterns': len(out_pats), 'fails': fails,
           'sanity_rtabK': sanity, 'route_values': {o: [sorted(routes[o][0]), sorted(routes[o][1])] for o in range(4)},
           'pats': out_pats}
    json.dump(res, open(outp, 'w'))
    print(json.dumps({k: v for k, v in res.items() if k != 'pats'}))


main()
