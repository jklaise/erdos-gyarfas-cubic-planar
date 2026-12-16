"""Witness generator for item 2.9 (pairs of outside faces meeting S, setup S666, base index 0).

Label model (same as the Lean generic lemma `contra_pair`):
  A-face positions p < nA carry S-labels aS[p]; p >= nA carry 12 + p.
  B-face positions q < nB carry S-labels bS[q]; q >= nB carry 20 + q.
  A shared edge at A-positions (k, k+1) and B-positions (m+1, m) (crossing), merged labels:
  B-position m gets the label of A-position wrapA(k); B-position wrapB(m) gets the label of A-position k.
  The disjoint case uses k = m = BIG (no merge).
  Edges: the 15 S-edges (edgesN), the A-ring and the B-ring.
  Domain: labels < 12, or A-inner labels, or B-inner labels that are not merged.
A witness is a cycle of length 4, 8 or 16 inside the domain (U7 = {4,8,16,32,64,128}; <= 20 vertices).
"""
import json, sys

EDGES_N = [(0,1),(1,2),(0,2),(0,3),(1,4),(2,5),(3,6),(6,7),(7,4),(4,8),(8,9),(9,5),(5,10),(10,11),(11,3)]
BIG = 99

TYPES = {
    'g0h0': dict(aS=[6,3,11], nA=3, bS=[7,6],  nB=2),
    'g0h1': dict(aS=[6,3,11], nA=3, bS=[9,8],  nB=2),
    'g0h2': dict(aS=[6,3,11], nA=3, bS=[11,10], nB=2),
    'h0h1': dict(aS=[7,6],    nA=2, bS=[9,8],  nB=2),
    'x1g0': dict(aS=[6,3,11], nA=3, bS=[],     nB=0),
    'x1h0': dict(aS=[7,6],    nA=2, bS=[],     nB=0),
}

def build(t, LA, LB, k, m):
    aS, nA, bS, nB = t['aS'], t['nA'], t['bS'], t['nB']
    def labA(p):
        return aS[p] if p < nA else 12 + p
    def wrapA(x):
        return 0 if x + 1 == LA else x + 1
    def wrapB(x):
        return 0 if x + 1 == LB else x + 1
    mw = wrapB(m)
    def labB(q):
        if q == m:
            return labA(wrapA(k))
        if q == mw:
            return labA(k)
        if q < nB:
            return bS[q]
        return 20 + q
    E = list(EDGES_N)
    for p in range(LA):
        E.append((labA(p), labA((p + 1) % LA)))
    for q in range(LB):
        E.append((labB(q), labB((q + 1) % LB)))
    def dom(l):
        if l < 12:
            return True
        if l < 20:
            return nA <= l - 12 < LA
        return nB <= l - 20 < LB and l - 20 != m and l - 20 != mw
    return E, dom

def find_cycle(E, dom, L):
    labels = set()
    for a, b in E:
        labels.add(a); labels.add(b)
    allowed = sorted(l for l in labels if dom(l))
    aset = set(allowed)
    adj = {l: set() for l in allowed}
    for a, b in E:
        if a in aset and b in aset and a != b:
            adj[a].add(b); adj[b].add(a)
    for s in allowed:
        path = [s]
        used = {s}
        def dfs():
            v = path[-1]
            if len(path) == L:
                return s in adj[v]
            for w in sorted(adj[v]):
                if w > s and w not in used:
                    used.add(w); path.append(w)
                    if dfs():
                        return True
                    path.pop(); used.discard(w)
            return False
        if dfs():
            return list(path)
    return None

def witness(t, LA, LB, k, m):
    E, dom = build(t, LA, LB, k, m)
    for L in (4, 8, 16):
        C = find_cycle(E, dom, L)
        if C is not None:
            return C
    return None

if __name__ == '__main__':
    rows = {}
    summary = []
    for name, t in TYPES.items():
        for LA in (5, 6):
            for LB in (5, 6):
                found, missing = [], []
                for k in range(LA):
                    for m in range(LB):
                        C = witness(t, LA, LB, k, m)
                        if C is None:
                            missing.append((k, m))
                        else:
                            found.append((k, m, C))
                C = witness(t, LA, LB, BIG, BIG)
                disj = C
                rows[(name, LA, LB)] = dict(found=found, missing=missing, disjoint=disj)
                summary.append(f"{name} ({LA},{LB}): edge rows {len(found)}/{LA*LB} found, "
                               f"missing {missing}; disjoint {'yes len %d' % len(disj) if disj else 'NONE'}")
    for line in summary:
        print(line)
    with open(sys.argv[1] if len(sys.argv) > 1 else '/dev/null', 'w') as fh:
        json.dump({f"{k[0]}|{k[1]}|{k[2]}": v for k, v in rows.items()}, fh)
