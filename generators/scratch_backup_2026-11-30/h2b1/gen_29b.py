"""Item 2.9 tables: consistent crossings (consB) and witnesses; emits Lean table text."""
import sys
sys.path.insert(0, '.')
from gen_29 import TYPES, build, find_cycle, BIG

def wrapN(L, x):
    return 0 if x + 1 == L else x + 1

def consB(t, LA, LB, k, m):
    aS, nA, bS, nB = t['aS'], t['nA'], t['bS'], t['nB']
    def g(l, i, d=0):
        return l[i] if i < len(l) else d
    def pairOK(p, q):
        pa, qb = p < nA, q < nB
        if pa != qb:
            return False
        return (not pa) or g(aS, p) == g(bS, q)
    if not pairOK(wrapN(LA, k), m):
        return False
    if not pairOK(k, wrapN(LB, m)):
        return False
    for p in range(nA):
        for q in range(nB):
            if g(aS, p) == g(bS, q):
                if not ((p == k and q == wrapN(LB, m)) or (p == wrapN(LA, k) and q == m)):
                    return False
    return True

def witness(t, LA, LB, k, m):
    E, dom = build(t, LA, LB, k, m)
    for L in (4, 8, 16):
        C = find_cycle(E, dom, L)
        if C is not None:
            return C
    return None

out = {}
problems = []
for name, t in TYPES.items():
    for LA in (5, 6):
        for LB in (5, 6):
            rows = []
            for k in range(LA):
                for m in range(LB):
                    if consB(t, LA, LB, k, m):
                        C = witness(t, LA, LB, k, m)
                        if C is None:
                            problems.append((name, LA, LB, k, m))
                        else:
                            rows.append((LA, LB, k, m, C))
            C = witness(t, LA, LB, BIG, BIG)
            dis = (LA, LB, BIG, BIG, C) if C is not None else None
            out[(name, LA, LB)] = (rows, dis)
            print(f"{name} ({LA},{LB}): consistent rows {len(rows)}, disjoint {'len %d' % len(dis[4]) if dis else 'none'}")
print("consistent crossings without witness:", problems)
with open('tables29.json', 'w') as fh:
    import json
    json.dump({f"{k[0]}|{k[1]}|{k[2]}": v for k, v in out.items()}, fh)
