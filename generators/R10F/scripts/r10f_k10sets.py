"""R10F Step 10 (run 85): 2^m-cycles from sets of faces (f optional) for the key-10 window at |f| = 17.

Window: f (17) and its neighbours x0, A(6), T1(3), C(6), F(5), T2(3), xk in this order around f
(key 10 = S63653; x0 = face before the 6-row A, xk = face beyond the end 3-row T2).
Known adjacency K: f with every window face; consecutive window faces; A-C (apex edge of T1); F-xk (apex edge of T2).
T1's neighbours are exactly f, A, C and T2's exactly f, F, xk (K3, S17R2 L2), so every other pair with T1 or T2 is
non-adjacent. The other pairs (x0-C, x0-F, x0-xk, A-F, A-xk, C-xk) are unknown: a set S with both faces needs them
non-adjacent: SAFE if |a| + |b| - 2 is a power of 2 (pair rule), else POCKET (a pocket lemma, OPEN).
S bounds a disc if S is K-connected and has no hole. With the unknown pairs non-adjacent, the only non-facial cycles
of K are f-A-C (around T1) and f-F-xk (around T2), so: T1 is a hole iff f, A, C in S and T1 not in S; T2 is a hole
iff f, F, xk in S and T2 not in S. Boundary length = sum |S| - 2 #(K-pairs in S) (3-connected: two adjacent faces
share exactly one edge). A kill is a length in {4, 8, 16, 32, 64, 128}.
Generic x0 (or xk): sets that do not contain x0 (or xk), so the kill holds for every size of that face.
Usage: /usr/sbin/taskpolicy -c utility /usr/bin/python3 -I -B r10f_k10sets.py
"""
import itertools
import os
import sys
from fractions import Fraction as Fr

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from r10f_k10cfg import value, allowed  # noqa: E402

NAMES = ["f", "x0", "A", "T1", "C", "F", "T2", "xk"]
ORDER = ["x0", "A", "T1", "C", "F", "T2", "xk"]
K = set(frozenset(("f", n)) for n in ORDER)
K |= set(frozenset(p) for p in zip(ORDER, ORDER[1:]))
K |= {frozenset(("A", "C")), frozenset(("F", "xk"))}
TRI = {"T1", "T2"}
POW2 = {4, 8, 16, 32, 64, 128}


def connected(S):
    seen = {S[0]}
    stack = [S[0]]
    while stack:
        u = stack.pop()
        for v in S:
            if v not in seen and frozenset((u, v)) in K:
                seen.add(v)
                stack.append(v)
    return len(seen) == len(S)


def kills(x0, xk):
    """All disc sets S with a 2^m boundary; x0 or xk = None means generic (S avoids that face)."""
    sizes = {"f": 17, "x0": x0, "A": 6, "T1": 3, "C": 6, "F": 5, "T2": 3, "xk": xk}
    names = [n for n in NAMES if sizes[n] is not None]
    out = []
    for k in range(1, len(names) + 1):
        for S in itertools.combinations(names, k):
            Ss = set(S)
            if not connected(S):
                continue
            if {"f", "A", "C"} <= Ss and "T1" not in Ss:
                continue
            if {"f", "F", "xk"} <= Ss and "T2" not in Ss:
                continue
            npairs = 0
            pockets = []
            for a, b in itertools.combinations(S, 2):
                if frozenset((a, b)) in K:
                    npairs += 1
                elif a in TRI or b in TRI:
                    continue
                elif (sizes[a] + sizes[b] - 2) in POW2:
                    continue
                else:
                    pockets.append(a + "-" + b)
            L = sum(sizes[n] for n in S) - 2 * npairs
            if L in POW2:
                out.append(("POCKET" if pockets else "SAFE", "{" + ",".join(S) + "}", L, pockets))
    return out


def best(ks):
    safe = [k for k in ks if k[0] == "SAFE"]
    if safe:
        return min(safe, key=lambda k: (k[2], len(k[1])))
    if ks:
        return min(ks, key=lambda k: (len(k[3]), k[2]))
    return None


def cls(b):
    return "NONE" if b is None else b[0]


def main():
    print("1. xk for generic x0 (S avoids x0), xk = 3..64:")
    rows = {}
    for xk in range(3, 65):
        b = best(kills(None, xk))
        rows.setdefault(cls(b), []).append(xk)
        if xk <= 24:
            print("   xk = %2d: %s" % (xk, "NONE" if b is None else "%s %s = %d %s" % b))
    for c in ("SAFE", "POCKET", "NONE"):
        print("   %s: %s" % (c, rows.get(c, [])))
    print("2. x0 for generic xk (S avoids xk), x0 = 3..64:")
    rows = {}
    for x0 in range(3, 65):
        b = best(kills(x0, None))
        rows.setdefault(cls(b), []).append(x0)
    for c in ("SAFE", "POCKET", "NONE"):
        print("   %s: %s" % (c, rows.get(c, [])))
    print("3. flank pairs (x0, xk) in 3..40, allowed by the key (x0 not 3, 5; xk not 5, 6):")
    grid = {}
    for x0 in range(3, 41):
        for xk in range(3, 41):
            if allowed(x0, xk):
                grid[(x0, xk)] = (value(x0, xk), best(kills(x0, xk)))
    for v in sorted({g[0] for g in grid.values()}):
        sel = [k for k, g in grid.items() if g[0] == v]
        cnt = {c: sum(1 for k in sel if cls(grid[k][1]) == c) for c in ("SAFE", "POCKET", "NONE")}
        print("   value %s: %d pairs; SAFE kill %d, POCKET only %d, no kill %d"
              % (v, len(sel), cnt["SAFE"], cnt["POCKET"], cnt["NONE"]))
    alive_safe = [k for k, g in grid.items() if cls(g[1]) != "SAFE"]
    alive_pocket = [k for k, g in grid.items() if cls(g[1]) == "NONE"]
    print("   max value over pairs that no SAFE set kills:", max(grid[k][0] for k in alive_safe))
    print("   max value over pairs that no set kills (with the pocket facts):", max(grid[k][0] for k in alive_pocket))
    print("   xk values of the pairs that no set kills:", sorted({k[1] for k in alive_pocket}))
    print("   smallest no-kill pairs at >= 16/3:",
          sorted([k for k in alive_pocket if grid[k][0] >= Fr(16, 3)], key=lambda k: (k[0] + k[1], k))[:15])
    print("4. xk = 9 (the Lean-only 17/3 case): kill sets for generic x0:")
    for k in kills(None, 9):
        print("   ", k)
    print("5. xk = 10, 11, 12 for generic x0: kill sets:")
    for xk in (10, 11, 12):
        print("   xk = %d:" % xk, kills(None, xk))


if __name__ == "__main__":
    main()
