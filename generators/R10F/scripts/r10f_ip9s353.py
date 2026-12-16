"""R10F run 71: the size-9 count check with S353 (key 4) at 8/3 (the value the existing local driver reaches) instead
of 7/3. Uses r10f_enum9gen's data (cap, star rows) with (a) the 26 built kill pairs, (b) all 37 pairs KILLED at 9;
prints the count vectors above 2 that stay, and the pairs they contain.
Usage: /usr/sbin/taskpolicy -c utility /usr/bin/python3 -I r10f_ip9s353.py
"""
import sys
from fractions import Fraction as F

sys.path.insert(0, "/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/R10F/scripts")
import r10f_enum9gen as E  # noqa: E402
import r10f_ip9 as IP  # noqa: E402

G3 = dict(E.G3)
G3[4] = 4                      # 3 * 8/3 - 4
vs = E.vectors()


def kills_ok(a, pairs):
    for (x, y) in pairs:
        if x == y:
            if a.get(x, 0) > 1:
                return False
        elif a.get(x, 0) > 0 and a.get(y, 0) > 0:
            return False
    return True


for name, pairs in (("26 built pairs", E.PAIRS), ("37 pairs", IP.KILLS)):
    left = [a for a in vs if kills_ok(a, pairs) and E.star_ok(a) and E.lin(G3, a) > 6]
    print(name, ": vectors above 2 with S353 = 8/3:", len(left))
    for a in left:
        ks = sorted(k for k, v in a.items() if v)
        prs = sorted(set((x, y) for x in ks for y in ks if x < y) | set((x, x) for x in ks if a[x] >= 2))
        print("   ", {k: v for k, v in a.items() if v}, "sum g", F(E.lin(G3, a), 3), "pairs", prs)
