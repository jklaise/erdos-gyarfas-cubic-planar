"""R10F run 13: exact LP certificates for the size-11 IP with the star-tree rows (uW table of T54M).

Model: smalln_cf types_for(11) (T-list at d = 5), =P split (branch A: =P count <= 1; branch B: =P count >= 2 and
M-row <= alpha(11) - 12 = 4), cap (13). Values: T54M uW by key (t54m_table; key 1 at 3/2 for every single 3-face).
Star-tree rows at 11 (item22_one; leaves adjacent to f, pairwise non-adjacent), as a case split on t = # 3-rows:
  t = 0: -;  t = 1: s0 = 0 (a 6-row needs its own consecutive 3-row: 11+3+6 = 20);
  t = 2: s = 0, f0 = 0 (a 5-row needs a consecutive 3-row: 11+3+3+5 = 22);
  t = 3: s = 0, f01 = 0 (a 5-row needs two consecutive 3-rows);  t = 4: s = 0, no 5-row;  t >= 5: dead (11+15 = 26).
Target: sum g x <= 7 - 11/3 = 10/3.  If a leaf's LP exceeds the target: exact branch and bound (count nodes).
Usage: /usr/sbin/taskpolicy -c utility /usr/bin/python3 -I r10f_lp11.py
"""
import math
import os
import sys
from fractions import Fraction as F

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import r10f_ip911 as Q  # noqa: E402
from lp_exact import simplex  # noqa: E402

UW = [0, F(3, 2), F(17, 6), 1, F(10, 3), F(10, 3), 4, F(11, 3), F(9, 2), 5, F(35, 6), 2, F(8, 3), F(11, 3), F(29, 6),
      F(13, 3), F(17, 3), F(20, 3), F(13, 3), F(8, 3), F(23, 6), F(17, 6), 2, F(8, 3), F(9, 2), 2, 2, F(11, 3),
      F(19, 6), F(13, 3), F(23, 6), F(17, 3), F(17, 3), F(19, 6), F(13, 3), F(20, 3), 2]
N = 11
TARGET = F(7) - F(N, 3)


def leaf_rows(names, info, tcase):
    n = len(names)
    t = {i: info[names[i]]["t"] for i in range(n)}
    s = {i: len(info[names[i]]["sixes"]) for i in range(n)}
    s0 = {i: sum(1 for c in info[names[i]]["sixes"] if c == 0) for i in range(n)}
    f0 = {i: sum(1 for c in info[names[i]]["fives"] if c == 0) for i in range(n)}
    f01 = {i: sum(1 for c in info[names[i]]["fives"] if c <= 1) for i in range(n)}
    fall = {i: len(info[names[i]]["fives"]) for i in range(n)}
    rows = [("t<=%d" % tcase, t, tcase), ("t>=%d" % tcase, {i: -v for i, v in t.items()}, -tcase)]
    if tcase == 1:
        rows.append(("s0=0", s0, 0))
    if tcase == 2:
        rows += [("s=0", s, 0), ("f0=0", f0, 0)]
    if tcase == 3:
        rows += [("s=0", s, 0), ("f01=0", f01, 0)]
    if tcase == 4:
        rows += [("s=0", s, 0), ("f=0", fall, 0)]
    return rows


def lp(g, rows, n):
    A = [[F(c.get(i, 0)) for i in range(n)] for (_, c, _) in rows]
    b = [F(bb) for (_, _, bb) in rows]
    return simplex(list(g), A, b)


def bnb(g, rows, n, depth=0, stats=None):
    """Exact branch and bound against TARGET; returns (closed, nodes)."""
    if stats is None:
        stats = {"nodes": 0}
    stats["nodes"] += 1
    r = lp(g, rows, n)
    if r["status"] != "opt" or r["value"] <= TARGET:
        return True, stats
    xs = r["x"]
    frac = [j for j in range(n) if xs[j].denominator != 1]
    if not frac:
        return False, stats          # integer point above the target
    j = frac[0]
    lo = math.floor(xs[j])
    ok1, _ = bnb(g, rows + [("x%d<=%d" % (j, lo), {j: 1}, lo)], n, depth + 1, stats)
    ok2, _ = bnb(g, rows + [("x%d>=%d" % (j, lo + 1), {j: -1}, -(lo + 1))], n, depth + 1, stats)
    return ok1 and ok2, stats


def main():
    for br in ("A", "B"):
        names, p, g0, rows, info = Q.model(N, "P", br)
        n = len(names)
        g = [F(UW[Q.NAME2HK[names[i]]]) - F(p[i], 3) for i in range(n)]
        for tcase in (0, 1, 2, 3, 4):
            rr = rows + leaf_rows(names, info, tcase)
            r = lp(g, rr, n)
            if r["status"] != "opt":
                print("branch", br, "t=%d" % tcase, "LP", r["status"], flush=True)
                continue
            val = r["value"]
            if val <= TARGET:
                ys = {rr[i][0]: str(y) for i, y in enumerate(r["y"]) if y != 0}
                print("branch", br, "t=%d" % tcase, "LP max", val, "<= 10/3 dual", ys, flush=True)
            else:
                xs = {names[j]: str(x) for j, x in enumerate(r["x"]) if x != 0}
                ok, st = bnb(g, rr, n)
                print("branch", br, "t=%d" % tcase, "LP max", val, "> 10/3 at", xs, "B&B closed" if ok else
                      "B&B FOUND INTEGER POINT", "nodes", st["nodes"], flush=True)
    # t >= 5: dead by the five-3-face star (11 + 15 = 26 = 2*5 + 16)


if __name__ == "__main__":
    main()
