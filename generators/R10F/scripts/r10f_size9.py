"""R10F run 14: size 9 (the 29 IP points left by the star-tree rows) and the T-list check at 11.

Part 1: the smalln_cf model at 9 (=F mode), the points above 5, the star-tree filter of r10f_ip911, then for each
remaining point the candidate path trees f - r - q (row r and top q of one cluster, adjacent in the type data;
assumes q is not adjacent to f) with |r| + |q| + a = 11, where a = 3-rows of OTHER clusters (a 3-row of another
cluster is adjacent only to f and two gap faces, so it misses r and q).
Part 2: value-5 routes of MrowRTable.lean against the keys smalln_cf allows at 11.
Usage: /usr/sbin/taskpolicy -c utility /usr/bin/python3 -I r10f_size9.py
"""
import os
import re
import sys
from fractions import Fraction as F

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import r10f_ip911 as Q  # noqa: E402
import types_parse as TP  # noqa: E402
import smalln_cf as SN  # noqa: E402


def type_faces():
    out = {}
    for d in TP.load_types():
        k = int(d["key"][2:])
        faces = d["faces"]
        rows = d["rows"]
        tops = [i for i in range(len(faces)) if i not in rows]
        def edges(fc):
            return {frozenset((fc[i], fc[(i + 1) % len(fc)])) for i in range(len(fc))}
        E = [edges(fc) for fc in faces]
        adj = {(i, j) for i in range(len(faces)) for j in range(len(faces)) if i != j and E[i] & E[j]}
        out[k] = {"faces": faces, "rows": rows, "tops": tops, "adj": adj, "len": [len(fc) for fc in faces]}
    return out


def part1():
    TF = type_faces()
    n = 9
    res = []
    for br in ("A", "B"):
        names, p, g, rows, info = Q.model(n, "F", br)
        p_of = dict(zip(names, p))
        pts = Q.enum(n, names, p, g, rows, F(n - 4))
        for (x, t) in pts:
            if Q.killed(n, x, info, p_of) is not None:
                continue
            kills = []
            for nm, k in x.items():
                hk = Q.NAME2HK[nm]
                T = TF[hk]
                t_other = sum(info[o]["t"] * kk for o, kk in x.items()) - info[nm]["t"]
                for ri in T["rows"]:
                    for qi in T["tops"]:
                        if (ri, qi) in T["adj"]:
                            a = 11 - T["len"][ri] - T["len"][qi]
                            if 0 <= a <= t_other:
                                kills.append("%s: row %d + top %d (+%d 3-rows)" % (nm, T["len"][ri], T["len"][qi], a))
            res.append((br, x, t, kills))
    print("size 9: points left after the star trees:", len(res))
    for (br, x, t, kills) in sorted(res, key=lambda z: -z[2]):
        print("  ", br, t, x, "| path-tree kills:", kills if kills else "NONE")
    left = [r for r in res if not r[3]]
    print("size 9: points with no path-tree kill:", len(left))


def part2():
    txt = open("/Users/janis.klaise/git/collatz/erdos64/lean/Erdos64/Planar/HK/S4/MrowRTable.lean").read()
    vals = {}
    for m in re.finditer(r'\((hk(\d\d))(\.mirror)?, (\d+), \[', txt):
        k = int(m.group(2))
        vals.setdefault(k, {}).setdefault(int(m.group(4)), set()).add(bool(m.group(3)))
    allowed = {Q.NAME2HK[v["name"]] for v in SN.types_for(11)}
    bad = []
    for k in range(1, 37):
        has5 = 5 in vals.get(k, {}) and vals[k][5] == {False, True}
        if (k in allowed) == has5:
            bad.append(k)
    print("size 11 T-list: allowed keys", sorted(allowed), "mismatches", bad)


if __name__ == "__main__":
    part1()
    part2()
