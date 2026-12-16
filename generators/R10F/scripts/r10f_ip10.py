"""R10F: the size-10 integer program (smalln_cf model of PK17/CA) with extra rows, at a chosen threshold.

Read only: ip/smalln_cf.py (types_for, the T-list at d = 16 - n), R10D/types_parse.py (row sizes of the 36 types).
Model per branch (=F mode as PK17; =P mode as a sensitivity):
  (13) sum p x <= 10;  A: sum_{=mode} x <= 1;  B: sum_{=mode} x >= 2 and sum_{=mode} M x <= 5.
  S35_a removed (DP9 HA: the 9-face next to the 3-face of a (3,5) cluster makes a (10,3,9)-vertex, 2.3(6)).
Extra rows (toggles):
  ITEM1: sum over types of (number of 5-rows) x <= 1   (two 5-faces on a 10-face: item22_one, 10+5+5 = 2*2+16).
  S3C:   x(S3_c) <= sum_X n3(X) x_X + 2 (10 - sum p x)   (n3 = number of path ends whose end row is not a 3-face;
         a 10-face g on f with 3-faces on both sides along f closes the 16-cycle f+g+T+T').
total = 10/3 + sum (u - p/3) x.  A point is listed when total > theta.
Usage: /usr/sbin/taskpolicy -c utility /usr/bin/python3 -I r10f_ip10.py
"""
import itertools
import json
import os
import sys
from fractions import Fraction as F

IPDIR = "/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/ip"
R10D = "/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/R10D"
sys.path.insert(0, IPDIR)
sys.path.insert(0, R10D)
import smalln_cf as SN  # noqa: E402
import types_parse as TP  # noqa: E402

N = 10

# name -> TypeData key (hkNN), from the parse of TypeData.lean (R10D types_parse) and the smalln_cf names
NAME2HK = {
    "S3_a": 1, "S3_c": 1, "S35_a": 2, "S35_b": 2, "S5": 3, "S353": 4, "S636": 5, "S6365": 6, "S36633": 7,
    "S3563": 8, "S636633": 9, "S63653": 10, "S36": 11, "S365": 12, "S9353": 13, "S393953": 14, "S39335": 15,
    "S53935": 16, "S3663663": 17, "S36563": 18, "S936": 19, "S3936": 20, "S35C": 21, "T6": 22, "T65": 23,
    "T653": 24, "T6656": 25, "T66566": 26, "T663": 27, "S9335C": 28, "S39335C": 29, "S5935C": 30,
    "S539335C": 31, "S5C39335C": 32, "S95C3": 33, "S395C3": 34, "SBIG": 35, "T9": 36,
}


def type_rows():
    rows = {}
    for d in TP.load_types():
        k = int(d["key"][2:]) if isinstance(d["key"], str) and d["key"].startswith("hk") else d["key"]
        rows[k] = (d["rowSizes"], len(d["path"]))
    return rows


def build(mode, branch, extra, theta):
    vs = SN.types_for(N)
    vs = [v for v in vs if v["name"] != "S35_a"]
    TR = type_rows()
    names = [v["name"] for v in vs]
    p = [v["p"] for v in vs]
    for v in vs:
        rs, plen = TR[NAME2HK[v["name"]]]
        assert plen == v["p"], (v["name"], plen, v["p"])
    five = [TR[NAME2HK[v["name"]]][0].count(5) for v in vs]
    n3 = []
    for v in vs:
        rs = TR[NAME2HK[v["name"]]][0]
        n3.append((rs[0] != 3) + (rs[-1] != 3))
    mem = "inF" if mode == "F" else "inP"
    rows = [("cap", {i: p[i] for i in range(len(vs))}, N)]
    if branch == "A":
        rows.append(("cnt<=1", {i: 1 for i, v in enumerate(vs) if v[mem]}, 1))
    else:
        rows.append(("cnt>=2", {i: -1 for i, v in enumerate(vs) if v[mem]}, -2))
        rows.append(("Mrow", {i: v["M"] for i, v in enumerate(vs) if v[mem]}, 15 - N))
    if "ITEM1" in extra:
        rows.append(("ITEM1", {i: five[i] for i in range(len(vs)) if five[i]}, 1))
    if "S3C" in extra:
        c = {}
        for i, v in enumerate(vs):
            c[i] = -n3[i] + 2 * p[i] + (1 if v["name"] == "S3_c" else 0)
        rows.append(("S3C", c, 2 * N))
    g = [v["u"] - F(v["p"], 3) for v in vs]
    return names, p, g, rows, five, n3


def enumerate_points(names, p, g, rows, theta):
    n = len(names)
    ub = [N // p[i] for i in range(n)]
    pts = []
    base = F(N, 3)

    def ok(x):
        for (_, c, b) in rows:
            if sum(c.get(i, 0) * x[i] for i in range(n)) > b:
                return False
        return True

    x = [0] * n

    def dfs(i, used):
        if i == n:
            t = base + sum(g[j] * x[j] for j in range(n))
            if t > theta and ok(x):
                pts.append((dict((names[j], x[j]) for j in range(n) if x[j]), t))
            return
        for k in range(0, (N - used) // p[i] + 1):
            x[i] = k
            dfs(i + 1, used + k * p[i])
        x[i] = 0

    dfs(0, 0)
    return pts


def main():
    out = {}
    for theta in (F(19, 3), F(6)):
        for mode in ("F", "P"):
            for extra in ((), ("ITEM1",), ("S3C",), ("ITEM1", "S3C")):
                for branch in ("A", "B"):
                    names, p, g, rows, five, n3 = build(mode, branch, extra, theta)
                    pts = enumerate_points(names, p, g, rows, theta)
                    key = "theta=%s mode=%s extra=%s branch=%s" % (theta, mode, "+".join(extra) or "-", branch)
                    out[key] = [{"x": x, "total": str(t)} for (x, t) in sorted(pts, key=lambda z: -z[1])]
                    print(key, "points", len(pts), "max", (str(max(t for _, t in pts)) if pts else None), flush=True)
                    for (xx, t) in sorted(pts, key=lambda z: -z[1]):
                        print("   ", t, xx)
    names, p, g, rows, five, n3 = build("F", "B", ("ITEM1", "S3C"), F(6))
    out["vars"] = {names[i]: {"p": p[i], "u": str(g[i] + F(p[i], 3)), "five": five[i], "n3": n3[i]}
                   for i in range(len(names))}
    print("vars", json.dumps(out["vars"]))
    json.dump(out, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "r10f_ip10.json"), "w"),
              indent=1)


if __name__ == "__main__":
    main()
