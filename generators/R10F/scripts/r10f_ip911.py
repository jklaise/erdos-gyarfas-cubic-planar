"""R10F side experiment (run 9): star-tree rows at |f| = 9 and 11 on the smalln_cf integer programs.

Model: smalln_cf types_for(n) (T-list at d = 16 - n), rows (13), branch A / B with the M-row; mode F at 9, P at 11
(as smalln_cf main()). Threshold: total > n - 4. Exact filters (star trees around f, item22_one, m = 4):
  leaves = a 3-rows + b 5-rows (5-rows not f-consecutive to the chosen 3-rows):  n + a + 3b = 16
  leaves = a 3-rows + one 6-row not f-consecutive to any of them:              n + 3a + 6 = 2(a + 1) + 16,
           i.e. a = 12 - n
  disc (n = 11 only): an S3_a (Table 5.4 class with a 9-flank) needs a 9-gap whose far side is a non-3 end or a free
  vertex (11 + 9 + 3 + 3 - 2*5 = 16): x(S3_a) <= sum n3 x + 2 (n - sum p x).
Usage: /usr/sbin/taskpolicy -c utility /usr/bin/python3 -I r10f_ip911.py
"""
import os
import sys
from fractions import Fraction as F

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import r10f_ip10 as A  # noqa: E402
import r10f_ip10b as B  # noqa: E402
import smalln_cf as SN  # noqa: E402

NAME2HK = dict(A.NAME2HK)
NAME2HK.update({"S3": 1, "S35": 2, "S3_b": 1})


def model(n, mode, branch):
    vs = SN.types_for(n)
    TR = A.type_rows()
    names = [v["name"] for v in vs]
    p = [v["p"] for v in vs]
    mem = "inF" if mode == "F" else "inP"
    rows = [("cap", {i: p[i] for i in range(len(vs))}, n)]
    if branch == "A":
        rows.append(("cnt<=1", {i: 1 for i, v in enumerate(vs) if v[mem]}, 1))
    else:
        rows.append(("cnt>=2", {i: -1 for i, v in enumerate(vs) if v[mem]}, -2))
        rows.append(("Mrow", {i: v["M"] for i, v in enumerate(vs) if v[mem]}, 15 - n))
    g = [v["u"] - F(v["p"], 3) for v in vs]
    info = {}
    for v in vs:
        rs = TR[NAME2HK[v["name"]]][0]
        sixes, fives = [], []
        for i, r in enumerate(rs):
            c3 = sum(1 for j in (i - 1, i + 1) if 0 <= j < len(rs) and rs[j] == 3)
            if r == 6:
                sixes.append(c3)
            if r == 5:
                fives.append(c3)
        info[v["name"]] = {"t": rs.count(3), "sixes": sixes, "fives": fives,
                           "n3": (rs[0] != 3) + (rs[-1] != 3)}
    return names, p, g, rows, info


def enum(n, names, p, g, rows, theta):
    m = len(names)
    pts = []
    x = [0] * m

    def ok():
        for (_, c, b) in rows:
            if sum(c.get(i, 0) * x[i] for i in range(m)) > b:
                return False
        return True

    def dfs(i, used):
        if i == m:
            t = F(n, 3) + sum(g[j] * x[j] for j in range(m))
            if t > theta and ok():
                pts.append((dict((names[j], x[j]) for j in range(m) if x[j]), t))
            return
        for k in range(0, (n - used) // p[i] + 1):
            x[i] = k
            dfs(i + 1, used + k * p[i])
        x[i] = 0

    dfs(0, 0)
    return pts


def killed(n, x, info, p_of):
    t = sum(info[nm]["t"] * k for nm, k in x.items())
    # 3-rows + 5-rows: need a 3-rows non-consecutive to b 5-rows with n + a + 3b = 16 (b >= 1), or a = 16 - n (b = 0)
    if t >= 16 - n and 16 - n >= 2:
        return "K3^%d" % (16 - n)
    fives = []   # (c3 of each 5-row)
    for nm, k in x.items():
        for c3 in info[nm]["fives"]:
            fives += [c3] * k
    for b in (1, 2, 3):
        a = 16 - n - 3 * b
        if a < 0 or len(fives) < b:
            continue
        # choose b 5-rows with the smallest c3; their consecutive 3-rows are distinct, so t - sum c3 remain
        cs = sorted(fives)[:b]
        if t - sum(cs) >= a:
            return "K3^%d5^%d" % (a, b)
    a6 = 12 - n
    if a6 >= 0:
        for nm, k in x.items():
            if k and any(t - c3 >= a6 for c3 in info[nm]["sixes"]):
                return "K3^%d6" % a6
    if n == 11 and "S3_a" in x:
        n3 = sum(info[nm]["n3"] * k for nm, k in x.items())
        free = n - sum(p_of[nm] * k for nm, k in x.items())
        if x["S3_a"] > n3 + 2 * free:
            return "D9"
    return None


def main():
    for n, mode in ((9, "F"), (11, "P"), (11, "F")):
        tot_before = 0
        tot_after = 0
        for br in ("A", "B"):
            names, p, g, rows, info = model(n, mode, br)
            p_of = dict(zip(names, p))
            pts = enum(n, names, p, g, rows, F(n - 4))
            left = [(x, t) for (x, t) in pts if killed(n, x, info, p_of) is None]
            tot_before += len(pts)
            tot_after += len(left)
            print("n", n, "mode", mode, "branch", br, "points", len(pts), "after trees", len(left), flush=True)
            for (x, t) in sorted(left, key=lambda z: -z[1]):
                print("    ", t, x)
        print("n", n, "mode", mode, "TOTAL points", tot_before, "after trees", tot_after, flush=True)


if __name__ == "__main__":
    main()
