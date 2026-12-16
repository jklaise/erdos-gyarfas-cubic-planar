"""R10F run 4: exact LP relaxations of the Exc10 IP at |f| = 10 (target total <= 19/3, i.e. sum g x <= 3).

Leaves: branch A (=F count <= 1) or B (=F count >= 2, =F M-row <= 5), times the K336 split
  k1: t <= 1;  k2: t = 2 and s0 = 0;  k3: t >= 3 and s = 0
(t = number of 3-rows, s0 = number of 6-rows with no f-consecutive 3-row in their cluster, s = number of 6-rows).
Rows: cap (13), ITEM1, S3C (see r10f_ip10.py). Optional: S365 raised to 3 (T54 O-T4 sensitivity), =P mode.
Read only: ip/lp_exact.py (exact simplex), the modules of r10f_ip10.py.
Usage: /usr/sbin/taskpolicy -c utility /usr/bin/python3 -I r10f_lp10.py
"""
import os
import sys
from fractions import Fraction as F

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import r10f_ip10 as A  # noqa: E402
import r10f_ip10b as B  # noqa: E402
from lp_exact import simplex  # noqa: E402  (ip dir is on sys.path through r10f_ip10)


def leaves(mode, raise365=False, theta=F(19, 3), extra=("ITEM1", "S3C")):
    info = B.rowinfo()
    out = []
    for br in ("A", "B"):
        names, p, g, rows, five, n3 = A.build(mode, br, extra, theta)
        if raise365:
            g = [g[i] + (F(1, 3) if names[i] == "S365" else 0) for i in range(len(names))]
        t = {i: info[names[i]]["t"] for i in range(len(names))}
        s0 = {i: sum(1 for c in info[names[i]]["sixes"] if c == 0) for i in range(len(names))}
        s = {i: len(info[names[i]]["sixes"]) for i in range(len(names))}
        for kk in ("k1", "k2", "k3"):
            rr = list(rows)
            if kk == "k1":
                rr.append(("t<=1", t, 1))
            elif kk == "k2":
                rr.append(("t<=2", t, 2))
                rr.append(("t>=2", {i: -v for i, v in t.items()}, -2))
                rr.append(("s0<=0", s0, 0))
            else:
                rr.append(("t>=3", {i: -v for i, v in t.items()}, -3))
                rr.append(("s<=0", s, 0))
            n = len(names)
            Amat = [[F(c.get(i, 0)) for i in range(n)] for (_, c, _) in rr]
            bvec = [F(b) for (_, _, b) in rr]
            res = simplex(list(g), Amat, bvec)
            out.append((br, kk, res, [nm for (nm, _, _) in rr], names))
    return out


def main():
    target = F(19, 3) - F(10, 3)
    for label, mode, r365, theta in (("Exc10 =F", "F", False, F(19, 3)), ("Exc10 =F S365=3", "F", True, F(19, 3)),
                                      ("Exc10 =P", "P", False, F(19, 3))):
        print("==", label)
        for (br, kk, res, rnames, names) in leaves(mode, r365, theta):
            if res["status"] == "opt":
                val = res["value"]
                ok = val <= target
                ys = {rnames[i]: str(y) for i, y in enumerate(res["y"]) if y != 0}
                xs = {names[j]: str(x) for j, x in enumerate(res["x"]) if x != 0}
                print("  branch", br, kk, "LP max", val, "<= 3" if ok else "> 3 FAIL", "dual", ys, "x", xs)
            else:
                print("  branch", br, kk, "LP", res["status"], "(infeasible leaf)")
    # integer check of the S365 = 3 sensitivity (enumeration with the tree filters)
    info = B.rowinfo()
    for mode in ("F",):
        bad = []
        for br in ("A", "B"):
            names, p, g, rows, five, n3 = A.build(mode, br, ("ITEM1", "S3C"), F(19, 3))
            g = [g[i] + (F(1, 3) if names[i] == "S365" else 0) for i in range(len(names))]
            pts = A.enumerate_points(names, p, g, rows, F(19, 3))
            for (x, tot) in pts:
                if B.killed(x, info, ("K336",)) is None:
                    bad.append((br, x, tot))
        print("== integer, S365 = 3, =F, ITEM1+S3C+K336, theta 19/3:", len(bad), "points", bad)


if __name__ == "__main__":
    main()
