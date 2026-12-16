"""R10F run 2: the size-10 IP of r10f_ip10.py with the tree kills as exact filters on the enumerated points.

Tree kills (item22_one, a star of faces around the 10-face f; every face below is adjacent to f):
  K336 : two 3-rows and a 6-row that is f-consecutive to neither:   10 + 3 + 3 + 6 = 22 = 2*3 + 16.
  K3335: three 3-rows and a 5-row f-consecutive to none of them:     10 + 3+3+3 + 5 = 24 = 2*4 + 16.
  (a 3-face adjacent to f is adjacent only to f and to its two f-consecutive faces; rows of distinct
   path-disjoint clusters are never f-consecutive; two 3-faces are never adjacent, 2.3(1).)
Rows ITEM1 and S3C as in r10f_ip10.py.  Modes: F (=F split + M-row), P (=P split + M-row), none (cap only).
Usage: /usr/sbin/taskpolicy -c utility /usr/bin/python3 -I r10f_ip10b.py
"""
import json
import os
import sys
from fractions import Fraction as F

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import r10f_ip10 as A  # noqa: E402

N = 10


def rowinfo():
    TR = A.type_rows()
    info = {}
    for name, hk in A.NAME2HK.items():
        rs = TR[hk][0]
        t = rs.count(3)
        sixes = []   # number of 3-rows f-consecutive to each 6-row
        fives = []   # number of 3-rows f-consecutive to each 5-row
        for i, r in enumerate(rs):
            c3 = sum(1 for j in (i - 1, i + 1) if 0 <= j < len(rs) and rs[j] == 3)
            if r == 6:
                sixes.append(c3)
            if r == 5:
                fives.append(c3)
        info[name] = {"rows": rs, "t": t, "sixes": sixes, "fives": fives}
    return info


def killed(x, info, which):
    t = sum(info[nm]["t"] * k for nm, k in x.items())
    if "K336" in which and t >= 2:
        for nm, k in x.items():
            if k and any(t - c3 >= 2 for c3 in info[nm]["sixes"]):
                return "K336"
    if "K3335" in which and t >= 3:
        for nm, k in x.items():
            if k and any(t - c3 >= 3 for c3 in info[nm]["fives"]):
                return "K3335"
    return None


def run(theta, mode, extra, trees):
    info = rowinfo()
    res = []
    branches = ("A", "B") if mode in ("F", "P") else ("-",)
    for br in branches:
        m = mode if mode in ("F", "P") else "F"
        names, p, g, rows, five, n3 = A.build(m, br if br != "-" else "A", extra, theta)
        if mode == "none":
            rows = [r for r in rows if r[0] not in ("cnt<=1", "cnt>=2", "Mrow")]
        pts = A.enumerate_points(names, p, g, rows, theta)
        for (x, tot) in pts:
            k = killed(x, info, trees)
            if k is None:
                res.append((br, x, tot))
    return res


def main():
    out = {}
    cases = []
    for theta in (F(19, 3), F(6)):
        for mode in ("F", "P", "none"):
            for extra, trees in [((), ()), (("ITEM1", "S3C"), ("K336",)), (("ITEM1", "S3C"), ("K336", "K3335")),
                                 (("ITEM1",), ("K336", "K3335")), (("S3C",), ("K336", "K3335")),
                                 ((), ("K336", "K3335"))]:
                cases.append((theta, mode, extra, trees))
    for (theta, mode, extra, trees) in cases:
        r = run(theta, mode, extra, trees)
        key = "theta=%s mode=%s rows=%s trees=%s" % (theta, mode, "+".join(extra) or "-", "+".join(trees) or "-")
        out[key] = [{"branch": b, "x": x, "total": str(t)} for (b, x, t) in sorted(r, key=lambda z: -z[2])]
        print(key, "points", len(r), "max", (str(max(t for _, _, t in r)) if r else None), flush=True)
        for (b, x, t) in sorted(r, key=lambda z: -z[2])[:40]:
            print("   ", b, t, x)
    out["rowinfo"] = rowinfo()
    json.dump(out, open(os.path.join(HERE, "r10f_ip10b.json"), "w"), indent=1)


if __name__ == "__main__":
    main()
