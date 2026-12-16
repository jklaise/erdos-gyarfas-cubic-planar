"""R10F Step 10 (run 86): run 83's Lean-setting program at 17 with key 10 S63653 at 16/3 instead of 17/3.

The change models the candidate lemma K10-9 of run 85 (the face beyond the end 3-row of a key-10 cluster is not a
9-face: C + F + xk bound a 16-cycle if C and xk are not adjacent), with which T54M's class form
`t54m_key10f_cls` / `t54m_key10t_cls` (chf <= 16/3 when that face is not a 9-face) applies to every key-10 cluster.
All other values, rules and data as in run 83 (imports r10f_s17lean, read-only).
Usage: /usr/sbin/taskpolicy -c utility /usr/bin/python3 -I -B r10f_s17lean2.py
"""
import collections
import os
import sys
from fractions import Fraction as F

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import r10f_s17lean as L  # noqa: E402


def main():
    kill = set()
    import json
    for line in open(L.W + "scripts/r10f_run80.log"):
        if line.startswith("{"):
            r = json.loads(line)
            if r["verdict"] == "KILL":
                kill.add(tuple(sorted(r["pair"])))

    def dead(x):
        cnt = collections.Counter()
        for k, v in x.items():
            cnt[L.R.KEY[k]] += v
        ks = sorted(cnt)
        return any((a, b) in kill and (a != b or cnt[a] >= 2) for i, a in enumerate(ks) for b in ks[i:])
    tab = dict(L.LEAN)
    tab["S63653"] = F(16, 3)
    L.S.u_coef = L.patched(tab)
    allp = {}
    for split, branch in (("P1", "A"), ("P2", "A"), ("P2", "B")):
        n, mx, tot, nodes, pts = L.IPN.run(17, 17, split, branch, 0, "none")
        print("Lean values + K10-9, P-split %s %s, w = 0: %d points above 13 (max total %s)" % (split, branch, n, mx),
              flush=True)
        for p in pts:
            x = {k: v for k, v in p["x"].items() if v}
            allp[tuple(sorted(x.items()))] = x
    pts = list(allp.values())
    a = [x for x in pts if not L.R.rows_ok(x)]
    b = [x for x in a if L.RB.r1_assign(x, mx=False)]
    c = [x for x in b if L.RB.r1_assign(x, mx=True)]
    d = [x for x in c if not dead(x)]
    tags = collections.Counter()
    for x in d:
        s = set(L.R.KEY[k] for k in x)
        tags["10" if 10 in s else ("16" if 16 in s else ("6" if 6 in s else (
            "T" if s & {22, 23, 24, 25, 26, 27, 36} else "other")))] += 1
    print("Lean values + K10-9: distinct points %d | after R1+R5+R35 %d | R1 assignment %d | MX %d | + pair kills %d %s"
          % (len(pts), len(a), len(b), len(c), len(d), dict(tags)), flush=True)
    L.S.u_coef = L.ORIG_U


if __name__ == "__main__":
    main()
