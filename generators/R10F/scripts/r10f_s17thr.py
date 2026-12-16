"""R10F Step 10 (run 82): thresholds of u(key 10), u(key 16), u(key 6) at |f| = 17 for the residue after R1 + pair kills
+ MX (CA's no-case model, F2 A, w = 6 and w = 0; COMPUTED).

For a residue point x with total T(x) = 17/3 + sum g_k x_k > 13 (CA's objective, variant C values), lowering u_k by
d kills x iff T(x) - x_k d <= 13. The rules (R1, pair kills, MX) do not depend on u, and lowering u only removes points,
so the threshold of key k for the points that contain k is min over them of u_k - (T(x) - 13) / x_k.
Input: wd9/r10f_s17flank.json (survivors after MX), scripts/r10f_run80.log (pair kills at 17).
Usage: /usr/sbin/taskpolicy -c utility /usr/bin/python3 -I -B r10f_s17thr.py
"""
import collections
import json
import sys
from fractions import Fraction as F

sys.path.insert(0, "/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/ip")
import hkip_spec as S  # noqa: E402

W = "/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/R10F/"
KEY = {"S3a": 1, "S3b": 1, "S3c": 1, "S35a": 2, "S35b": 2, "S5": 3, "S353": 4, "S636": 5, "S6365": 6, "S36633": 7,
       "S3563": 8, "S636633": 9, "S63653": 10, "S36": 11, "S365": 12, "S9353": 13, "S393953": 14, "S39335": 15,
       "S53935": 16, "S3663663": 17, "S36563": 18, "S936": 19, "S3936": 20, "S35C": 21, "T6": 22, "T65": 23,
       "T653": 24, "T6656": 25, "T66566": 26, "T663": 27, "S9335C": 28, "S39335C": 29, "S5935C": 30,
       "S539335C": 31, "S5C39335C": 32, "S95C3": 33, "S395C3": 34, "SBIG": 35, "T9": 36}
NAME = {10: "S63653", 16: "S53935", 6: "S6365"}
U = {v[0]: v[9] for v in S.VARS}          # u_chf (variant C)
P = {v[0]: v[3] for v in S.VARS}          # p_text


def g(nm):
    return U[nm] - F(P[nm], 3)


def main():
    kill = set()
    for line in open(W + "scripts/r10f_run80.log"):
        if line.startswith("{"):
            r = json.loads(line)
            if r["verdict"] == "KILL":
                kill.add(tuple(sorted(r["pair"])))
    d = json.load(open(W + "wd9/r10f_s17flank.json"))

    def dead(x):
        cnt = collections.Counter()
        for k, v in x.items():
            cnt[KEY[k]] += v
        ks = sorted(cnt)
        return any((a, b) in kill and (a != b or cnt[a] >= 2) for i, a in enumerate(ks) for b in ks[i:])
    print("u (variant C): S63653 %s, S53935 %s, S6365 %s; p 6, 6, 5" % (U["S63653"], U["S53935"], U["S6365"]))
    out = {}
    for w in ("w6", "w0"):
        res = [dict(x) for x in d[w]["survivors_MX"]]
        res = [x for x in res if not dead(x)]
        tot = {i: F(17, 3) + sum(g(k) * v for k, v in x.items()) for i, x in enumerate(res)}
        assert all(t > 13 for t in tot.values())
        print("%s: residue after R1 + pairs + MX: %d points" % (w, len(res)))
        out[w] = {}
        for key in (10, 16, 6):
            nm = NAME[key]
            withk = [i for i, x in enumerate(res) if x.get(nm, 0) > 0]
            if not withk:
                continue
            thr = min(U[nm] - (tot[i] - 13) / res[i][nm] for i in withk)
            worst = sorted(withk, key=lambda i: U[nm] - (tot[i] - 13) / res[i][nm])[:3]
            print("  key %d (%s): %d points contain it; threshold u = %s (current %s); tightest: %s" % (
                key, nm, len(withk), thr, U[nm],
                [(dict(res[i]), str(tot[i])) for i in worst]))
            out[w][key] = {"points": len(withk), "threshold": str(thr)}
        rest = [x for x in res if not any(x.get(NAME[k], 0) for k in (10, 16, 6))]
        tags = collections.Counter("T" if set(KEY[k] for k in x) & {22, 23, 24, 25, 26, 27, 36} else "other"
                                   for x in rest)
        print("  points without keys 10, 16, 6: %d %s" % (len(rest), dict(tags)))
        print("  margins of these (T - 13), smallest 5:", sorted(str(F(17, 3) + sum(g(k) * v for k, v in x.items()) - 13)
                                                            for x in rest)[:5])
    json.dump(out, open(W + "wd9/r10f_s17thr.json", "w"), indent=1)


if __name__ == "__main__":
    main()
