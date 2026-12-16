"""R10F Step 10 (run 83): the size-17 program in the Lean setting (COMPUTED, no Lean).

Lean setting at 17: the =P M-row (17) of `MRowAt H 17` (P-split, w = 0: no six-type term), the Table 5.4 values that
Lean proves at lengths >= 11 (T54M): CA's variant-C values except key 8 S3563 13/3 (`t54m_key8X`), key 15 S39335
13/3, key 24 T653 9/2, key 31 S539335C 17/3, key 33 S95C3 19/6, key 34 S395C3 13/3, key 10 S63653 17/3
(`t54m_key10X`; 16/3 only in class form), key 1 S3c 7/5 (`t54m_key1N`; 4/3 is not proved). Points: RTS's
ip_nine.run (CA's enumerator, read-only) at f = 17, which = 17, splits P1 A, P2 A, P2 B. Then the rules of runs 77-81:
R1 + R5 + R35 (S17R), R1 by assignment, MX, the 53 pair kills of run 80 (pairs not tested count as alive).
Usage: /usr/sbin/taskpolicy -c utility /usr/bin/python3 -I -B r10f_s17lean.py
"""
import collections
import json
import sys
from fractions import Fraction as F

_argv = list(sys.argv)
sys.argv = ["x"]
sys.path.insert(0, "/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/RTS")
sys.path.insert(0, "/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/S17R")
import ip_nine as IPN  # noqa: E402
import rows17 as R  # noqa: E402
import rows17b as RB  # noqa: E402
sys.argv = _argv
R.TD = R.type_data()

W = "/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/R10F/"
S = IPN.M.S
ORIG_U = S.u_coef
LEAN = {"S3563": F(13, 3), "S39335": F(13, 3), "T653": F(9, 2), "S539335C": F(17, 3), "S95C3": F(19, 6),
        "S395C3": F(13, 3), "S63653": F(17, 3), "S3c": F(7, 5)}


def patched(tab):
    def u(variant, key):
        return tab[key] if key in tab else ORIG_U(variant, key)
    return u


def main():
    kill = set()
    for line in open(W + "scripts/r10f_run80.log"):
        if line.startswith("{"):
            r = json.loads(line)
            if r["verdict"] == "KILL":
                kill.add(tuple(sorted(r["pair"])))

    def dead(x):
        cnt = collections.Counter()
        for k, v in x.items():
            cnt[R.KEY[k]] += v
        ks = sorted(cnt)
        return any((a, b) in kill and (a != b or cnt[a] >= 2) for i, a in enumerate(ks) for b in ks[i:])
    for label, tab in (("CA values", {}), ("Lean values", LEAN)):
        S.u_coef = patched(tab)
        allp = {}
        for split, branch in (("P1", "A"), ("P2", "A"), ("P2", "B")):
            n, mx, tot, nodes, pts = IPN.run(17, 17, split, branch, 0, "none")
            print("%s, P-split %s %s, w = 0: %d points above 13 (max total %s)" % (label, split, branch, n, mx),
                  flush=True)
            for p in pts:
                x = {k: v for k, v in p["x"].items() if v}
                allp[tuple(sorted(x.items()))] = x
        pts = list(allp.values())
        a = [x for x in pts if not R.rows_ok(x)]
        b = [x for x in a if RB.r1_assign(x, mx=False)]
        c = [x for x in b if RB.r1_assign(x, mx=True)]
        d = [x for x in c if not dead(x)]
        tags = collections.Counter()
        for x in d:
            s = set(R.KEY[k] for k in x)
            tags["10" if 10 in s else ("16" if 16 in s else ("6" if 6 in s else (
                "T" if s & {22, 23, 24, 25, 26, 27, 36} else "other")))] += 1
        print("%s: distinct points %d | after R1+R5+R35 %d | R1 assignment %d | MX %d | + pair kills %d %s" % (
            label, len(pts), len(a), len(b), len(c), len(d), dict(tags)), flush=True)
    S.u_coef = ORIG_U


if __name__ == "__main__":
    main()
