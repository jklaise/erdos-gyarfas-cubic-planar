"""R10F Step 11 (run 89): CA's own =F model at 17 (F2 A, M.build which=18, cx=True, as run 79 and S17R/S17R2/S17B)
with different per-key values, to separate the row change (=F vs =P) from the value change (CA vs Lean).

Value tables (u per key; everything else unchanged):
  C      : CA variant C (hkip_spec; key 17 S3663663 20/3) = the model of the 118-point closure (control).
  L      : run 83's LEAN patch (T54M's proved values above CA: S3563 13/3, S39335 13/3, T653 9/2, S539335C 17/3,
           S95C3 19/6, S395C3 13/3, S63653 17/3, S3c 7/5), key 17 left at 20/3 (as in run 83).
  L22    : L with key 17 at 22/3 (= t54max 17; no Lean proof of a key-17 bound at >= 11 was found in Top/).
  LK     : L22 with S63653 at 16/3 (the candidate K10-9 of run 85).
  C4116  : C with key 17 at 41/6 (C1718 memo 13.2, attempt).
For each table and w in {6, 0}: points; after R1 + R5 + R35 (S17R rows), R1 assignment, MX; then the 53 pair kills
of run 80 (pairs not tested count as alive).
Usage: /usr/sbin/taskpolicy -c utility /usr/bin/python3 -I -B r10f_s17val.py
"""
import collections
import json
import sys
from fractions import Fraction as F

CA = "/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/CA"
W = "/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/R10F/"
_argv = list(sys.argv)
sys.argv = ["x"]
sys.path.insert(0, CA)
sys.path.insert(0, "/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/S17R")
import ca_model as M  # noqa: E402
import enum_points as EP  # noqa: E402
import rows17 as R  # noqa: E402
import rows17b as RB  # noqa: E402
sys.argv = _argv
R.TD = R.type_data()

ORIG = M.S.u_coef
LEAN = {"S3563": F(13, 3), "S39335": F(13, 3), "T653": F(9, 2), "S539335C": F(17, 3), "S95C3": F(19, 6),
        "S395C3": F(13, 3), "S63653": F(17, 3), "S3c": F(7, 5)}
TABLES = [("C", {}), ("L", dict(LEAN)), ("L22", dict(LEAN, S3663663=F(22, 3))),
          ("LK", dict(LEAN, S3663663=F(22, 3), S63653=F(16, 3))), ("C4116", {"S3663663": F(41, 6)})]


def patched(tab):
    def u(variant, key):
        return tab[key] if key in tab else ORIG(variant, key)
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
    out = {}
    for label, tab in TABLES:
        M.S.u_coef = patched(tab)
        for w in (6, 0):
            mm = M.build(17, [], which=18, w=w, split="F2", branch="A", cx=True)
            rows = [(nm, {j: F(c) for j, c in co.items()}, F(b)) for (nm, (co, b)) in mm["rows"]]
            m = {"f": 17, "names": list(M.S.NAMES), "rows": rows, "obj": mm["obj"], "n": len(M.S.NAMES)}
            pts = [{k: v for k, v in p["x"].items() if v} for p in EP.enumerate_points(m, 17)["points"]]
            a = [x for x in pts if not R.rows_ok(x)]
            b = [x for x in a if RB.r1_assign(x, mx=False)]
            c = [x for x in b if RB.r1_assign(x, mx=True)]
            d = [x for x in c if not dead(x)]
            tags = collections.Counter()
            for x in c:
                s = set(R.KEY[k] for k in x)
                tags["10" if 10 in s else ("16" if 16 in s else ("6" if 6 in s else (
                    "17" if 17 in s else ("T" if s & {22, 23, 24, 25, 26, 27, 36} else "other"))))] += 1
            out["%s_w%d" % (label, w)] = {"points": len(pts), "R1R5R35": len(a), "R1assign": len(b), "MX": len(c),
                                          "MX_pairs": len(d), "MX_tags": dict(tags)}
            print("%-6s w = %d: points %5d | R1+R5+R35 %5d | R1 assignment %5d | MX %5d (%s) | MX + pairs %5d"
                  % (label, w, len(pts), len(a), len(b), len(c), dict(tags), len(d)), flush=True)
    M.S.u_coef = ORIG
    json.dump(out, open(W + "wd9/r10f_s17val.json", "w"), indent=1)


if __name__ == "__main__":
    main()
