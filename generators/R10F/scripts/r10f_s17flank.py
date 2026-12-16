"""R10F Step 9 (run 77): flank-face trees at |f| = 17 on the safe-star survivors of runs 65/66 (COMPUTED, no Lean).

Input: wd9/r10f_s17stars.json (survivors of the safe stars P5, P53, P536, P993, P93; w = 6: 484, w = 0: 1,431; CA's
no-case model). Kill rules, applied in this order (S17R's functions, imported read-only from fullproof/lean/S17R):
  T5     the safe stars of runs 65/66 (already applied to the input);
  R1L    the tree 17 + 9 + 9 + 3 = 38 with the flank faces (a 9-face is a chain 9-face or the 9-flank of an S3a /
         S35a 3-face; the flank premise), S17R's two linear cases (n9 <= 1, n9 = 2);
  R1A    the same tree by an exact assignment of the 3-faces to the free sides of the 9-faces (S17R rows17b,
         mx = False): a point lives if some n9 admits an injective assignment;
  MX     R1A with the maximality rows MX1-MX3 (S17R rows17b, mx = True; needs Pi_f maximality and explicit embeddings);
  DT     the detour sums with the pseudoclusters (3,9), (3,10) (S17R rows17c; uses the 3-tree 17 + 9 + 10 = 36:
         a 9-face and a 10-face neighbour are always adjacent; needs 3.4(2) at 17 and [HK] 3.14).
Also R5/R35 (S17R) on the input, as a cross-check of the safe stars.
Output: counts per w and rule, the final survivors by key pattern; json in wd9/r10f_s17flank.json.
Usage: /usr/sbin/taskpolicy -c utility /usr/bin/python3 -I r10f_s17flank.py
"""
import collections
import json
import sys

OUT = "/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/R10F/wd9/r10f_s17flank.json"
INP = "/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/R10F/wd9/r10f_s17stars.json"
_argv = list(sys.argv)
sys.argv = ["x"]
sys.path.insert(0, "/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/S17R")
import rows17 as R  # noqa: E402
import rows17b as RB  # noqa: E402
import rows17c as RC  # noqa: E402
sys.argv = _argv

R.TD = R.type_data()


def pat(x):
    return tuple(sorted((k, v) for k, v in x.items() if v))


def main():
    d = json.load(open(INP))
    out = {}
    for w in ("w6", "w0"):
        pts = [{k: v for k, v in x.items() if v} for x in d[w]["survivors"]]
        r535 = [x for x in pts if R.rows_ok(x, ("R5", "R35"))]
        a = [x for x in pts if not R.rows_ok(x, ("R1",))]
        b = [x for x in a if RB.r1_assign(x, mx=False)]
        c = [x for x in b if RB.r1_assign(x, mx=True)]
        dd = [x for x in c if RC.killed(x) is None]
        dt_only = [x for x in b if RC.killed(x) is None]
        print("%s: input %d | R5/R35 kill %d of the input (cross-check, expect ~0) | after R1L %d | after R1A %d | "
              "after MX %d | after DT %d (DT without MX: %d)" % (
                  w, len(pts), len(r535), len(a), len(b), len(c), len(dd), len(dt_only)), flush=True)
        kinds = collections.Counter()
        for x in dd:
            kinds[tuple(sorted(set(R.KEY[k] for k in x)))] += 1
        print("  final survivors by key set (top 12):", kinds.most_common(12), flush=True)
        small = [x for x in dd if all(R.KEY[k] in (1, 2, 3, 21) for k in x)]
        print("  final survivors made only of keys 1, 2, 3, 21 (S3*, S35*, S5, S35C):", len(small), flush=True)
        out[w] = {"input": len(pts), "r5r35_kill": len(r535), "after_R1L": len(a), "after_R1A": len(b),
                  "after_MX": len(c), "after_DT": len(dd), "after_DT_noMX": len(dt_only),
                  "survivors_R1A": [pat(x) for x in b], "survivors_MX": [pat(x) for x in c],
                  "survivors_DT": [pat(x) for x in dd]}
    json.dump(out, open(OUT, "w"), indent=0, default=list)


if __name__ == "__main__":
    main()
