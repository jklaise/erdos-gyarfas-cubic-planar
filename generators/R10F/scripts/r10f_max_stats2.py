"""R10F run 109 (2026-12-10): run 108 again without the 19 superseded N-modules, with a check that every theorem line
of the certificate files matched; and a check of T54M.pts120 (Top/T54M17Pts.lean) for class 18 (no mirror
automorphism, run 107) and for palindromic classes outside symCls.

Usage: /usr/sbin/taskpolicy -c utility /usr/bin/python3 -I -B r10f_max_stats2.py
"""
import ast
import collections
import glob
import os
import re
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import r10f_max_stats as M  # noqa: E402

TOP = "/Users/janis.klaise/git/collatz/erdos64/lean/Erdos64/Planar/Top/"
KILLED = "N441 N442 N443 N444 N447 N448 N449 N450 N453 N454 N455 N456 N459 N460 N462 N465 N466 N467 N468".split()
SYM = {0, 1, 2, 5, 7, 8, 13, 14, 16, 19, 22}
PALIN = {0, 1, 2, 5, 7, 8, 13, 14, 16, 18, 19, 22}


def main():
    pats = M.parse_pats()
    cnt = collections.Counter()
    files = sorted(glob.glob(TOP + "R10FC17c/*.lean") + glob.glob(TOP + "R10FC17d/*.lean"))
    files = [f for f in files if os.path.basename(f)[:-5] not in KILLED]
    nthm = nmatch = 0
    for f in files:
        src = open(f).read()
        nthm += len(re.findall(r"^theorem ", src, re.M))
        defs = dict(re.findall(r"def (\w+) : List ℕ := (\[[0-9, ]*\])", src))
        for m in re.finditer(r"theorem \w+ : cert(?:Range|Prefix) (\d+) (\[[0-9, ]*\]) [^=]*? (\w+) = true", src):
            nmatch += 1
            order = [int(m.group(1))] + ast.literal_eval(m.group(2))
            for s, p in M.walk(ast.literal_eval(defs[m.group(3)])):
                cnt[(order[s], p)] += 1
    print("files", len(files), "theorem lines", nthm, "matched", nmatch, "MAX records", sum(cnt.values()),
          "pairs", len(cnt))
    for (c, p), k in sorted(cnt.items(), key=lambda x: -x[1]):
        print("class %2d pid %2d count %7d pattern %s" % (c, p, k, [(e[0] - 8, e[1]) for e in pats[c][p]]))
    src = open(TOP + "T54M17Pts.lean").read()
    body = src[src.index("def pts120 : List (List ℕ) := ["):]
    body = body[body.index("["):body.index("]\n\n") + 1] if "]\n\n" in body else body[body.index("["):]
    pts = ast.literal_eval(body.split("\n\ntheorem")[0].strip())
    print("pts120 entries", len(pts))
    bad18 = [p for p in pts if 18 in p]
    badsym = [p for p in pts if any(c in PALIN and c not in SYM for c in p)]
    print("points with class 18:", len(bad18), "points with a palindromic class outside symCls:", len(badsym))


if __name__ == "__main__":
    main()
