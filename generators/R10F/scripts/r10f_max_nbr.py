"""Run 111 (agent R10F, 2026-12-10): for the MAX records of class 0 with pid 25/33 (pattern after the S3a slot) and
26/34 (pattern before it), count the class of the next / previous slot in the certificate order.
Input: wd10/r10f_asm_index.json (codes, modules, orders; written by run 110) and the code lists in the R10FChk17
Lean modules. Uses the walker of r10f_max_stats.py. Output: counts per (pid, side, neighbour class) and totals."""
import ast
import collections
import json
import re
import sys

sys.path.insert(0, "/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/R10F/scripts")
import r10f_max_stats as M  # noqa: E402

IDX = "/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/R10F/wd10/r10f_asm_index.json"
TOP = "/Users/janis.klaise/git/collatz/erdos64/lean/Erdos64/Planar/Top/"

idx = json.load(open(IDX))
cnt = collections.Counter()
tot = collections.Counter()
bymod = collections.defaultdict(list)
for c in idx["codes"]:
    bymod[c["module"]].append(c)
for mod, cs in bymod.items():
    src = open(TOP + mod.replace(".", "/") + ".lean").read()
    defs = dict(re.findall(r"def (\w+) : List ℕ := (\[[0-9, ]*\])", src))
    for c in cs:
        order = c["order"]
        m = len(order)
        for s, p in M.walk(ast.literal_eval(defs[c["code"]])):
            if order[s] == 0 and p in (25, 33):
                cnt[(p, "next", order[(s + 1) % m])] += 1
                tot[p] += 1
            if order[s] == 0 and p in (26, 34):
                cnt[(p, "prev", order[(s - 1) % m])] += 1
                tot[p] += 1
for k, v in sorted(cnt.items()):
    print(k, v)
print("totals", dict(sorted(tot.items())))
