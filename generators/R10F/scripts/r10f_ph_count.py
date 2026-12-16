"""R10F run 114 (2026-12-11): count the placeholder records (`23 x`) of the size-17 certificates, per point.

Reads wd10/r10f_asm_index.json (codes, modules, orders of the 7,363 code lists of run 110) and the code lists in the
R10FC17c/R10FC17d modules; walks the records with the record lengths of `chkLoop` (10, 11, 12, 13: one natural;
20 i r: 3; 21 n + 4n: 2 + 4n; 22 s p: 3; 23 x: 2). The point of an order is its class multiset. Prints the total,
the counts per point (sorted), and the values of x."""
import ast
import collections
import json
import re

TOP = "/Users/janis.klaise/git/collatz/erdos64/lean/Erdos64/Planar/Top/"
IDX = "/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/R10F/wd10/r10f_asm_index.json"


def count23(code):
    i, n, c, xs = 0, len(code), 0, collections.Counter()
    while i < n:
        r = code[i]
        if r in (10, 11, 12, 13):
            i += 1
        elif r == 20 or r == 22:
            i += 3
        elif r == 21:
            i += 2 + 4 * code[i + 1]
        elif r == 23:
            c += 1
            xs[code[i + 1]] += 1
            i += 2
        else:
            raise ValueError("bad record %d at %d" % (r, i))
    return c, xs


idx = json.load(open(IDX))
bymod = collections.defaultdict(list)
for c in idx["codes"]:
    bymod[c["module"]].append(c)
per_point = collections.Counter()
xs_all = collections.Counter()
total = 0
for mod, cs in bymod.items():
    src = open(TOP + mod.replace(".", "/") + ".lean").read()
    defs = dict(re.findall(r"def (\w+) : List ℕ := (\[[0-9, ]*\])", src))
    for c in cs:
        k, xs = count23(ast.literal_eval(defs[c["code"]]))
        total += k
        xs_all.update(xs)
        per_point[tuple(sorted(c["order"]))] += k
print("total placeholder records:", total)
print("points with placeholders:", sum(1 for v in per_point.values() if v), "of", len(per_point))
print("values of x:", dict(xs_all))
names = {21: "T653"}
t653 = {p: v for p, v in per_point.items() if 21 in p}
print("points with class 21 (T653):", t653)
print("largest:", per_point.most_common(5))
