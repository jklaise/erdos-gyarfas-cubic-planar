"""R3P (12-11, coordinator question): per point, R10F placeholder records (logic of R10F's r10f_ph_count.py, read
only) versus S17B stage-3 leftover arrangements (RUNL + FAM2). Points are compared as sorted class-code tuples."""
import ast, collections, json, re, gzip, os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import l9_lmof as LO
TOP = "/Users/janis.klaise/git/collatz/erdos64/lean/Erdos64/Planar/Top/"
IDX = "/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/R10F/wd10/r10f_asm_index.json"
S17B = '/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/S17B'


def count23(code):
    i, n, c = 0, len(code), 0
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
            i += 2
        else:
            raise ValueError(r)
    return c


idx = json.load(open(IDX))
bymod = collections.defaultdict(list)
for c in idx["codes"]:
    bymod[c["module"]].append(c)
ph = collections.Counter()
for mod, cs in bymod.items():
    src = open(TOP + mod.replace(".", "/") + ".lean").read()
    defs = dict(re.findall(r"def (\w+) : List ℕ := (\[[0-9, ]*\])", src))
    for c in cs:
        ph[tuple(sorted(c["order"]))] += count23(ast.literal_eval(defs[c["code"]]))
pts = LO.R.load_points()
s3 = collections.Counter()
for fn in ['s17b_stage3_0_4', 's17b_stage3_4_25', 's17b_stage3_25_74', 's17b_stage3_74_118']:
    with gzip.open(os.path.join(S17B, fn + '.jsonl.gz'), 'rt') as fh:
        for line in fh:
            r = json.loads(line)
            key = tuple(sorted(LO.CODE[c] for c, k in pts[r['i']].items() for _ in range(k)))
            s3[key] += len(r['res'] or {})
keys = set(ph) | set(s3)
diff = {k: (ph.get(k, 0), s3.get(k, 0)) for k in keys if ph.get(k, 0) != s3.get(k, 0)}
print('R10F placeholders', sum(ph.values()), 'S17B stage-3 leftovers', sum(s3.values()))
print('points differing', len(diff), 'sum of (ph - s3) over them', sum(a - b for a, b in diff.values()))
for k, v in sorted(diff.items(), key=lambda t: -abs(t[1][0] - t[1][1]))[:25]:
    print(k, v)
