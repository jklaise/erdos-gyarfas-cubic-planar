"""K21 writer: the Lean modules of the pair (27,27) at face length K from k21_gen.py's pickle (ORun texts).
Usage: k21_write.py K IN.pkl TOPDIR BASE o,a [o,a ...]
Writes TOPDIR/<BASE>a.lean, <BASE>b.lean, ... (one big run each: def + _ok by decide +kernel) and TOPDIR/<BASE>.lean
(the other runs in groups of at most GSIZE leaves, the full list, `_ok` by simp, the cover `R3P.oCoverAt` by
decide +kernel, `ctcPairData 27 27` by decide +kernel, and `k21_pair27_K` by `R3P.r_pairAt_of_runs`).
Namespace Erdos64.Planar.Top.K21, names tagged with K. Same layout as S2024's s2024_split27.py."""
import sys, pickle
K, pin, topdir, base = int(sys.argv[1]), sys.argv[2], sys.argv[3], sys.argv[4]
big = [tuple(int(x) for x in s.split(',')) for s in sys.argv[5:]]
res = pickle.load(open(pin, 'rb'))
for k in big:
    assert k in res
assert all('CCert' not in v['text'] and 'FAIL' not in v['text'] for v in res.values())
GSIZE = 400
HEAD = '''/-
Erdős Problem 64 for cubic planar graphs: the pair (27,27) at face length %d (agent K21, 2026-12-03; RCert runs: the
CTC generator `CTC/scripts/ctc_pairgen.py`, mode D, with T1 leaves with free f-positions (`RCert.t1f`) at the states
where it finds no leaf, driven by `fullproof/lean/K21/scripts/k21_gen.py`, written by `k21_write.py`).
-/
module

%s

/-!
# The pair (27,27) at face length %d%s

%s
-/

@[expose] public section

namespace Erdos64.Planar.Top.K21

open SimpleGraph Finset Erdos64.Planar HK.S3 HK.S3.Tree

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

'''
TAIL = 'end Erdos64.Planar.Top.K21\n\nend\n\n'
letters = 'abcdefgh'
partnames = []
for i, k in enumerate(big):
    mod = base + letters[i]
    nm = 'k21Runs27_%d%s' % (K, letters[i])
    v = res[k]
    body = HEAD % (K, 'public import Erdos64.Planar.Top.R3TdxAt', K, ', part %s' % letters[i],
                   'The run of the class (o, a) = (%d, %d): %d leaves (%d of them `t1f`), checked by `decide +kernel`.'
                   % (k[0], k[1], v['nl'], v['nt1f']))
    body += 'set_option maxRecDepth 8000 in\ndef %s : List R3P.ORun := [\n  %s]\n\n' % (nm, v['text'])
    body += 'theorem %s_ok : (%s).all (R3P.oRunChk 27 27) = true := by decide +kernel\n\n' % (nm, nm)
    body += TAIL + '#print axioms Erdos64.Planar.Top.K21.%s_ok\n' % nm
    open('%s/%s.lean' % (topdir, mod), 'w').write(body)
    partnames.append((mod, nm))
    print(mod, k, v['nl'], 'leaves', len(body), 'bytes', body.count('\n'), 'lines')
rest = [res[k] for k in sorted(res) if k not in big]
groups, cur, curl = [], [], 0
for v in rest:
    if cur and curl + v['nl'] > GSIZE:
        groups.append(cur)
        cur, curl = [], 0
    cur.append(v['text'])
    curl += v['nl']
if cur:
    groups.append(cur)
nm = 'k21Runs27_%d' % K
imports = '\n'.join('public import Erdos64.Planar.Top.%s' % m for m, _ in partnames)
tot = sum(v['nl'] for v in res.values())
nt1f = sum(v['nt1f'] for v in res.values())
body = HEAD % (K, imports, K, '',
               '%d direct runs (every overlapping class at length %d that is not rigid), %d leaves (%d of them `t1f`),\n'
               'checked by `decide +kernel` (the runs %s in the part modules). The `RCert` runs are checked with\n'
               '`ac = false` and enter through `R3P.r_pairAt_of_runs` (`Top/R3TdxAt.lean`).' % (
                   len(res), K, tot, nt1f, ', '.join('(%d, %d)' % k for k in big)))
gl = []
for gi, gg in enumerate(groups, 1):
    g = '%s_g%02d' % (nm, gi)
    gl.append(g)
    body += 'set_option maxRecDepth 8000 in\ndef %s : List R3P.ORun := [\n  %s]\n\n' % (g, ',\n  '.join(gg))
    body += 'theorem %s_ok : (%s).all (R3P.oRunChk 27 27) = true := by decide +kernel\n\n' % (g, g)
allp = [p for _, p in partnames] + gl
body += 'def %s : List R3P.ORun := %s\n\n' % (nm, ' ++ '.join(allp))
body += 'theorem %s_ok : (%s).all (R3P.oRunChk 27 27) = true := by\n  simp only [%s, List.all_append, %s]\n\n' % (
    nm, nm, nm, ', '.join([x + '_ok' for x in allp] + ['Bool.and_self']))
body += 'theorem %s_cov : R3P.oCoverAt 27 27 %d %s = true := by decide +kernel\n\n' % (nm, K, nm)
body += 'theorem k21_dat27_%d : ctcPairData 27 27 = true := by decide +kernel\n\n' % K
body += ('/-- **The pair (27,27) at face length %d.** -/\n'
         'theorem k21_pair27_%d (H : HK.HKData G) : Brg.TdxPairAt H %d 27 27 :=\n'
         '  R3P.r_pairAt_of_runs H %d 27 27 %s %s_ok %s_cov k21_dat27_%d (by norm_num)\n\n') % (
    K, K, K, K, nm, nm, nm, K)
body += TAIL + '#print axioms Erdos64.Planar.Top.K21.k21_pair27_%d\n' % K
open('%s/%s.lean' % (topdir, base), 'w').write(body)
print(base, len(rest), 'runs', len(groups), 'groups', sum(v['nl'] for v in rest), 'leaves', len(body), 'bytes',
      body.count('\n'), 'lines')
