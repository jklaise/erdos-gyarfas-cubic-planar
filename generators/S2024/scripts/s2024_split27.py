"""S2024: write the (27,27) modules at one length K, split so that each module holds at most one big run.
Usage: s2024_split27.py K IN.pkl TOPDIR BASE o,a [o,a ...]
Writes TOPDIR/<BASE>a.lean, <BASE>b.lean, ... (one per listed run: def + _ok by decide +kernel) and TOPDIR/<BASE>.lean
(the other runs in groups of at most 400 leaves, the full list, the cover, s2024_pair27_K). Namespace
Erdos64.Planar.Top.S2024, all names tagged with K. Runs from S14's pickles (s14_ctc27.py, CTC generator mode D)."""
import sys, pickle
K, pin, topdir, base = int(sys.argv[1]), sys.argv[2], sys.argv[3], sys.argv[4]
big = [tuple(int(x) for x in s.split(',')) for s in sys.argv[5:]]
res = pickle.load(open(pin, 'rb'))
assert all(v is not None for v in res.values())
for k in big:
    assert k in res
GSIZE = 400
HEAD = '''/-
Erdős Problem 64 for cubic planar graphs: the pair (27,27) at face length %d (agent S2024, 2026-12-02; CCert runs of
the CTC generator `CTC/scripts/ctc_pairgen.py`, mode D, driven by `fullproof/lean/S14/scripts/s14_ctc27.py`, written
by `fullproof/lean/S2024/scripts/s2024_split27.py`).
-/
module

%s

/-!
# The pair (27,27) at face length %d%s

%s
-/

@[expose] public section

namespace Erdos64.Planar.Top.S2024

open SimpleGraph Finset Erdos64.Planar HK.S3 HK.S3.Tree

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

'''
TAIL = 'end Erdos64.Planar.Top.S2024\n\nend\n\n'
letters = 'abcdefgh'
partnames = []
for i, k in enumerate(big):
    mod = base + letters[i]
    nm = 's2024Runs27_%d%s' % (K, letters[i])
    nl, text, mode, t = res[k]
    body = HEAD % (K, 'public import Erdos64.Planar.Top.S14CtcAt', K, ', part %s' % letters[i],
                   'The run of the class (o, a) = (%d, %d): %d leaves, checked by `decide +kernel`.' % (k[0], k[1], nl))
    body += 'set_option maxRecDepth 8000 in\ndef %s : List CRun := [\n  %s]\n\n' % (nm, text)
    body += 'theorem %s_ok : (%s).all (ctcRunChk 27 27) = true := by decide +kernel\n\n' % (nm, nm)
    body += TAIL + '#print axioms Erdos64.Planar.Top.S2024.%s_ok\n' % nm
    open('%s/%s.lean' % (topdir, mod), 'w').write(body)
    partnames.append((mod, nm))
    print(mod, k, nl, 'leaves', len(body), 'bytes')
rest = [res[k] for k in sorted(res) if k not in big]
groups, cur, curl = [], [], 0
for nl, text, mode, t in rest:
    if cur and curl + nl > GSIZE:
        groups.append(cur)
        cur, curl = [], 0
    cur.append(text)
    curl += nl
if cur:
    groups.append(cur)
nm = 's2024Runs27_%d' % K
imports = '\n'.join('public import Erdos64.Planar.Top.%s' % m for m, _ in partnames)
tot = sum(v[0] for v in res.values())
body = HEAD % (K, imports, K, '',
               '%d direct runs (every overlapping class at length %d that is not rigid), %d leaves, checked by\n'
               '`decide +kernel` (the runs %s in the part modules). The pair is false at some other lengths\n'
               '(P341: open at 17, 33..49, 65..114), so only the per-length core `S14.ctc_pairAt_of_runs` applies.' % (
                   len(res), K, tot, ', '.join('(%d, %d)' % k for k in big)))
gl = []
for gi, gg in enumerate(groups, 1):
    g = '%s_g%02d' % (nm, gi)
    gl.append(g)
    body += 'set_option maxRecDepth 8000 in\ndef %s : List CRun := [\n  %s]\n\n' % (g, ',\n  '.join(gg))
    body += 'theorem %s_ok : (%s).all (ctcRunChk 27 27) = true := by decide +kernel\n\n' % (g, g)
allp = [p for _, p in partnames] + gl
body += 'def %s : List CRun := %s\n\n' % (nm, ' ++ '.join(allp))
body += 'theorem %s_ok : (%s).all (ctcRunChk 27 27) = true := by\n  simp only [%s, List.all_append, %s]\n\n' % (
    nm, nm, nm, ', '.join([x + '_ok' for x in allp] + ['Bool.and_self']))
body += 'theorem %s_cov : S14.ctcCoverAt 27 27 %d %s = true := by decide +kernel\n\n' % (nm, K, nm)
body += 'theorem s2024_dat27_%d : ctcPairData 27 27 = true := by decide +kernel\n\n' % K
body += ('/-- **The pair (27,27) at face length %d.** -/\n'
         'theorem s2024_pair27_%d (H : HK.HKData G) : Brg.TdxPairAt H %d 27 27 :=\n'
         '  S14.ctc_pairAt_of_runs H %d 27 27 %s %s_ok %s_cov s2024_dat27_%d (by norm_num)\n\n') % (
    K, K, K, K, nm, nm, nm, K)
body += TAIL + '#print axioms Erdos64.Planar.Top.S2024.s2024_pair27_%d\n' % K
open('%s/%s.lean' % (topdir, base), 'w').write(body)
print(base, len(rest), 'runs', len(groups), 'groups', sum(r[0] for r in rest), 'leaves', len(body), 'bytes')
