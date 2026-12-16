"""S14: direct CTC runs (mode 'D') for the pair (27,27) at one face length K, with the CTC generator
`CTC/scripts/ctc_pairgen.py` (read only, exec'd, as P2525's p2525_gen.py does).
Usage: s14_ctc27.py K OUT.pkl"""
import sys, os, json, time, re, collections, pickle
CTCS = '/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/CTC/scripts/'
_ARGV_P = list(sys.argv)
sys.argv = ['x']
exec(open(CTCS + 'ctc_pairgen.py').read().rsplit("if __name__ == '__main__':", 1)[0])
sys.argv = _ARGV_P
LV2.BUDGET = 200000
K = int(sys.argv[1])
out = sys.argv[2]
k1 = k2 = 27
m1 = m2 = len(em.T[27]['path'])
res = {}
t0 = time.time()
for o in range(4):
    for a in range(K):
        if not (a < m1 or K < a + m2):
            continue
        if rig(k1, k2, o, a):
            print(o, a, 'rig', flush=True)
            continue
        r = try_emit_c(k1, k2, o, K, a, 'D')
        res[(o, a)] = r
        print(o, a, None if r is None else r[0], round(time.time() - t0, 1), flush=True)
pickle.dump(res, open(out, 'wb'))
print('runs', len(res), 'unclosed', sum(1 for v in res.values() if v is None),
      'leaves', sum(v[0] for v in res.values() if v is not None), 'time', round(time.time() - t0, 1))
