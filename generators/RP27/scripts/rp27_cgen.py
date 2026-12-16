"""RP27 class runs (Step 3): R3P's exact R3 runs (R3P/scripts/r3p_gen.py run_r3, read only, exec'd up to its main),
with t1f also at partial states (R3P's T1F_PARTIAL flag; RCert.t1f is sound at any good state), for one ordered key
pair at one face length n, at every orientation o < 4 and every P-disjoint placement a. The OPEN states (complete
states with a label >= n used by both sides and no refutation leaf) become the class states of the pair at n.
Output: OUTDIR/crun_<k1>_<k2>_n<n>.pkl (list of run dicts of run_r3; 'opens' in DFS order) and a JSON summary line.
Usage: rp27_cgen.py OUTDIR N K1 K2"""
import sys, os, json, time, pickle, collections
R3G = '/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/R3P/scripts/r3p_gen.py'
_ARGV_RP = list(sys.argv)
sys.argv = ['x']
exec(open(R3G).read().rsplit("if __name__ == '__main__':", 1)[0])
sys.argv = _ARGV_RP


def count_open(t):
    if isinstance(t, str):
        return 1 if t == 'RCert.open' else 0
    return sum(count_open(k) for k in t[4])


def main_c():
    outdir, n, k1, k2 = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
    T1F_PARTIAL[0] = True
    os.makedirs(outdir, exist_ok=True)
    m1, m2 = len(em.T[k1]['path']), len(em.T[k2]['path'])
    t0 = time.process_time()
    runs = []
    tot = collections.Counter()
    for o in range(4):
        for a in range(m1, n - m2 + 1):
            r = run_r3(k1, k2, o, n, a, 'late')
            assert count_open(r['tree']) == len(r['opens']), ('open count', o, a)
            runs.append(r)
            tot.update(r['stats'])
    rec = {'pair': [k1, k2], 'n': n, 'runs': len(runs), 'leaves': sum(r['leaves'] for r in runs),
           'max_run_leaves': max(r['leaves'] for r in runs), 'classes': sum(len(r['opens']) for r in runs),
           'kinds': dict(tot), 'cpu_s': round(time.process_time() - t0, 1)}
    pickle.dump(runs, open(os.path.join(outdir, 'crun_%d_%d_n%d.pkl' % (k1, k2, n)), 'wb'))
    print(json.dumps(rec), flush=True)


main_c()
