"""TDX production generator for core v6 (mirror rigidity): as tdx_pairgen6.py, and for a diagonal pair of a key with
mirror data the mixed orientations at placement 0 are exempt. Usage: tdx_pairgen7.py OUTDIR TAG k1,k2 ..."""
import sys, json, time
TDX = '/private/tmp/claude-501/-Users-janis-klaise-git-collatz/39a370fc-91a0-42cb-9c28-f0b2dc2d6cbf/scratchpad/tdx'
_REAL_ARGV7 = list(sys.argv)
sys.argv = ['x', '1', '1', '/dev/null']
exec(open(TDX + '/tdx_pairgen6.py').read().rsplit("if __name__ == '__main__':", 1)[0])
sys.argv = _REAL_ARGV7
MIR = {1, 3, 4, 5, 7, 16, 17, 18, 32, 35}

def gen7(k1, k2):
    m1, m2 = len(em.T[k1]['path']), len(em.T[k2]['path'])
    ex = lambda o, a: k1 == k2 and a == 0 and (o in (0, 3) or (o in (1, 2) and k1 in MIR))
    runs, unresolved, deltas, open_direct = {}, [], [], []
    for o in range(4):
        reqs = []
        for a in range(m1):
            if ex(o, a):
                continue
            reqs.append(('a', a, E1(m1, m2, a), 0))
        for r in range(1, m2):
            reqs.append(('r', r, E2(m1, m2, r), r))
        for (kind, x, E, r) in reqs:
            found = None
            for d in range(DCAP):
                K = E + d + 3 + r
                ap = x if kind == 'a' else E + d + 3
                if (o, K, ap) in runs and runs[(o, K, ap)][2] == 'S':
                    found = d
                    break
                res = try_emit(k1, k2, o, K, ap, 'S')
                if res is not None:
                    runs[(o, K, ap)] = res
                    found = d
                    break
            if found is None:
                unresolved.append((o, kind, x))
            else:
                deltas.append(found)
    dmax = m1 + m2 + 1 + (max(deltas) if deltas else 0)
    for o in range(4):
        for K in range(max(3, m1, m2), dmax + 1):
            for a in range(K):
                if not (a < m1 or K < a + m2) or ex(o, a) or (o, K, a) in runs:
                    continue
                res = try_emit(k1, k2, o, K, a, 'D')
                if res is None:
                    open_direct.append((o, K, a))
                else:
                    runs[(o, K, a)] = res
    return [runs[k] for k in sorted(runs)], dmax, unresolved, open_direct

gen = gen7

def main7():
    main6()
    st = json.load(open('%s/status_%s.json' % (sys.argv[1], sys.argv[2])))
    for k, v in st.items():
        for m in v.get('modules', []):
            p = '%s/%s.lean' % (sys.argv[1], m)
            s = open(p).read()
            s = s.replace('TdxPairCore5', 'TdxPairCore6').replace('tdxCoverS5', 'tdxCoverS6').replace(
                'tdxCoverD3', 'tdxCoverD6').replace('tdx_pairOK_of_runs5', 'tdx_pairOK_of_runs6').replace(
                'tdx_pairgen6.py', 'tdx_pairgen7.py')
            open(p, 'w').write(s)

if __name__ == '__main__':
    main7()
