"""TDX production generator for core v5: as tdx_pairgen5.py (module split), but the shortened classes also allow the
T4 leaf (xOK3). Usage: tdx_pairgen6.py OUTDIR TAG k1,k2 [k1,k2 ...]"""
import sys, json, time, os
TDX = '/private/tmp/claude-501/-Users-janis-klaise-git-collatz/39a370fc-91a0-42cb-9c28-f0b2dc2d6cbf/scratchpad/tdx'
_REAL_ARGV6 = list(sys.argv)
sys.argv = ['x', '1', '1', '/dev/null']
exec(open(TDX + '/tdx_pairgen5.py').read().rsplit("if __name__ == '__main__':", 1)[0])
sys.argv = _REAL_ARGV6
_surv5 = survivor

def survivor(P, st, mode):
    res = _surv5(P, st, mode)
    if res is not None or mode != 'S':
        return res
    t = t4_text(P, st)
    if t is not None:
        return ('t4', t)
    return None

def main6():
    outdir, tag = sys.argv[1], sys.argv[2]
    status = {}
    for pr in sys.argv[3:]:
        k1, k2 = map(int, pr.split(','))
        t0 = time.time()
        rl, dmax, unres, opend = gen(k1, k2)
        rec = {'secs': round(time.time() - t0, 1), 'runs': len(rl), 'leaves': sum(r[0] for r in rl), 'dmax': dmax}
        if unres or opend:
            rec['skip'] = {'unresolved': unres, 'open_direct': opend}
        else:
            mods, ng = write_pair(k1, k2, rl, dmax, outdir)
            for m in mods:
                p = '%s/%s.lean' % (outdir, m)
                s = open(p).read()
                s = s.replace('TdxPairCore4', 'TdxPairCore5').replace('tdxCoverS4', 'tdxCoverS5').replace(
                    'tdx_pairOK_of_runs4', 'tdx_pairOK_of_runs5').replace('tdx_pairgen5.py', 'tdx_pairgen6.py')
                open(p, 'w').write(s)
            rec['modules'] = mods
            rec['groups'] = ng
        status['%d,%d' % (k1, k2)] = rec
        json.dump(status, open('%s/status_%s.json' % (outdir, tag), 'w'))
    print('done', len(status))

if __name__ == '__main__':
    main6()
