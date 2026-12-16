"""TDX pilot v4: as tdx_pairgen3.py, but the shortened classes also allow sub1 and h22 without face 0 (xOK2), for
tdx_pairOK_of_runs4. Usage: tdx_pairgen4.py k1 k2 OUT.lean [GROUPSIZE] [DCAP]"""
import sys
TDX = '/private/tmp/claude-501/-Users-janis-klaise-git-collatz/39a370fc-91a0-42cb-9c28-f0b2dc2d6cbf/scratchpad/tdx'
_REAL_ARGV4 = list(sys.argv)
sys.argv = ['x', '1', '1', '/dev/null']
exec(open(TDX + '/tdx_pairgen3.py').read().rsplit("if __name__ == '__main__':", 1)[0])
sys.argv = _REAL_ARGV4
_surv_old = survivor

def survivor(P, st, mode):
    if mode != 'S':
        return _surv_old(P, st, mode)
    w = em.sub_witness(P, st)
    if w is not None:
        cov, i0 = w
        return ('sub', 'XCert.sub [%s] %d' % (', '.join('(%d, %d, %d, %d)' % t for t in cov), i0))
    w = em.sub1_witness(P, st)
    if w is not None:
        cov, i0 = w
        return ('sub1', 'XCert.sub1 [%s] %d' % (', '.join('(%d, %d, %d, %d)' % t for t in cov), i0))
    w = cs.t22_cluster(P, st)
    if w is not None:
        m, idx = w
        if 0 not in idx:
            return ('h22', 'XCert.h22 %d [%s]' % (m, ', '.join(str(i) for i in idx)))
    return None

def main4():
    import io, contextlib
    k1, k2, out = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
    buf = io.StringIO()
    main()
    # rewrite the Lean text for core v4
    try:
        s = open(out).read()
        s = s.replace('TdxPairCore3', 'TdxPairCore4').replace('tdxCoverS3', 'tdxCoverS4').replace('tdx_pairOK_of_runs3', 'tdx_pairOK_of_runs4').replace('tdx_pairgen3.py', 'tdx_pairgen4.py')
        open(out, 'w').write(s)
    except FileNotFoundError:
        pass

if __name__ == '__main__':
    main4()
