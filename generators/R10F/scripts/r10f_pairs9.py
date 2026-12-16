"""R10F run 49: pair kills at |f| = N by R3P's generator (read-only), for the cluster pairs of the size-N points.

For each ordered pair (k1, k2): r3p_gen's runs (late order, T1F 1, cheap leaves) over all orientations and P-disjoint
placements; at each accepting (contact-free) complete state the refutation leaves are tried (rleaf_partial, then
rleaf_full). A pair is KILLED when no state stays open and every contact-free state is refuted: then two clusters of
these keys never sit P-disjointly on a face of length N (Lean: R3KillAt through chkTopR_false_pi2, as R10FKill35).
Usage: r10f_pairs9.py N k1,k2 [k1,k2 ...]
"""
import sys
import json
import collections

R3P = '/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/R3P/scripts/r3p_gen.py'
_ARGV_W = list(sys.argv)
exec(open(R3P).read().rsplit("if __name__ == '__main__':", 1)[0])
sys.argv = _ARGV_W

ACC = collections.Counter()


def emit_r(P, st, depth, ncset, stats, opens):
    s, v = P.order[depth]
    cl = g.cands(P, st, s, depth)
    head = 'RCert.node'
    if (s, v) in ncset and P.L >= 4:
        cl = [l for l in cl if l >= P.L]
        stats['nodeF'] += 1
    elif P.L >= 1:
        r = restrict(P, st, s, v, cl)
        if r is not None and len(r[1]) < len(cl):
            head = 'RCert.nodeR %d' % r[0]
            cl = r[1]
            stats['nodeR'] += 1
    kids = []
    for lab in cl:
        st2 = [((s, v), lab)] + st
        full = depth + 1 == len(P.order)
        if full and not shared(P, st2):
            ACC['acc'] += 1
            leaf = rleaf_partial(P, st2)
            if leaf is None:
                try:
                    leaf = rleaf_full(P, st2)
                except Exception:
                    leaf = None
            if leaf is None:
                ACC['acc_open'] += 1
                stats['acc'] += 1
                kids.append('RCert.acc')
            else:
                stats[leaf[0]] += 1
                kids.append(leaf[1])
            continue
        leaf = rleaf_partial(P, st2)
        if leaf is None and full:
            leaf = rleaf_full(P, st2)
            if leaf is None:
                stats['OPEN'] += 1
                opens.append(list(st2))
                kids.append('RCert.open')
                continue
        if leaf is not None:
            stats[leaf[0]] += 1
            kids.append(leaf[1])
            continue
        stats['nodes'] += 1
        if stats['nodes'] > NODECAP[0]:
            raise Budget()
        kids.append(emit_r(P, st2, depth + 1, ncset, stats, opens))
    return ('N', head, (s, v), list(cl), kids)


def main():
    n = int(sys.argv[1])
    LEAF_ORDER[0] = 'cheap'
    T1F_PARTIAL[0] = True
    for pr in sys.argv[2:]:
        k1, k2 = map(int, pr.split(','))
        ACC.clear()
        m1, m2 = len(em.T[k1]['path']), len(em.T[k2]['path'])
        tot = collections.Counter()
        nruns = 0
        leaves = 0
        for o in range(4):
            for a in range(m1, n - m2 + 1):
                r = run_r3(k1, k2, o, n, a, 'late')
                tot.update(r['stats'])
                nruns += 1
                leaves += r["leaves"]
        opn = tot.get('OPEN', 0)
        verdict = 'KILL' if opn == 0 and ACC['acc_open'] == 0 else 'ALIVE'
        print(json.dumps({'pair': [k1, k2], 'n': n, 'runs': nruns, 'leaves': leaves, 'open': opn, 'acc': ACC['acc'],
                          'acc_unrefuted': ACC['acc_open'], 'verdict': verdict}), flush=True)


main()
