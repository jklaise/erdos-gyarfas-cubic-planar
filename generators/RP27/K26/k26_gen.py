"""Key-26 no-contact trees (copy of T653/t653_gen.py with the key as a parameter) at |f| = n (default 17) for HK/S4/RP27Off.lean (OffCert): one cluster, realized
in Lean as the pair (c, c) at offset 0 (`pairOf T T n 0 order`, decisions on side 1 only). The Python pair is R3P's
Pair of (24, partner) with side 2 removed, so the leaves reference only f and side-1 faces; candidate lists are
R3P's (`g.cands` with the row no-contact filter), which equal Lean's `ctcCandsN` because side 2 has only f-labels.
Order (K26_ROWFIRST=1, default): the row vertices first (only fresh labels), then the top vertices; with
K26_ROWFIRST=0 the T653 order (tops first). Nodes: nodeR (R3P restrict, as emit_r) when it cuts the list (K26_NODER=1,
default). Leaves: R3P's partial leaves
(t1f also at partial states); at full depth with every non-path label >= n: `OffCert.off`.
Output: JSON with per-orientation trees (structured), order, nc, stats.
Usage: k26_gen.py OUT.pkl [n] [key] [top order, e.g. 15,14,16,13,17]"""
import sys, os, json, pickle, collections
R3G = '/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/R3P/scripts/r3p_gen.py'
_ARGV_RP = list(sys.argv)
sys.argv = ['x']
exec(open(R3G).read().rsplit("if __name__ == '__main__':", 1)[0])
sys.argv = _ARGV_RP


USE_R = [os.environ.get('K26_NODER', '1') == '1']


def all_off(P, st):
    lab = {sv[1]: l for sv, l in st if sv[0] == 1}
    return all((v in P.path1) or (v in lab and lab[v] >= P.L) for v in range(P.n1))


def emit_off(P, st, depth, ncset, stats):
    s, v = P.order[depth]
    cl = g.cands(P, st, s, depth)
    head = 'OffCert.node'
    if (s, v) in ncset and P.L >= 4:
        cl = [l for l in cl if l >= P.L]
    elif P.L >= 1 and USE_R[0]:
        r = restrict(P, st, s, v, cl)
        if r is not None and len(r[1]) < len(cl):
            head = 'OffCert.nodeR %d' % r[0]
            cl = r[1]
            stats['nodeR'] += 1
    kids = []
    for lab in cl:
        st2 = [((s, v), lab)] + st
        full = depth + 1 == len(P.order)
        if full and all_off(P, st2):
            stats['off'] += 1
            kids.append('OffCert.off')
            continue
        leaf = rleaf_partial(P, st2)
        if leaf is not None:
            stats[leaf[0]] += 1
            kids.append('OffCert.r (%s)' % leaf[1])
            continue
        if full:
            stats['OPEN'] += 1
            kids.append('OPEN')
            continue
        stats['nodes'] += 1
        kids.append(emit_off(P, st2, depth + 1, ncset, stats))
    return ('N', head, (s, v), list(cl), kids)


def main():
    out = sys.argv[1]
    n = int(sys.argv[2]) if len(sys.argv) > 2 else 17
    key = int(sys.argv[3]) if len(sys.argv) > 3 else 26
    T1F_PARTIAL[0] = True
    res = []
    for o in (0, 2):
        P = em.mkP(key, 2, OO[o], n, 6)
        P.n2 = 0
        P.faces2 = []
        P.path2 = []
        P.faces = [P.faces[0]] + [x for x in P.faces[1:] if x[0] == 1]
        P.a = 0
        nc = [e for e in row_wits(P) if e[0][0] == 1]
        ncset = set(sv for sv, _ in nc)
        nonpath = [v for v in range(P.n1) if v not in P.path1]
        tops = [v for v in nonpath if (1, v) not in ncset]
        if len(sys.argv) > 4:
            tord = [int(x) for x in sys.argv[4].split(',')]
            assert sorted(tord) == sorted(tops), (tord, tops)
            tops = tord
        if os.environ.get('K26_ROWFIRST', '1') == '1':
            P.order = [(1, v) for v in nonpath if v not in tops] + [(1, v) for v in tops]
        else:
            P.order = [(1, v) for v in tops] + [(1, v) for v in nonpath if v not in tops]
        stats = collections.Counter()
        st0 = g.init_state(P)
        tree = emit_off(P, st0, 0, ncset, stats)
        leaves = sum(c for k, c in stats.items() if k not in ('nodes', 'nodeR'))
        rec = {'o': o, 'side1': OO[o][0], 'n1': P.n1, 'path1': list(P.path1), 'tops': tops,
               'order': ', '.join('(%d, %d)' % sv for sv in P.order),
               'nc': ', '.join('((%d, %d), (%d, %d))' % (sv[0], sv[1], w[0], w[1]) for sv, w in nc),
               'tree': tree, 'stats': dict(stats), 'leaves': leaves}
        res.append(rec)
        print(json.dumps({k: rec[k] for k in ('o', 'side1', 'n1', 'path1', 'tops', 'stats', 'leaves')}), flush=True)
    pickle.dump(res, open(out, 'wb'))


main()
