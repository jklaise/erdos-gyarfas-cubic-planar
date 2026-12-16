"""CTC generator for the contact core (ctc_pairOK_of_runs, CtcCore.lean). For each sorted key pair k1 <= k2 it emits
the runs as CCert trees and writes Lean modules into OUTDIR.

Runs:
* shortened classes (mode 'S', cOK leaf kinds = core v5 kinds plus DL): for each orientation o and each class
  (a < m1, or the wrap r in 1..m2-1) the smallest widening delta < DCAP such that the runs at every
  t = 0 .. 4c close (K = E + delta + 3 + r + t, placement a or E + delta + 3 + t);
* direct classes (mode 'D', every leaf kind): every K in [max(3, m1, m2), Dmax], every overlapping placement,
  Dmax = m1 + m2 + 1 + max delta.
Trees: decision order 'late' (contact candidates after all other vertices of both clusters, BFS order inside);
a node of a vertex with a row witness has only the labels >= L when L >= 4 (the run's no-contact list);
a candidate vertex gets a restricted node (nodeR) at the face that leaves the fewest children, when valid.
Usage: ctc_pairgen.py OUTDIR TAG T1BUDGET [--deadline S] [--paircap S] [--cpucap S] [--maxrss GB] [--psize N]
       [--pbytes B] k1,k2 [k1,k2 ...]
--cpucap: CPU-time cap per pair (the idle manager pauses the process, so wall time is not run time).
--maxrss: the process stops itself (exit 3, status 'memstop') when its peak RSS passes this many GB.
(pairs already in OUTDIR/status_TAG.json are skipped)"""
import sys, json, time, os, re, collections
LGI = '/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/R3P/engine/lgi'
_ARGV = list(sys.argv)
sys.argv = ['x', '/dev/null', 'gen', '3000']
exec(open(LGI + '/lgi_pairgen_y.py').read().rsplit("if __name__ == '__main__':", 1)[0])
sys.argv = _ARGV

CTF = {22: [3], 23: [3], 24: [3], 36: [3], 27: [4], 26: [3, 4], 25: [3, 4, 5]}
MIRKEYS = {1, 3, 4, 5, 7, 16, 17, 18, 32, 35, 22, 25, 26, 36}
DCAP = 7
GSIZE, PSIZE = 400, 4000
PBYTES = [10 ** 9]
GRUNS = [10 ** 9]   # at most this many runs per decide +kernel group


def ctcC(k):
    return len(CTF.get(k, []))


def rig(k1, k2, o, a):
    return k1 == k2 and a == 0 and (o in (0, 3) or (o in (1, 2) and k1 in MIRKEYS))


def lab_of(st, s, v):
    for key, lab in st:
        if key == (s, v):
            return lab
    return None


def path_of(P, s):
    return P.path1 if s == 1 else P.path2


def row_wits(P):
    """nc list: ((s, v), (i, t)) for every non-path vertex with a row witness (first face index, first t)."""
    out = []
    for s in (1, 2):
        path = path_of(P, s)
        n = P.n1 if s == 1 else P.n2
        for v in range(n):
            if v in path:
                continue
            w = None
            for i, (si, F) in enumerate(P.faces):
                if si != s or v not in F:
                    continue
                for t in range(len(path) - 1):
                    if path[t] in F and path[t + 1] in F:
                        w = (i, t)
                        break
                if w:
                    break
            if w:
                out.append(((s, v), w))
    return out


def late_order(P, ncset):
    c1 = [sv for sv in P.order if sv[0] == 1]
    c2 = [sv for sv in P.order if sv[0] == 2]
    isc = lambda sv: sv not in ncset
    return [sv for sv in c1 if not isc(sv)] + [sv for sv in c2 if not isc(sv)] + \
        [sv for sv in c1 if isc(sv)] + [sv for sv in c2 if isc(sv)]


def restrict(P, st, s, v, cl):
    """nodeR: (face index, kid labels) with the fewest kids, or None. Exactly the Lean ctcROK / ctcCandsR."""
    L = P.L
    best = None
    for i, (si, F) in enumerate(P.faces):
        if si != s or si == 0 or v not in F:
            continue
        labs = [lab_of(st, s, u) for u in F]
        onf = [m for m in labs if m is not None and m < L]
        alldec = all((u == v) or (lab_of(st, s, u) is not None) for u in F)
        if not onf and not alldec:
            continue
        allowed = set()
        for m in onf:
            allowed.add((m + 1) % L)
            allowed |= {l for l in range(L) if m == (l + 1) % L}
        kids = [l for l in cl if l >= L or l in allowed]
        if best is None or len(kids) < len(best[1]):
            best = (i, kids)
    return best


def leaf_text(leaf):
    kind, text = leaf
    if kind == 'leaf':
        return 'CCert.x (XCert.leaf (%s))' % text
    return 'CCert.x (%s)' % text


def surv_text(surv):
    kind, text = surv
    if kind == 'dl':
        return text.replace('YCert.dl', 'CCert.dl')
    return 'CCert.x (%s)' % text


LEAFRE = r'(Cert\.m2|Cert\.t3|Cert\.l13|XCert\.t1|XCert\.sub1|XCert\.sub|XCert\.h22|XCert\.h231|XCert\.h232|XCert\.h233|XCert\.h234|XCert\.t4|CCert\.dl)\b'


PAIRCAP = [None]
CPUCAP = [None]
MAXRSS = [None]
NCALL = [0]


class PairTimeout(Exception):
    pass


class MemStop(Exception):
    pass


def emit_c(P, st, depth, mode, ncset, stats):
    if PAIRCAP[0] is not None and time.time() > PAIRCAP[0]:
        raise PairTimeout()
    NCALL[0] += 1
    if NCALL[0] % 200 == 0:
        if CPUCAP[0] is not None and time.process_time() > CPUCAP[0]:
            raise PairTimeout()
        if MAXRSS[0] is not None:
            import resource
            if resource.getrusage(resource.RUSAGE_SELF).ru_maxrss > MAXRSS[0]:
                raise MemStop()
    s, v = P.order[depth]
    cl = g.cands(P, st, s, depth)
    head = 'CCert.node'
    if (s, v) in ncset and P.L >= 4:
        cl = [l for l in cl if l >= P.L]
        stats['nodeF'] += 1
    elif P.L >= 1:
        r = restrict(P, st, s, v, cl)
        if r is not None and len(r[1]) < len(cl):
            head = 'CCert.nodeR %d' % r[0]
            cl = r[1]
            stats['nodeR'] += 1
    kids = []
    for lab in cl:
        st2 = [((s, v), lab)] + st
        leaf = em.partial_leaf(P, st2, 2)
        if leaf is not None:
            stats[leaf[0]] += 1
            kids.append(leaf_text(leaf))
            continue
        if depth + 1 == len(P.order):
            surv = survivor(P, st2, mode)
            if surv is None:
                raise Unclosed()
            stats[surv[0]] += 1
            kids.append(surv_text(surv))
            continue
        stats['nodes'] += 1
        kids.append(emit_c(P, st2, depth + 1, mode, ncset, stats))
    return '%s [%s]' % (head, ', '.join(kids))


def tree_c(P, mode, ncset, stats):
    st0 = g.init_state(P)
    root = em.partial_leaf(P, st0, 2)
    if root is not None:
        stats['root_' + root[0]] += 1
        return leaf_text(root)
    if not P.order:
        surv = survivor(P, st0, mode)
        if surv is None:
            raise Unclosed()
        return surv_text(surv)
    stats['nodes'] += 1
    return emit_c(P, st0, 0, mode, ncset, stats)


def try_emit_c(k1, k2, o, K, a, mode):
    set_mode(mode)
    P = em.mkP(k1, k2, OO[o], K, a)
    nc = row_wits(P)
    ncset = set(sv for sv, _ in nc)
    P.order = late_order(P, ncset)
    stats = collections.Counter()
    try:
        t = tree_c(P, mode, ncset, stats)
    except Unclosed:
        return None
    order = ', '.join('(%d, %d)' % sv for sv in P.order)
    nct = ', '.join('((%d, %d), (%d, %d))' % (sv[0], sv[1], w[0], w[1]) for sv, w in nc)
    nl = len(re.findall(LEAFRE, t))
    return (nl, '⟨%d, %d, %d, [%s], [%s], %s⟩' % (o, K, a, order, nct, t), mode, t)


def gen_c(k1, k2):
    m1, m2 = len(em.T[k1]['path']), len(em.T[k2]['path'])
    c = ctcC(k1) + ctcC(k2)
    runs, unresolved, deltas, open_direct = {}, [], [], []
    for o in range(4):
        reqs = []
        for a in range(m1):
            if rig(k1, k2, o, a):
                continue
            reqs.append(('a', a, E1(m1, m2, a), 0))
        for r in range(1, m2):
            reqs.append(('r', r, E2(m1, m2, r), r))
        for (kind, x, E, r) in reqs:
            found = None
            for d in range(DCAP):
                ok = True
                new = {}
                for t in range(4 * c + 1):
                    K = E + d + 3 + r + t
                    ap = x if kind == 'a' else E + d + 3 + t
                    if (o, K, ap) in runs and runs[(o, K, ap)][2] == 'S':
                        continue
                    res = try_emit_c(k1, k2, o, K, ap, 'S')
                    if res is None:
                        ok = False
                        break
                    new[(o, K, ap)] = res
                if ok:
                    runs.update(new)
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
                if not (a < m1 or K < a + m2):
                    continue
                if rig(k1, k2, o, a):
                    continue
                if (o, K, a) in runs:
                    continue
                res = try_emit_c(k1, k2, o, K, a, 'D')
                if res is None:
                    open_direct.append((o, K, a))
                else:
                    runs[(o, K, a)] = res
    return [runs[k] for k in sorted(runs)], dmax, unresolved, open_direct


HEADC = '''/-
Erdős Problem 64 for cubic planar graphs: the pair (%d,%d)%s (Track CTC, CCert runs, generated by
`CTC/scripts/ctc_pairgen.py`).
-/
module

%s

@[expose] public section

namespace Erdos64.Planar.HK.S3.Tree

open SimpleGraph Finset Erdos64.Planar Erdos64.Planar.HK.S3

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
'''


def write_pair_c(k1, k2, rl, dmax, outdir):
    nm = 'ctcZ_%d_%d' % (k1, k2)
    groups, cur, curl = [], [], 0
    for nl, text, mode, t in rl:
        if cur and (curl + nl > GSIZE or len(cur) >= GRUNS[0]):
            groups.append((cur, curl))
            cur, curl = [], 0
        cur.append(text)
        curl += nl
    if cur:
        groups.append((cur, curl))
    parts, cur, curl, curb = [], [], 0, 0
    for gi, (gg, gl) in enumerate(groups, 1):
        gb = sum(len(x) for x in gg)
        if cur and (curl + gl > PSIZE or curb + gb > PBYTES[0]):
            parts.append(cur)
            cur, curl, curb = [], 0, 0
        cur.append((gi, gg))
        curl += gl
        curb += gb
    if cur:
        parts.append(cur)

    def group_text(gi, gg):
        return ('set_option maxRecDepth 8000 in\ndef %s_g%03d : List CRun := [\n  %s]\n\n' % (nm, gi, ',\n  '.join(gg)) +
                'theorem %s_g%03d_ok : (%s_g%03d).all (ctcRunChk %d %d) = true := by decide +kernel\n' %
                (nm, gi, nm, gi, k1, k2))
    mods, final_imports = [], []
    single = len(parts) == 1
    core = 'public import Erdos64.Planar.HK.S3.CtcCore'
    if not single:
        for pi, part in enumerate(parts, 1):
            mname = 'CtcZ_%d_%d_p%02d' % (k1, k2, pi)
            body = HEADC % (k1, k2, ', part %d of %d' % (pi, len(parts)), core)
            body += '\n'.join(group_text(gi, gg) for gi, gg in part)
            body += '\nend Erdos64.Planar.HK.S3.Tree\n'
            open('%s/%s.lean' % (outdir, mname), 'w').write(body)
            mods.append(mname)
            final_imports.append('public import Erdos64.Planar.HK.S3.%s' % mname)
    else:
        final_imports.append(core)
    ng = len(groups)
    body = HEADC % (k1, k2, ' for every face length', '\n'.join(final_imports))
    if single:
        body += '\n'.join(group_text(gi, gg) for gi, gg in parts[0])
    gl = ['%s_g%03d' % (nm, gi) for gi in range(1, ng + 1)]
    body += '\ndef %s : List CRun := %s\n\n' % (nm, ' ++ '.join(gl))
    body += 'theorem %s_ok : (%s).all (ctcRunChk %d %d) = true := by\n  simp only [%s, List.all_append, %s]\n\n' % (
        nm, nm, k1, k2, nm, ', '.join([x + '_ok' for x in gl] + ['Bool.and_self']))
    body += 'theorem %s_covD : ctcCoverD %d %d %d %s = true := by decide +kernel\n\n' % (nm, k1, k2, dmax, nm)
    body += 'theorem %s_covS : ctcCoverS %d %d %d %s = true := by decide +kernel\n\n' % (nm, k1, k2, dmax, nm)
    body += 'theorem %s_dat : ctcPairData %d %d = true := by decide +kernel\n\n' % (nm, k1, k2)
    body += ('/-- **The pair (%d,%d)** for every face length. -/\n'
             'theorem ctc_pairZ_%d_%d (H : HK.HKData G) (Lmin : ℕ) : TdxPairOK H Lmin %d %d :=\n'
             '  ctc_pairOK_of_runs H Lmin %d %d %d %s %s_ok %s_covD %s_covS %s_dat (by decide) (by decide)\n\n') % (
        k1, k2, k1, k2, k1, k2, k1, k2, dmax, nm, nm, nm, nm, nm)
    body += '#print axioms ctc_pairZ_%d_%d\n\nend Erdos64.Planar.HK.S3.Tree\n' % (k1, k2)
    fname = 'CtcZ_%d_%d' % (k1, k2)
    open('%s/%s.lean' % (outdir, fname), 'w').write(body)
    mods.append(fname)
    return mods, ng


def main_c():
    outdir, tag, budget = sys.argv[1], sys.argv[2], int(sys.argv[3])
    args = sys.argv[4:]
    deadline, paircap, cpucap = None, None, None
    while args and args[0].startswith('--'):
        if args[0] == '--deadline':
            deadline = time.time() + float(args[1])
        elif args[0] == '--cpucap':
            cpucap = float(args[1])
        elif args[0] == '--maxrss':
            MAXRSS[0] = int(float(args[1]) * 1e9)
        elif args[0] == '--psize':
            globals()['PSIZE'] = int(args[1])
        elif args[0] == '--pbytes':
            PBYTES[0] = int(args[1])
        elif args[0] == '--paircap':
            paircap = float(args[1])
        args = args[2:]
    LV2.BUDGET = budget
    os.makedirs(outdir, exist_ok=True)
    sp = '%s/status_%s.json' % (outdir, tag)
    status = json.load(open(sp)) if os.path.exists(sp) else {}
    for pr in args:
        if deadline is not None and time.time() > deadline:
            print('deadline reached before', pr, flush=True)
            break
        k1, k2 = map(int, pr.split(','))
        if '%d,%d' % (k1, k2) in status:
            continue
        t0 = time.time()
        PAIRCAP[0] = (t0 + paircap) if paircap is not None else None
        c0 = time.process_time()
        CPUCAP[0] = (c0 + cpucap) if cpucap is not None else None
        try:
            rl, dmax, unres, opend = gen_c(k1, k2)
        except PairTimeout:
            status['%d,%d' % (k1, k2)] = {'timeout': paircap if cpucap is None else cpucap,
                                          'secs': round(time.time() - t0, 1),
                                          'cpu': round(time.process_time() - c0, 1)}
            json.dump(status, open(sp, 'w'), indent=1)
            print(json.dumps({'pair': pr, 'timeout': status['%d,%d' % (k1, k2)]}), flush=True)
            continue
        except MemStop:
            import resource
            status['%d,%d' % (k1, k2)] = {'memstop': resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,
                                          'secs': round(time.time() - t0, 1),
                                          'cpu': round(time.process_time() - c0, 1)}
            json.dump(status, open(sp, 'w'), indent=1)
            print(json.dumps({'pair': pr, 'memstop': status['%d,%d' % (k1, k2)]}), flush=True)
            sys.exit(3)
        kinds = collections.Counter()
        for nl, text, mode, t in rl:
            kinds.update(re.findall(LEAFRE, t))
            kinds['nodeR'] += t.count('CCert.nodeR')
        rec = {'secs': round(time.time() - t0, 1), 'runs': len(rl), 'leaves': sum(r[0] for r in rl), 'dmax': dmax,
               'budget': budget, 'kinds': dict(kinds),
               'leaves_S': sum(r[0] for r in rl if r[2] == 'S'), 'leaves_D': sum(r[0] for r in rl if r[2] == 'D')}
        if unres or opend:
            rec['skip'] = {'unresolved': unres, 'open_direct': opend[:40], 'n_open_direct': len(opend)}
        else:
            mods, ng = write_pair_c(k1, k2, rl, dmax, outdir)
            rec['modules'] = mods
            rec['groups'] = ng
        status['%d,%d' % (k1, k2)] = rec
        json.dump(status, open(sp, 'w'), indent=1)
        print(json.dumps({'pair': pr, **{k: v for k, v in rec.items() if k != 'kinds'}}), flush=True)
    print('done', len(status))


if __name__ == '__main__':
    main_c()
