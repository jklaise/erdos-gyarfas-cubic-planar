"""T54M Step 2 (risk audit, COMPUTED): the driver table uW in the other routes.

Part A: U_k(v) = max of the driver bound tabW (T54M windows, L72 end windows) over the allowed clamped end lengths
        with exactly v of the two end faces of length 10 (v = 0, 1, 2), both orientations; None if impossible.
Part B: I-72 (faces >= 72): max over allowed ends of tabW + wv(x0) + wv(xk) against 17/18 |P| (L72's FinP with tabW).
Part C: sizes 25..71: MROW2's R10 IP (mrow2_ip_r10cls, form w0 with the overlap classes, the plan) with every item's
        u_v replaced by the driver value U_k(v) of its key (class items: sums over the members). Slack per size;
        for failing sizes the minimal sets of keys whose items must be restored to the listed values, and the room.
Writes wd/s6_audit.json."""
import itertools
import json
import sys
import time
from fractions import Fraction as F

sys.path.insert(0, "/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/R10D")
sys.path.insert(0, "/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/L72/scripts")
sys.path.insert(0, "/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/T54M/scripts")
sys.path.insert(0, "/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/MROW2/scripts")
import gen_keys as G  # noqa: E402 (L72 mirror)
import gen_t54m as W  # noqa: E402 (T54M mirror)
from types_parse import oriented_types  # noqa: E402
import mrow2_ip_r10cls as MR  # noqa: E402 (main-guarded)
from r10d_full import TYPEKEY, uv_B  # noqa: E402
from r10d_dp import base_items, SIZES  # noqa: E402

E = F(1, 3)
OUT = "/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/T54M/wd/s6_audit.json"


def per_type(t):
    rs, sf, o4, w0, wk = G.data(t, False)
    wn = W.wflags(rs)
    p = len(rs) + 1
    best = {0: None, 1: None, 2: None}
    b72 = None
    for a in range(3, 12):
        for b in range(3, 12):
            if not W.allowW(rs, wn, w0, wk, a, b):
                continue
            v = W.tabW(rs, p, sf, o4, wn, a, b)
            nv = (a == 10) + (b == 10)
            if best[nv] is None or v > best[nv][0]:
                best[nv] = (v, a, b)
            w = v + G.wv(a) + G.wv(b)
            if b72 is None or w > b72[0]:
                b72 = (w, a, b, v)
    return best, b72, p


def partA():
    T = {d['key']: d for d in oriented_types()}
    U, I72 = {}, {}
    for k in range(1, 37):
        res = [per_type(T['hk%02d%s' % (k, m)]) for m in ('', 'm')]
        U[k] = {}
        for v in (0, 1, 2):
            vals = [r[0][v] for r in res if r[0][v] is not None]
            U[k][v] = max(vals) if vals else None
        w = max((r[1] for r in res), key=lambda x: x[0])
        p = res[0][2]
        I72[k] = (w, p)
    return U, I72


def items_W(f, with_cls, Uk, restore=()):
    """mrow2 items() with u_v of each item := driver value of its key (restore: keys kept at the listed values)."""
    uv = uv_B()
    vm = dict(MR.OTHER)
    if f not in (33, 34, 35):
        vm.update(MR.K5)
    its = []
    for b in base_items():
        p = b['p']
        key = int(TYPEKEY[b['name']][2:])
        for v in range(vm.get(b['name'], 0) + 1):
            if key in restore:
                uu = uv[b['name']][v]
            else:
                x = Uk[key][v]
                uu = None if x is None else x[0]
            if uu is None:
                continue
            its.append(dict(name='%s_v%d' % (b['name'], v), p=p, gain=uu + v * E / 2 - F(p, 3) - E * p, M=b['M'],
                            pi=b['pi'], sig=b['sig'], cnt=1 if b['pi'] else 0))
    if 33 <= f <= 49 or 65 <= f <= 71:
        its.append(dict(name='U', p=7, gain=F(17, 3) - F(7, 3) - E * 7, M=10, pi=True, sig=False, cnt=2))
    if with_cls:
        members = {'C25': (2, 5), 'C28': (2, 8), 'C55': (5, 5), 'C2830': (28, 30)}
        for c in MR.CLASSES:
            if f not in c['sizes']:
                continue
            a, bk = members[c['name']]
            vmax = c['vm'][1] if f in (33, 34, 35) else c['vm'][0]
            for v in range(vmax + 1):
                if a in restore or bk in restore:
                    uu = c['u']
                else:
                    cand = []
                    for v1 in range(0, v + 1):
                        x, y = Uk[a].get(v1), Uk[bk].get(v - v1)
                        if x is not None and y is not None:
                            cand.append(x[0] + y[0])
                    if not cand:
                        continue
                    uu = max(cand)
                its.append(dict(name='%s_v%d' % (c['name'], v), p=c['p'], gain=uu + v * E / 2 - F(c['p'], 3) - E * c['p'],
                                M=c['M'], pi=True, sig=False, cnt=2))
    return its, F(f, 3) + E * f


def slack(f, Uk, restore=(), want_point=False):
    its, const = items_W(f, True, Uk, restore)
    out = None
    for leaf, Rm, sigw in MR.leaves('w0', f):
        if Rm < 0:
            continue
        best, pt = MR.solve_leaf(f, its, leaf, Rm, sigw, want_point)
        if best is None:
            continue
        s = F(f - 4) - (const + F(best, MR.SC))
        if out is None or s < out[0]:
            out = (s, leaf, pt)
    return out


def main():
    t0 = time.time()
    U, I72 = partA()
    listed = uv_B()
    raised = set()
    for b in base_items():
        key = int(TYPEKEY[b['name']][2:])
        for v in range(3):
            x = U[key][v]
            if x is not None and listed[b['name']][v] is not None and x[0] > listed[b['name']][v]:
                raised.add(key)
    print('Part A: U_k(v) (driver, exactly v ten-ends) [value@x0,xk]; keys raised above a listed u_v:', sorted(raised))
    for k in range(1, 37):
        print('  key %2d: %s' % (k, '  '.join('v%d %s' % (v, '-' if U[k][v] is None else '%s@%d,%d' % U[k][v])
                                             for v in (0, 1, 2))))
    print('Part B: I-72 (tabW + wv <= 17/18 p) for L72 gap keys and all failures:')
    for k in range(1, 37):
        (w, a, b, v), p = I72[k]
        tgt = F(17, 18) * p
        if k in (2, 4, 10, 13, 14, 16, 21, 31) or w > tgt:
            print('  key %2d p %d: max %s at (%d,%d) [chf %s] target %s -> %s' % (
                k, p, w, a, b, v, tgt, 'OK' if w <= tgt else 'FAIL by %s' % (w - tgt)))
    sys.stdout.flush()
    print('Part C: sizes 25..71, R10 model w0 with classes, driver values (base = listed: MROW2 wd/ip_r10cls.json)')
    base = json.load(open('/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/MROW2/wd/ip_r10cls.json'))['rows']
    res = {}
    for f in SIZES:
        s, leaf, _ = slack(f, U)
        res[f] = (s, leaf)
        b0 = base[str(f)]['w0_cls'][0]
        print('  %d: slack %s (%s)  [listed: %s]' % (f, s, leaf, b0), flush=True)
    fails = [f for f in SIZES if res[f][0] < 0]
    print('failing sizes:', fails, round(time.time() - t0), 's', flush=True)
    out = {'U': {k: {v: (None if U[k][v] is None else [str(U[k][v][0]), U[k][v][1], U[k][v][2]]) for v in U[k]}
                 for k in U},
           'I72': {k: [str(I72[k][0][0]), I72[k][0][1], I72[k][0][2], str(I72[k][0][3]), I72[k][1]] for k in I72},
           'slack': {f: [str(res[f][0]), res[f][1]] for f in res}, 'fails': fails, 'raised': sorted(raised)}
    # minimal restore sets at failing sizes (subsets of the raised keys, by size, up to 4)
    rk = sorted(raised)
    mins = {}
    if 'nomins' in sys.argv:
        fails_search = []
    else:
        fails_search = fails
    for f in fails_search:
        found = []
        for r in range(1, 5):
            for sub in itertools.combinations(rk, r):
                if any(set(x) <= set(sub) for x in found):
                    continue
                if slack(f, U, restore=sub)[0] >= 0:
                    found.append(sub)
            if found:
                break
        s, leaf, pt = slack(f, U, want_point=True)
        mins[f] = found
        print('  size %d: binding point %s; minimal restore sets %s' % (f, pt, found), flush=True)
    out['mins'] = {f: [list(x) for x in mins[f]] for f in mins}
    json.dump(out, open(OUT, 'w'), indent=1)
    print('done', round(time.time() - t0), 's')


if __name__ == '__main__':
    main()
