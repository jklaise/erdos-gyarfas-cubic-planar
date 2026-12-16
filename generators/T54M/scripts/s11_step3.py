"""T54M Step 3 item 4 (COMPUTED): the audit IPs of Step 2 with the Step 3 values.

New values (PROVED in Lean: T54MKey2B k2f_chf/k2t_chf, T54MLink t54m_key25/t54m_key36), at every length 11..128:
  key 2 class form: S35a (the face beyond the 3-face end is a 9-face) <= 8/3, S35b <= 7/3;  key 25 <= 7/6;
  key 36 <= 5/3.  Every other key at the driver value (tabW, T54MDrive).
A: U'_k(v) (max over the allowed clamped end lengths with exactly v ends of length 10), per key and for S35a/S35b.
B: I-72: max over allowed ends of the bound + wv(x0) + wv(xk) against 17/18 p.
C: sizes 25..71: MROW2's R10 IP (w0 with classes) with these values; minimal restore sets at failing sizes.
D: size 19: RTS compact route IP (CA model, P-split, M-row (17), w = 0, row (23')), listed values except the keys
   still above Table 5.4 at their driver value uW; minimal restore sets.
Writes wd/s11_step3.json."""
import itertools
import json
import sys
import time
from fractions import Fraction as F

sys.path.insert(0, "/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/T54M/scripts")
import s6_audit as A  # noqa: E402 (main-guarded; sets the other paths)
from r10d_full import TYPEKEY, uv_B  # noqa: E402
from r10d_dp import base_items, SIZES  # noqa: E402
from types_parse import oriented_types  # noqa: E402

G, W, MR = A.G, A.W, A.MR
E = F(1, 3)
OUT = "/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/T54M/wd/s11_step3.json"
CAPK = {25: F(7, 6), 36: F(5, 3)}
UW = [0, F(3, 2), F(17, 6), 1, F(10, 3), F(10, 3), 4, F(11, 3), F(9, 2), 5, F(35, 6), 2, F(8, 3), F(11, 3), F(29, 6),
      F(13, 3), F(17, 3), F(20, 3), F(13, 3), F(8, 3), F(23, 6), F(17, 6), 2, F(8, 3), F(9, 2), 2, 2, F(11, 3),
      F(19, 6), F(13, 3), F(23, 6), F(17, 3), F(17, 3), F(19, 6), F(13, 3), F(20, 3), 2]
T54MAX = [0, F(3, 2), F(8, 3), 1, F(8, 3), F(10, 3), 4, F(11, 3), 4, 5, F(16, 3), 2, F(8, 3), F(11, 3), F(29, 6),
          F(25, 6), F(16, 3), F(22, 3), F(13, 3), F(8, 3), F(23, 6), F(8, 3), 2, F(8, 3), 4, F(7, 6), 2, F(11, 3),
          F(19, 6), F(13, 3), F(23, 6), F(11, 2), F(17, 3), 3, F(25, 6), F(20, 3), F(5, 3)]


def flank9(tkey, a, b):
    """Key 2: the face beyond the 3-face end is a 9-face (plain: the 3-face is row 0, flank x0; mirror: xk)."""
    return a == 9 if tkey == 'hk02' else b == 9


def bound(k, tkey, rs, sf, o4, wn, a, b):
    v = W.tabW(rs, len(rs) + 1, sf, o4, wn, a, b)
    if k == 2:
        v = min(v, F(8, 3) if flank9(tkey, a, b) else F(7, 3))
    if k in CAPK:
        v = min(v, CAPK[k])
    return v


def partA():
    T = {d['key']: d for d in oriented_types()}
    U, I72 = {}, {}
    U2 = {'S35a': {0: None, 1: None, 2: None}, 'S35b': {0: None, 1: None, 2: None}}
    for k in range(1, 37):
        U[k] = {0: None, 1: None, 2: None}
        b72 = None
        for m in ('', 'm'):
            tkey = 'hk%02d%s' % (k, m)
            t = T[tkey]
            rs, sf, o4, w0, wk = G.data(t, False)
            wn = W.wflags(rs)
            p = len(rs) + 1
            for a in range(3, 12):
                for b in range(3, 12):
                    if not W.allowW(rs, wn, w0, wk, a, b):
                        continue
                    v = bound(k, tkey, rs, sf, o4, wn, a, b)
                    nv = (a == 10) + (b == 10)
                    if U[k][nv] is None or v > U[k][nv][0]:
                        U[k][nv] = (v, a, b)
                    if k == 2:
                        nm = 'S35a' if flank9(tkey, a, b) else 'S35b'
                        if U2[nm][nv] is None or v > U2[nm][nv][0]:
                            U2[nm][nv] = (v, a, b)
                    w = v + G.wv(a) + G.wv(b)
                    if b72 is None or w > b72[0]:
                        b72 = (w, a, b, v)
        I72[k] = (b72, p)
    return U, U2, I72


def items2(f, Uk, U2, restore=()):
    its, const = A.items_W(f, True, Uk, restore)
    for it in its:
        base, _, vs = it['name'].rpartition('_v')
        if base in ('S35a', 'S35b') and 2 not in restore:
            v = int(vs)
            x = U2[base][v]
            it['gain'] = x[0] + v * E / 2 - F(it['p'], 3) - E * it['p']
    return its, const


def slack2(f, Uk, U2, restore=(), want_point=False):
    its, const = items2(f, Uk, U2, restore)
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


def part_d(raised_now):
    sys.path.insert(0, "/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/CA")
    sys.path.insert(0, "/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/RTS")
    import ca_model as M
    import ip_nine3 as R
    S = M.S
    keyof = {}
    for nm in S.NAMES:
        keyof[nm] = int(TYPEKEY[nm][2:]) if nm in TYPEKEY else None
    unm = [nm for nm in S.NAMES if keyof[nm] is None]

    def run19(restore):
        def obj(raised=False):
            out = {}
            for k in S.NAMES:
                u = F(S.u_coef("C", k))
                kk = keyof[k]
                if kk in raised_now and kk not in restore:
                    u = max(u, F(UW[kk]))
                out[S.IDX[k]] = u - F(S.p_coef(k), 3)
            return out
        M.objective = obj
        worst = None
        for split, branches in (("P1", ("A",)), ("P2", ("A", "B"))):
            for br in branches:
                mm = M.build(19, [], which=17, w=0, split=split, branch=br, cx=True)
                mm["rows"] = mm["rows"] + R.extra_rows("(23')")
                im = M.int_max(mm)
                tot = None if im.get("best_g") is None else F(19, 3) + F(im["best_g"])
                if tot is not None and (worst is None or tot > worst[0]):
                    worst = (tot, split + br, im.get("nodes"))
        return worst
    t0 = time.time()
    base = run19(tuple(raised_now))
    print('    all listed: %s (%.0f s)' % (base, time.time() - t0), flush=True)
    now = run19(())
    print('    still-raised keys at uW: %s (%.0f s)' % (now, time.time() - t0), flush=True)
    single = {}
    for k in raised_now:
        single[k] = run19(tuple(x for x in raised_now if x != k))
        print('    only key %d at uW: %s (%.0f s)' % (k, single[k], time.time() - t0), flush=True)
    harmful = [k for k in raised_now if single[k][0] > 15]
    rh = run19(tuple(harmful)) if harmful else now
    print('    harmful keys %s restored, the rest at uW: %s (%.0f s)' % (harmful, rh, time.time() - t0), flush=True)
    mins = [harmful] if rh[0] <= 15 else []
    listed = {nm: str(S.u_coef("C", nm)) for nm in S.NAMES if keyof[nm] in (2, 25, 36)}
    return dict(listed_all=[str(base[0]), base[1], base[2]], now=[str(now[0]), now[1], now[2]],
                single={k: [str(v[0]), v[1], v[2]] for k, v in single.items()}, harmful=harmful,
                restore_harmful=[str(rh[0]), rh[1], rh[2]], mins=[list(x) for x in mins], unmapped=unm,
                listed_2_25_36=listed)


def main():
    t0 = time.time()
    U, U2, I72 = partA()
    listed = uv_B()
    raised = set()
    for b in base_items():
        key = int(TYPEKEY[b['name']][2:])
        for v in range(3):
            x = U2[b['name']][v] if b['name'] in U2 else U[key][v]
            if x is not None and listed[b['name']][v] is not None and x[0] > listed[b['name']][v]:
                raised.add(key)
    print('A: keys still above a listed u_v:', sorted(raised))
    for k in (2, 25, 36):
        print('  key %2d: %s' % (k, '  '.join('v%d %s' % (v, '-' if U[k][v] is None else '%s@%d,%d' % U[k][v])
                                             for v in (0, 1, 2))))
    for nm in ('S35a', 'S35b'):
        print('  %s: %s  (listed %s)' % (nm, '  '.join('v%d %s' % (v, '-' if U2[nm][v] is None else '%s@%d,%d' % U2[nm][v])
                                                   for v in (0, 1, 2)), [str(x) for x in listed[nm]]))
    print('B: I-72 (bound + wv <= 17/18 p): keys 2, 4, 10, 13, 14, 16, 21, 25, 31, 36 and all failures')
    fails72 = []
    for k in range(1, 37):
        (w, a, b, v), p = I72[k]
        tgt = F(17, 18) * p
        if w > tgt:
            fails72.append(k)
        if k in (2, 4, 10, 13, 14, 16, 21, 25, 31, 36) or w > tgt:
            print('  key %2d p %d: max %s at (%d,%d) [chf %s] target %s -> %s' % (
                k, p, w, a, b, v, tgt, 'OK' if w <= tgt else 'FAIL by %s' % (w - tgt)))
    sys.stdout.flush()
    print('C: sizes 25..71, R10 model w0 with classes')
    res = {}
    for f in SIZES:
        s, leaf, _ = slack2(f, U, U2)
        res[f] = (s, leaf)
        print('  %d: slack %s (%s)' % (f, s, leaf), flush=True)
    fails = [f for f in SIZES if res[f][0] < 0]
    print('failing sizes:', fails, round(time.time() - t0), 's', flush=True)
    mins = {}
    rk = sorted(raised)
    for f in fails:
        found = []
        for r in range(1, 5):
            for sub in itertools.combinations(rk, r):
                if any(set(x) <= set(sub) for x in found):
                    continue
                if slack2(f, U, U2, restore=sub)[0] >= 0:
                    found.append(sub)
            if found:
                break
        s, leaf, pt = slack2(f, U, U2, want_point=True)
        mins[f] = found
        print('  size %d: slack %s, binding point %s; minimal restore sets %s' % (f, s, pt, found), flush=True)
    print('D: size 19 (RTS compact route, (23\'), w = 0): raised keys at uW', flush=True)
    still = sorted(k for k in range(1, 37) if UW[k] > T54MAX[k] and k not in (2, 25, 36))
    d = part_d(still)
    print('  still-raised keys:', still)
    print('  all listed (check, RTS: 15):', d['listed_all'], ' with uW for the still-raised keys:', d['now'])
    print('  minimal restore sets:', d['mins'], ' unmapped items:', d['unmapped'], ' listed 2/25/36:', d['listed_2_25_36'])
    out = {'U': {k: {v: (None if U[k][v] is None else [str(U[k][v][0]), U[k][v][1], U[k][v][2]]) for v in U[k]}
                 for k in U},
           'U2': {nm: {v: (None if U2[nm][v] is None else [str(U2[nm][v][0]), U2[nm][v][1], U2[nm][v][2]])
                       for v in U2[nm]} for nm in U2},
           'I72': {k: [str(I72[k][0][0]), I72[k][0][1], I72[k][0][2], str(I72[k][0][3]), I72[k][1]] for k in I72},
           'fails72': fails72, 'slack': {f: [str(res[f][0]), res[f][1]] for f in res}, 'fails': fails,
           'raised': sorted(raised), 'mins': {f: [list(x) for x in mins[f]] for f in mins}, 'size19': d}
    json.dump(out, open(OUT, 'w'), indent=1)
    print('done', round(time.time() - t0), 's')


if __name__ == '__main__':
    main()
