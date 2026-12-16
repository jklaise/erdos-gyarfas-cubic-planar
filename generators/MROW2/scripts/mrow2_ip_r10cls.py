"""MROW2 Step 0b (COMPUTED): the M-row IP with the overlap-class items (S3R 13) in the R10 model (R10D FULL, e = 1/3).

Model choices M1-M5: MROW2_LOG.md, entry "Step 0b, run 5". DP as R10D's r10d_remaining_U.solve (count increment per
item), plus an M-row form switch ('w6' = leaves P1, P2A, P2B; 'w0' = leaves P1, P2 without the six-step term) and a
layered DP that recovers one binding point. Output: MROW2/wd/ip_r10cls.json.
"""
import sys, json, time
from fractions import Fraction as Fr
sys.path.insert(0, '/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/R10D')
from r10d_dp import base_items, alpha, SC, SIZES   # main-guarded module (read only)
from r10d_full import uv_B                          # main-guarded module (read only)

# copied from r10d_remaining.py (not imported: that module has no main guard and rewrites its json on import)
K5 = {'S35a': 1, 'S35b': 1, 'S5': 2, 'S6365': 1, 'S365': 1, 'S39335': 1, 'S53935': 2, 'T65': 1, 'S5935C': 1,
      'S539335C': 1}
OTHER = {'S3b': 1, 'S3c': 2, 'T6656': 2, 'T66566': 2, 'S9353': 1, 'S936': 1, 'S9335C': 1, 'S95C3': 1}
E = Fr(1, 3)


def rng(*spans):
    s = set()
    for a, b in spans:
        s |= set(range(a, b + 1))
    return s


# M3/M4: overlap-class item types (S3R 13.3 rule data), availability, R10 vmax (outside 33..35, inside 33..35)
CLASSES = [
    dict(name='C25', p=7, u=Fr(8, 3) + Fr(10, 3), M=7, sizes=rng((33, 43), (47, 56), (65, 71)), vm=(1, 0)),
    dict(name='C28', p=8, u=Fr(8, 3) + Fr(4), M=7, sizes=rng((33, 42), (44, 56), (65, 71)), vm=(1, 0)),
    dict(name='C55', p=8, u=Fr(20, 3), M=8, sizes=rng((33, 40), (46, 46), (48, 55), (65, 71)), vm=(0, 0)),
    dict(name='C2830', p=9, u=Fr(19, 6) + Fr(23, 6), M=16, sizes=rng((35, 47), (65, 71)), vm=(2, 1)),
]


def items(f, with_cls):
    uv = uv_B()
    vm = dict(OTHER)
    if f not in (33, 34, 35):
        vm.update(K5)
    its = []
    for b in base_items():
        p = b['p']
        for v in range(vm.get(b['name'], 0) + 1):
            uu = uv[b['name']][v]
            if uu is None:
                continue
            its.append(dict(name='%s_v%d' % (b['name'], v), p=p, gain=uu + v * E / 2 - Fr(p, 3) - E * p, M=b['M'],
                            pi=b['pi'], sig=b['sig'], cnt=1 if b['pi'] else 0))
    if 33 <= f <= 49 or 65 <= f <= 71:   # M2: class U, no sent end
        its.append(dict(name='U', p=7, gain=Fr(17, 3) - Fr(7, 3) - E * 7, M=10, pi=True, sig=False, cnt=2))
    if with_cls:
        for c in CLASSES:
            if f in c['sizes']:
                vmax = c['vm'][1] if f in (33, 34, 35) else c['vm'][0]
                for v in range(vmax + 1):
                    its.append(dict(name='%s_v%d' % (c['name'], v), p=c['p'],
                                    gain=c['u'] + v * E / 2 - Fr(c['p'], 3) - E * c['p'], M=c['M'], pi=True,
                                    sig=False, cnt=2))
    return its, Fr(f, 3) + E * f


def leaves(form, f):
    a = alpha(f); R = a - f - 1; K = (a - f) // 6
    if form == 'w6':
        return [('P1', 0, False), ('P2A', R, True), ('P2B', R - 6 * K, False)]
    return [('P1', 0, False), ('P2', R, False)]


def mval(it, leaf, sigw):
    if leaf == 'P1':
        return 0
    return (it['M'] if it['pi'] else 0) + (6 if (sigw and it['sig']) else 0)


def solve_leaf(f, its, leaf, Rm, sigw, want_point):
    """Unbounded knapsack over (path sum, M-row sum, count min 2). Layered when want_point (for back-tracking)."""
    NS = (f + 1) * (Rm + 1) * 3
    idx = lambda sp, sm, c: (sp * (Rm + 1) + sm) * 3 + c
    tab = [None] * NS
    tab[idx(0, 0, 0)] = 0
    layers = []
    for it in its:
        w, g, m, dc = it['p'], int(it['gain'] * SC), mval(it, leaf, sigw), it['cnt']
        assert Fr(g, SC) == it['gain']
        for sp in range(0, f + 1 - w):
            for sm in range(0, Rm + 1 - m):
                base = idx(sp, sm, 0)
                for c in range(3):
                    v = tab[base + c]
                    if v is None:
                        continue
                    t = idx(sp + w, sm + m, min(c + dc, 2))
                    if tab[t] is None or v + g > tab[t]:
                        tab[t] = v + g
        if want_point:
            layers.append(list(tab))
    best, bstate = None, None
    for sp in range(f + 1):
        for sm in range(Rm + 1):
            for c in range(3):
                v = tab[idx(sp, sm, c)]
                if v is None or (leaf == 'P1' and c > 1) or (leaf != 'P1' and c != 2):
                    continue
                if best is None or v > best:
                    best, bstate = v, (sp, sm, c)
    if best is None or not want_point:
        return best, None
    # back-track through the layers: at layer j, either the value came from layer j-1, or item j was added
    point = {}
    j = len(its) - 1
    sp, sm, c = bstate
    val = best
    while not (sp == 0 and sm == 0 and c == 0):
        it = its[j]
        prev = layers[j - 1] if j > 0 else None
        cur = layers[j]
        if prev is not None and prev[idx(sp, sm, c)] == val:
            j -= 1
            continue
        w, g, m, dc = it['p'], int(it['gain'] * SC), mval(it, leaf, sigw), it['cnt']
        found = False
        for pc in range(3):
            if min(pc + dc, 2) != c or sp - w < 0 or sm - m < 0:
                continue
            pv = cur[idx(sp - w, sm - m, pc)]
            if pv is not None and pv + g == val:
                point[it['name']] = point.get(it['name'], 0) + 1
                sp, sm, c, val = sp - w, sm - m, pc, pv
                found = True
                break
        if not found:
            if j == 0:
                raise RuntimeError('back-track failed')
            j -= 1
    return best, point


def solve(f, form, with_cls, want_point=False):
    its, const = items(f, with_cls)
    out = None
    for leaf, Rm, sigw in leaves(form, f):
        if Rm < 0:
            continue
        best, pt = solve_leaf(f, its, leaf, Rm, sigw, want_point)
        if best is None:
            continue
        s = Fr(f - 4) - (const + Fr(best, SC))
        if out is None or s < out[0]:
            out = (s, leaf, pt)
    return out


if __name__ == '__main__':
    t0 = time.time()
    ref = {r[0]: Fr(r[2]) for r in json.load(open('/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/R10D/'
                                                   'r10d_remaining_U.json'))}
    res = {}
    for f in SIZES:
        row = {}
        for form in ('w6', 'w0'):
            for cls in (False, True):
                s, leaf, _ = solve(f, form, cls)
                row['%s_%s' % (form, 'cls' if cls else 'nocls')] = (s, leaf)
        res[f] = row
        print(f, {k: (str(v[0]), v[1]) for k, v in row.items()}, 'ref', ref.get(f), round(time.time() - t0), flush=True)
    rep = all(res[f]['w6_nocls'][0] == ref[f] for f in SIZES)
    print('H-5a (w6 no classes = r10d_remaining_U):', rep)
    # binding points where the planned form (w0 with classes) is minimal or negative, and at the controls' minimum
    out = {'rows': {str(f): {k: [str(v[0]), v[1]] for k, v in r.items()} for f, r in res.items()}, 'H5a': rep}
    neg = [f for f in SIZES if res[f]['w0_cls'][0] < 0]
    m0 = min(res[f]['w0_cls'][0] for f in SIZES)
    pts = {}
    for f in sorted(set(neg) | {f for f in SIZES if res[f]['w0_cls'][0] == m0} | {33, 36}):
        s, leaf, pt = solve(f, 'w0', True, want_point=True)
        pts[str(f)] = [str(s), leaf, pt]
        print('point', f, s, leaf, pt, flush=True)
    out['points'] = pts
    out['neg_w0_cls'] = neg
    json.dump(out, open('/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/MROW2/wd/ip_r10cls.json', 'w'), indent=1)
    print('negative sizes (w0 with classes):', neg, 'min', m0, 'time', round(time.time() - t0))
