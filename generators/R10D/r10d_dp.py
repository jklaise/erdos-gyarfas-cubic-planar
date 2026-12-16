"""R10D task T3: an independent exact DP for the receiver bound at sizes 25..71 (32, 64 excluded).

Written from the IP description (M27 report 11.1, DP9 report section 0, CA dp_main docstring), not copied from
RCV/sharp2.py. Item data (p, Table 5.4 values u, M coefficients, =P and SIGMA sets) are read from the read-only
module fullproof/lean/ip/hkip_spec.py (variant 'C' for u and for the (17) coefficients).

IP. Variables x_j >= 0 (copies of item j). Capacity row: sum w_j x_j <= cap. Split leaves:
  P1 : count of =P items <= 1, no M-row.
  P2A: count of =P items >= 2, M-row  sum_{=P} M_j x_j + 6 sum_{SIGMA} x_j <= R,  R = alpha(f) - f - 1.
  P2B: count of =P items >= 2, M-row  sum_{=P} M_j x_j <= R - 6 K,  K = (alpha(f) - f) // 6.
Objective: total = const + sum gain_j x_j. Slack = f - 4 - total. The value of a model is the minimum slack over
the three leaves (a leaf with no feasible point is skipped).
"""
import sys, json, time
from fractions import Fraction as Fr
sys.path.insert(0, '/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/ip')
import hkip_spec as HS

SC = 180


def alpha(f):
    a = 1
    while a <= f:
        a *= 2
    return a


def base_items():
    out = []
    for name in HS.NAMES:
        p = HS.p_coef(name)
        u = HS.u_coef('C', name)
        pi = name not in HS.NOT_P
        M = HS.m_coef('C', name, 17) if pi else 0
        out.append(dict(name=name, p=p, u=u, pi=pi, M=int(M or 0), sig=name in HS.SIGMA))
    return out


def solve(f, items, cap, const):
    """items: dicts with w, gain (Fraction), M, pi, sig. Returns (min slack, leaf, best total) or None."""
    a = alpha(f)
    R = a - f - 1
    K = (a - f) // 6
    best_slack = None
    best_leaf = None
    for leaf in ('P1', 'P2A', 'P2B'):
        if leaf == 'P1':
            Rm = 0
        elif leaf == 'P2A':
            Rm = R
        else:
            Rm = R - 6 * K
        if Rm < 0:
            continue
        # table[sp][sm][c] = best scaled gain
        NEG = None
        tab = [[[NEG, NEG, NEG] for _ in range(Rm + 1)] for _ in range(cap + 1)]
        tab[0][0][0] = 0
        for it in items:
            w = it['w']
            g = int(it['gain'] * SC)
            assert Fr(g, SC) == it['gain'], it
            if leaf == 'P1':
                m = 0
            else:
                m = it['M'] if it['pi'] else 0
                if leaf == 'P2A' and it['sig']:
                    m += 6
            dc = 1 if it['pi'] else 0
            for sp in range(0, cap + 1 - w):
                row = tab[sp]
                for sm in range(0, Rm + 1 - m):
                    cell = row[sm]
                    for c in range(3):
                        v = cell[c]
                        if v is None:
                            continue
                        nc = min(c + dc, 2)
                        tgt = tab[sp + w][sm + m]
                        if tgt[nc] is None or v + g > tgt[nc]:
                            tgt[nc] = v + g
        best = None
        for sp in range(cap + 1):
            for sm in range(Rm + 1):
                for c in range(3):
                    v = tab[sp][sm][c]
                    if v is None:
                        continue
                    if leaf == 'P1' and c > 1:
                        continue
                    if leaf != 'P1' and c != 2:
                        continue
                    if best is None or v > best:
                        best = v
        if best is None:
            continue
        s = Fr(f - 4) - (const + Fr(best, SC))
        if best_slack is None or s < best_slack:
            best_slack, best_leaf = s, leaf
    return best_slack, best_leaf


def model_items(model, e, uv=None, vmax=None):
    """Return (items, cap_factor, const_fn)."""
    its = []
    for b in base_items():
        p, u = b['p'], b['u']
        if model == 'base':
            its.append(dict(b, w=p, gain=u - Fr(p, 3)))
        elif model == 'G':
            its.append(dict(b, w=p, gain=u - Fr(p, 3) - e * p))
        elif model in ('M', 'B', 'FULL'):
            vm = 2 if vmax is None else vmax.get(b['name'], 0)
            for v in range(vm + 1):
                uu = u if (uv is None or b['name'] not in uv) else uv[b['name']][v]
                if uu is None:
                    continue
                if model == 'M':
                    its.append(dict(b, name=b['name'] + '_v%d' % v, w=2 * p + v, gain=uu + v * e - Fr(p, 3)))
                elif model == 'B':
                    its.append(dict(b, name=b['name'] + '_v%d' % v, w=p, gain=uu + v * e / 2 - Fr(p, 3)))
                else:
                    its.append(dict(b, name=b['name'] + '_v%d' % v, w=p,
                                    gain=uu + v * e / 2 - Fr(p, 3) - e * p))
    if model == 'M':
        return its, 2, (lambda f: Fr(f, 3))
    if model in ('G', 'FULL'):
        return its, 1, (lambda f: Fr(f, 3) + e * f)
    return its, 1, (lambda f: Fr(f, 3))


def run(model, e, sizes, uv=None, vmax=None):
    its, cf, const = model_items(model, e, uv, vmax)
    res = {}
    for f in sizes:
        res[f] = solve(f, its, cf * f, const(f))
    return res


SIZES = [f for f in range(25, 72) if f not in (32, 64)]

# RCV section 19 flank-conditioned values (u_no10, u_one, u_both), used only to re-derive RCV's numbers.
RCV_OVR = {'S35a': (Fr(8, 3), Fr(8, 3), Fr(7, 3)), 'S35b': (Fr(7, 3), Fr(8, 3), Fr(7, 3)),
           'S63653': (Fr(16, 3), Fr(16, 3), Fr(16, 3)), 'S53935': (Fr(16, 3), Fr(16, 3), Fr(16, 3)),
           'S3a': (Fr(3, 2), Fr(7, 5), Fr(4, 3)), 'S3b': (Fr(7, 5), Fr(7, 5), Fr(4, 3)),
           'S3c': (Fr(4, 3), Fr(7, 5), Fr(4, 3))}


def rcv_uv():
    uv = {}
    for b in base_items():
        o = RCV_OVR.get(b['name'])
        uv[b['name']] = list(o) if o else [b['u']] * 3
    return uv


if __name__ == '__main__':
    t0 = time.time()
    out = {}
    which = sys.argv[1:] if len(sys.argv) > 1 else ['base', 'G', 'M', 'B']
    for model in which:
        for e in ([Fr(0)] if model == 'base' else [Fr(1, 3), Fr(1, 5), Fr(1, 15)]):
            uv = rcv_uv() if model in ('M', 'B') else None
            res = run(model, e, SIZES, uv=uv)
            mn = min(v[0] for v in res.values() if v[0] is not None)
            fails = {f: str(v[0]) for f, v in res.items() if v[0] is not None and v[0] < 0}
            key = '%s_%s' % (model, e)
            out[key] = {str(f): [str(v[0]), v[1]] for f, v in res.items()}
            print(key, 'min', mn, 'fails', fails, 'at33', res[33][0], 'at34', res[34][0], round(time.time() - t0),
                  flush=True)
    json.dump(out, open('/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/R10D/r10d_dp_%s.json' % '_'.join(which),
                        'w'), indent=1)
