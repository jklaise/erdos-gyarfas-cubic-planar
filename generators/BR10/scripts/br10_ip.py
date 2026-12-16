"""BR10 Step 0 (COMPUTED): the R10 integer program at face sizes 25..71 in the form a Lean bridge can use.

Lean form (design of BR10_DESIGN): one IP variable per (key k, nR), nR = number of the two end edges of P(c) that
carry a non-zero R10 receipt (0, 1, 2). Per-cluster bound U(k, nR) = u(k, nR) + nR/6 (Exc10: each half receipt
<= 1/6), kappa = 1/3 + 1/3 (off-path weight <= 1/3). Objective U - (2/3) p, target n - 4 - (2/3) n.
Rows: capacity (sum p x <= n); leaf A: =P count <= 1; leaf B: =P count >= 2 and M-row sum M x <= alpha(n) - n - 1.

u(k, nR) = max of the T54M driver bound (tabW, with the PROVED caps: key 2 class form 8/3 / 7/3, 15: 25/6,
16: 11/2, 25: 7/6, 31: 11/2, 36: 5/3) over the allowed clamped end lengths (a = X0, b = Xk) with at least nR
'sending' ends (end face 10; at |f| in 33..36 an end whose end row is a 5-face cannot receive: Lean R10Adm).

Variants (vmax = largest nR of an item):
  'gB35'  : group-B end table per key (max over the key's HK classes of R10D's K5/OTHER vmax), K5 dropped at 33..35
            (MROW2 section 7 / T54M s17 setup; reproduction check H1)
  'gB36'  : the same with K5 dropped at 33..36 (Lean R10Adm; H2)
  'geo'   : no group-B input: every end that allows a 10-face (driver AllowW) may send (H4)
M-row variants: 'text' (keyM), 'w8' (key 8 at M = 4 at 33..56, 65, 66, 69; Form B content, H3), 'none' (no M-row).
Class U ((27,27) union; p 7, u 17/3, M 10, =P count 2, no sent end) at 33..49 and 65..71 as one item.
Writes BR10/wd/br10_ip_<tag>.json. Usage: br10_ip.py <tag> [sizes...]
"""
import json
import sys
import time
from fractions import Fraction as F

sys.path.insert(0, "/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/T54M/scripts")
import s11_step3 as B  # noqa: E402 (T54M Step 3 audit; main-guarded; read only)

from r10d_full import TYPEKEY  # noqa: E402 (R10D; read only)
from r10d_dp import base_items, alpha, SIZES  # noqa: E402

G, W, MR = B.G, B.W, B.MR
from types_parse import oriented_types  # noqa: E402

# PROVED caps (T54M Steps 3-4): t54m_key25 7/6, t54m_key36 5/3, t54m_key16X / t54m_key31X 11/2, t54m_key15X 25/6;
# key 2 class form inside B.bound (k2f_chf / k2t_chf).
B.CAPK.clear()
B.CAPK.update({15: F(25, 6), 16: F(11, 2), 25: F(7, 6), 31: F(11, 2), 36: F(5, 3)})
E = F(1, 3)
KAPPA = F(2, 3)
OVERLAP_SIZES = set(range(33, 57)) | {65, 66, 69}


def end_data():
    """Per key: list of (value, a, b, row at the X0 end, row at the Xk end) over allowed clamped ends, both
    orientations."""
    T = {d['key']: d for d in oriented_types()}
    out = {}
    for k in range(1, 37):
        L = []
        for m in ('', 'm'):
            tkey = 'hk%02d%s' % (k, m)
            t = T[tkey]
            rs, sf, o4, w0, wk = G.data(t, False)
            wn = W.wflags(rs)
            for a in range(3, 12):
                for b in range(3, 12):
                    if not W.allowW(rs, wn, w0, wk, a, b):
                        continue
                    L.append((B.bound(k, tkey, rs, sf, o4, wn, a, b), a, b, rs[0], rs[-1]))
        out[k] = L
    return out


def key_items_data():
    """p, M, =P, SIGMA per key (asserted equal over the key's HK classes); group-B vmax per key."""
    info, vk5, voth = {}, {}, {}
    for b in base_items():
        k = int(TYPEKEY[b['name']][2:])
        rec = (b['p'], b['M'], b['pi'], b['sig'])
        if k in info:
            assert info[k] == rec, (k, info[k], rec)
        info[k] = rec
        vk5[k] = max(vk5.get(k, 0), MR.K5.get(b['name'], 0))
        voth[k] = max(voth.get(k, 0), MR.OTHER.get(b['name'], 0))
    return info, vk5, voth


def u_table(ED, n):
    """u(k, nR): max value over allowed ends with at least nR sending ends at size n."""
    u = {}
    for k, L in ED.items():
        best = [None, None, None]
        for val, a, b, r0, rk in L:
            s0 = a == 10 and not (33 <= n <= 36 and r0 == 5)
            sk = b == 10 and not (33 <= n <= 36 and rk == 5)
            ns = s0 + sk
            for v in range(ns + 1):
                if best[v] is None or val > best[v]:
                    best[v] = val
        u[k] = best
    return u


def items(n, ED, variant, mform, info, vk5, voth, with_U=True):
    u = u_table(ED, n)
    its = []
    for k in range(1, 37):
        p, M, pi, sig = info[k]
        if variant == 'gB35':
            vm = voth[k] if n in (33, 34, 35) else max(voth[k], vk5[k])
        elif variant == 'gB36':
            vm = voth[k] if 33 <= n <= 36 else max(voth[k], vk5[k])
        else:
            vm = 2
        if mform == 'w8' and k == 8 and n in OVERLAP_SIZES:
            M = 4
        for v in range(vm + 1):
            if u[k][v] is None:
                continue
            U = u[k][v] + F(v, 6)
            its.append(dict(name='k%d_v%d' % (k, v), key=k, v=v, p=p, U=U, gain=U - KAPPA * p, M=M, pi=pi,
                            sig=sig, cnt=1 if pi else 0))
    if with_U and (33 <= n <= 49 or 65 <= n <= 71):
        U = F(17, 3)
        its.append(dict(name='U', key=0, v=0, p=7, U=U, gain=U - KAPPA * 7, M=10, pi=True, sig=False, cnt=2))
    return its


def slack(n, its, mform, want_point=False):
    const = KAPPA * n
    res = {}
    a = alpha(n)
    for leaf, Rm in (('P1', 0), ('P2', a - n - 1)):
        if leaf == 'P2' and mform == 'none':
            Rm_use = 10 ** 9
        else:
            Rm_use = Rm
        if Rm_use < 0:
            continue
        if leaf == 'P2' and mform == 'none':
            its2 = [dict(it, M=0) for it in its]
            best, pt = MR.solve_leaf(n, its2, leaf, 0, False, want_point)
        else:
            best, pt = MR.solve_leaf(n, its, leaf, Rm_use, False, want_point)
        if best is None:
            res[leaf] = None
            continue
        s = F(n - 4) - (const + F(best, MR.SC))
        res[leaf] = (s, pt)
    return res


def main():
    tag = sys.argv[1]
    sizes = [int(x) for x in sys.argv[2:]] or SIZES
    t0 = time.time()
    ED = end_data()
    info, vk5, voth = key_items_data()
    out = {}
    for n in sizes:
        row = {}
        for variant in ('gB35', 'gB36', 'geo'):
            for mform in ('text', 'w8', 'none'):
                if mform == 'w8' and n not in OVERLAP_SIZES:
                    continue
                its = items(n, ED, variant, mform, info, vk5, voth)
                r = slack(n, its, mform)
                row['%s_%s' % (variant, mform)] = {lf: (None if v is None else str(v[0])) for lf, v in r.items()}
        out[n] = row
        print(n, {k: v for k, v in row.items()}, round(time.time() - t0), 's', flush=True)
    json.dump(out, open('/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/BR10/wd/br10_ip_%s.json' % tag, 'w'),
              indent=1)
    print('done', round(time.time() - t0), 's')


if __name__ == '__main__':
    main()
