"""R10D: FULL (even split) receiver model at 25..71, with RCV's vmax = 2 (H12) and with the group-B restriction (H13).
Also the >= 72 per-type check (H14).

Group-B restriction (from leaf_scan.py / local_struct f-views): for each DP item, vmax = number of type ends whose
f-view can sit at a group-B sender (f-view [3] for the single 3-face; [5] for the 5-face of f; [6] for an end
6-face of S636 or a gap 6-face; [9] for a gap 9-face). u_v = the value with v ends at 10-faces: listed u except
S3b_v1 = 7/5, S3c_v = 4/3, S35a_v1 = 8/3 (3-flank 9), S35b_v1 = 7/3.
"""
import sys, json, time
from fractions import Fraction as Fr
sys.path.insert(0, '/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/R10D')
from r10d_dp import base_items, run, SIZES, rcv_uv

# item name -> TypeData key (for the record) and vmax under group-B senders
VMAX_B = {
    'S3a': 0, 'S3b': 1, 'S3c': 2, 'S35a': 1, 'S35b': 1, 'S5': 2, 'S35C': 0, 'S353': 0, 'S636': 2, 'S6365': 2,
    'S36633': 0, 'S3563': 0, 'S636633': 1, 'S63653': 1, 'S36': 1, 'T6': 2, 'T65': 2, 'T653': 1, 'T6656': 2,
    'T66566': 2, 'S365': 1, 'T663': 1, 'S9353': 1, 'S393953': 0, 'S39335': 1, 'S53935': 2, 'S9335C': 1,
    'S39335C': 0, 'S5935C': 1, 'S539335C': 1, 'S5C39335C': 0, 'S95C3': 1, 'S395C3': 0, 'S3663663': 0, 'T9': 2,
    'S36563': 0, 'S936': 2, 'S3936': 1, 'SBIG': 0}
TYPEKEY = {
    'S3a': 'hk01', 'S3b': 'hk01', 'S3c': 'hk01', 'S35a': 'hk02', 'S35b': 'hk02', 'S5': 'hk03', 'S35C': 'hk21',
    'S353': 'hk04', 'S636': 'hk05', 'S6365': 'hk06', 'S36633': 'hk07', 'S3563': 'hk08', 'S636633': 'hk09',
    'S63653': 'hk10', 'S36': 'hk11', 'T6': 'hk22', 'T65': 'hk23', 'T653': 'hk24', 'T6656': 'hk25', 'T66566': 'hk26',
    'S365': 'hk12', 'T663': 'hk27', 'S9353': 'hk13', 'S393953': 'hk14', 'S39335': 'hk15', 'S53935': 'hk16',
    'S9335C': 'hk28', 'S39335C': 'hk29', 'S5935C': 'hk30', 'S539335C': 'hk31', 'S5C39335C': 'hk32', 'S95C3': 'hk33',
    'S395C3': 'hk34', 'S3663663': 'hk17', 'T9': 'hk36', 'S36563': 'hk18', 'S936': 'hk19', 'S3936': 'hk20',
    'SBIG': 'hk35'}


def uv_B():
    uv = {}
    for b in base_items():
        u = b['u']
        uv[b['name']] = [u, u, u]
    uv['S3b'] = [Fr(7, 5), Fr(7, 5), None]
    uv['S3c'] = [Fr(4, 3), Fr(4, 3), Fr(4, 3)]
    uv['S35a'] = [Fr(8, 3), Fr(8, 3), None]
    uv['S35b'] = [Fr(7, 3), Fr(7, 3), None]
    return uv


def check72():
    rows = []
    uv = uv_B()
    for b in base_items():
        n = b['name']
        p = b['p']
        vm = VMAX_B[n]
        s1 = Fr(17, 18) * p - uv[n][1] if vm >= 1 and uv[n][1] is not None else None
        s2 = Fr(17, 18) * p - uv[n][2] if vm >= 2 and uv[n][2] is not None else None
        ok = (s1 is None or s1 >= Fr(1, 6)) and (s2 is None or s2 >= Fr(1, 3))
        rows.append(dict(name=n, key=TYPEKEY[n], p=p, vmax=vm, slack1=str(s1), slack2=str(s2), ok=ok))
    return rows


if __name__ == '__main__':
    t0 = time.time()
    out = {}
    rows = check72()
    out['check72'] = rows
    print('>= 72 per-type check (even split, e = 1/3): failures', [r for r in rows if not r['ok']])
    print('smallest one-end slacks', sorted([(Fr(r['slack1']), r['name']) for r in rows if r['slack1'] != 'None'])[:6])
    print('smallest two-end slacks', sorted([(Fr(r['slack2']), r['name']) for r in rows if r['slack2'] != 'None'])[:6])
    for tag, uv, vmax in (('FULL_rcv', rcv_uv(), None), ('FULL_groupB', uv_B(), VMAX_B)):
        for e in (Fr(1, 3), Fr(1, 5), Fr(1, 15)):
            res = run('FULL', e, SIZES, uv=uv, vmax=vmax)
            mn = min(v[0] for v in res.values() if v[0] is not None)
            fails = {f: str(v[0]) for f, v in res.items() if v[0] is not None and v[0] < 0}
            out['%s_%s' % (tag, e)] = {str(f): [str(v[0]), v[1]] for f, v in res.items()}
            print(tag, e, 'min', mn, 'fails', fails, round(time.time() - t0), flush=True)
    json.dump(out, open('/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/R10D/r10d_full.json', 'w'), indent=1)
