"""RP27 (Step 1 version, h22 witnesses checked by a Python mirror of the Lean h22Chk): the pair (27,27) with the CTC generator (CTC/scripts/ctc_pairgen.py, read only, exec'd as S14/K21 do).

Shortened classes (mode 'S', cOK leaves only, as ctc_pairOK_of_runs needs for every face length above Dmax) and
direct classes (mode 'D') up to dmax. Records, per class, the widening delta found or 'unresolved' (with the first
failing t at each delta). Nothing is written into the Lean tree. Output: a pickle with the run texts and a JSON summary.
Usage: rp27_sgen.py OUT_PREFIX T1BUDGET [skip_survivors]"""
import sys, time, json, pickle, collections, re
CTCS = '/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/CTC/scripts/'
_ARGV_RPOFF = list(sys.argv)
sys.argv = ['x']
exec(open(CTCS + 'ctc_pairgen.py').read().rsplit("if __name__ == '__main__':", 1)[0])
sys.argv = _ARGV_RPOFF
exec(open('/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/RP27/scripts/rp27_leancheck.py').read())
H22CNT = collections.Counter()
_T22_RAW = T22_ORIG


def _t22_checked(P, st):
    w = _T22_RAW(P, st)
    if w is None:
        return None
    m, idx = w
    if lc_h22Chk(lc_faceList(P), st, m, list(idx)):
        H22CNT['ok'] += 1
        return w
    H22CNT['rejected'] += 1
    return None


T22_ORIG = _t22_checked
out = sys.argv[1]
LV2.BUDGET = int(sys.argv[2])
skip_surv = len(sys.argv) > 3 and sys.argv[3] == 'skip_survivors'
k1 = k2 = 27
m1, m2 = len(em.T[k1]['path']), len(em.T[k2]['path'])
c = ctcC(k1) + ctcC(k2)
SURV = {(2, 'a', 2), (1, 'r', 2)}
t0 = time.time()
runs, classes = {}, []
for o in range(4):
    reqs = []
    for a in range(m1):
        if rig(k1, k2, o, a):
            continue
        reqs.append(('a', a, E1(m1, m2, a), 0))
    for r in range(1, m2):
        reqs.append(('r', r, E2(m1, m2, r), r))
    for (kind, x, E, r) in reqs:
        rec = {'o': o, 'kind': kind, 'x': x, 'E': E, 'surv': (o, kind, x) in SURV, 'fails': []}
        if skip_surv and rec['surv']:
            rec['skipped'] = True
            classes.append(rec)
            continue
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
                    rec['fails'].append((d, t, K, ap))
                    break
                new[(o, K, ap)] = res
            if ok:
                runs.update(new)
                found = d
                break
        rec['delta'] = found
        rec['secs'] = round(time.time() - t0, 1)
        classes.append(rec)
        print(json.dumps(rec), flush=True)
deltas = [r['delta'] for r in classes if r.get('delta') is not None]
dmax = m1 + m2 + 1 + (max(deltas) if deltas else 0)
open_direct, surv_direct = [], []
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
            isurv = (o == 2 and a == 2) or (o == 1 and a == K - 2)
            if res is None:
                open_direct.append((o, K, a))
                if isurv:
                    surv_direct.append((o, K, a))
            else:
                runs[(o, K, a)] = res
summ = {'budget': LV2.BUDGET, 'dmax': dmax, 'unresolved': [(r['o'], r['kind'], r['x']) for r in classes
        if r.get('delta') is None and not r.get('skipped')],
        'open_direct': open_direct, 'open_direct_survivor_placements': surv_direct,
        'runs': len(runs), 'leaves': sum(v[0] for v in runs.values()),
        'leaves_S': sum(v[0] for v in runs.values() if v[2] == 'S'),
        'leaves_D': sum(v[0] for v in runs.values() if v[2] == 'D'),
        'max_run_leaves': max([v[0] for v in runs.values()] or [0]),
        'secs': round(time.time() - t0, 1)}
kinds = collections.Counter()
for v in runs.values():
    kinds.update(re.findall(LEAFRE, v[3]))
summ['kinds'] = dict(kinds)
summ['h22_checks'] = dict(H22CNT)
json.dump({'summary': summ, 'classes': classes}, open(out + '.json', 'w'), indent=1)
pickle.dump({'runs': runs, 'classes': classes, 'summary': summ}, open(out + '.pkl', 'wb'))
print('SUMMARY', json.dumps(summ), flush=True)
