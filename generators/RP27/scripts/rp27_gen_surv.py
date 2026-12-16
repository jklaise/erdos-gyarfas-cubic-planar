"""RP27 (Step 1 version): rp27_survgen3.py with every h22 witness (partial and complete states) checked by the Python mirror of the Lean h22Chk (rp27_leancheck.py); a rejected witness is not used.
Original note: as rp27_survgen2.py (h22 at partial states), and also the t1f leaf (K21 search and check) at partial states. Mode 'D' the h22 leaf (HK 2.2(1), face 0 allowed; Lean `XCert.h22`, checked by
`h22Chk P st m idx` at the leaf's own state) is also tried at partial states, after the other partial leaves.
Measurement of the run sizes; the Lean soundness of h22 at a partial state is the existing chkX soundness (the leaf
is checked at its own state). Usage: rp27_survgen2.py OUT_PREFIX K1 [K2 ...]"""
import sys, time, pickle, json, collections, re
K21S = '/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/K21/scripts/k21_gen.py'
_ARGV_RSV = list(sys.argv)
sys.argv = ['x']
exec(open(K21S).read().split('\nK = int(sys.argv[1])', 1)[0])
sys.argv = _ARGV_RSV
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
_pl_orig = em.partial_leaf
CNT = collections.Counter()


def _pl_h22(P, st2, phase):
    r = _pl_orig(P, st2, phase)
    if r is not None:
        return r
    w = T22_ORIG(P, st2)
    if w is not None:
        CNT['partial_h22'] += 1
        m, idx = w
        return ('h22p', 'XCert.h22 %d [%s]' % (m, ', '.join(str(i) for i in idx)))
    FL = lean_faceList(P)
    w = k21_t1f_search(FL, st2)
    if w is not None:
        assert lean_t1fCheck(FL, st2, w)
        CNT['partial_t1f'] += 1
        return ('t1fp', t1f_text(w))
    return None


em.partial_leaf = _pl_h22
_lt_orig = leaf_text


def leaf_text(leaf):  # noqa: F811 (rebinds the global used by emit_c)
    if leaf[0] == 't1fp':
        return leaf[1]
    return _lt_orig(leaf)


out = sys.argv[1]
Ks = [int(x) for x in sys.argv[2:]]
res, summ = {}, []
t0 = time.time()
for K in Ks:
    for (o, a) in ((2, 2), (1, K - 2)):
        FAILS.clear()
        CNT.clear()
        t1 = time.time()
        r = try_emit_c(27, 27, o, K, a, 'D')
        rec = {'K': K, 'o': o, 'a': a, 'secs': round(time.time() - t1, 1)}
        if r is None:
            rec['closed'] = False
        else:
            nl, text, mode, t = r
            rtext = text.replace('CCert.', 'RCert.')
            nfail = rtext.count('FAIL')
            rec.update({'closed': nfail == 0, 'leaves': len(re.findall(r'RCert\.(x|dl|t1f)\b', rtext)) + nfail,
                        't1f': rtext.count('RCert.t1f'), 'open': nfail, 'bytes': len(rtext),
                        'partial_h22': CNT['partial_h22'], 'partial_t1f': CNT['partial_t1f'],
                        'kinds': dict(collections.Counter(re.findall(LEAFRE, t)))})
            res[(K, o, a)] = {'text': rtext, 'fails': [dict(f) for f in FAILS]}
        summ.append(rec)
        print(json.dumps(rec), flush=True)
pickle.dump(res, open(out + '.pkl', 'wb'))
json.dump(summ, open(out + '.json', 'w'), indent=1)
print('h22 checks', dict(H22CNT))
print('done', len(summ), 'classes, all closed:', all(s['closed'] for s in summ), 'time', round(time.time() - t0, 1))
