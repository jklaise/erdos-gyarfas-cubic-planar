"""N2S pilot: the six check on the class states (OPEN states) of rp27_cgen.py runs of an ordered pair (six k1, k2) at
n: a vertex v of side 1 on the value-6 route of k1 (vertex set of sixRoute k1 m, the same for both m: rtabFC of
Top/T54M18FCData.lean) with a label >= n must not have its label on side 2.
Usage: n2s_check.py RUNS.pkl K1 N"""
import sys, pickle, json, collections
SIX = {22: {0, 2, 3, 4, 5, 6, 7, 8, 9}, 23: {0, 2, 3, 4, 5, 6, 7, 8, 9, 10}, 36: {0, 2, 3, 4, 5, 6, 7, 8, 9}}
pkl, k1, n = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
runs = pickle.load(open(pkl, 'rb'))
S = SIX[k1]
tot, bad, kinds = 0, [], collections.Counter()
for r in runs:
    kinds.update(r['stats'])
    for st in r['opens']:
        tot += 1
        l1 = {sv[1]: l for sv, l in st if sv[0] == 1}
        l2 = {l for sv, l in st if sv[0] == 2}
        hit = sorted((v, l) for v, l in l1.items() if v in S and l >= n and l in l2)
        if hit:
            bad.append({'o': r['o'], 'a': r['a'], 'hits': hit})
print(json.dumps({'runs': len(runs), 'leaves': sum(r['leaves'] for r in runs), 'classes': tot, 'six_fail': len(bad),
                  'fail_examples': bad[:5], 'kinds': dict(kinds)}))
