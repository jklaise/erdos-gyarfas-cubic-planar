import sys, random
sys.path.insert(0, '/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/R3P/scripts')
import l9_lmof as X
K = 17
rnd = random.Random(int(sys.argv[4]))
pts = X.R.load_points()
idxs = list(range(len(pts))); rnd.shuffle(idxs)
npts, narr, nwin = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
st = dict(models=0, bad=0, forced=0, k3t=0, k3=0, gapf=0, tops=0, cna=0, base_bad=0)
msgs = []
for i in idxs[:npts]:
    arrs, _ = X.R.enumerate_point(pts[i], keep=True)
    keys = sorted(arrs); rnd.shuffle(keys)
    for s in keys[:narr]:
        cells, clusters, sz, rot = arrs[s]
        A = X.KL.Arr(cells, clusters, sz)
        for _ in range(nwin):
            stp = rnd.randrange(K); ln = rnd.randrange(2, 9)
            W = [(stp + j) % K for j in range(ln)]
            ok, msg = X.compare(A, W)
            st['models'] += 1
            if not ok:
                st['bad'] += 1
                if len(msgs) < 10: msgs.append((i, s, W, msg))
            if 'base_bad' in msg: st['base_bad'] += 1
            a = X.arr_of_s17b(cells, clusters, sz)
            W2 = sorted(set(W)); m = X.lmOf(a, W2); ds = m['descs']
            st['forced'] += len(m['forced']); st['cna'] += len(m['cna'])
            st['gapf'] += sum(1 for d in ds if d[0] == 'gp')
            st['tops'] += sum(1 for d in ds if d[0] == 'cl' and X.fdPos(a, d) is None)
            for (p, q) in m['cna']:
                x, y = ds[p], ds[q]
                if X.k3tRule(a, x, y) or X.k3tRule(a, y, x): st['k3t'] += 1
                if X.k3Rule(a, x, y) or X.k3Rule(a, y, x): st['k3'] += 1
print(st)
for mm in msgs: print(mm)
