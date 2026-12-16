import sys, random, collections
sys.path.insert(0, '/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/R3P/scripts')
import l9_lmof as X
K = 17
rnd = random.Random(int(sys.argv[4]))
pts = X.R.load_points()
idxs = list(range(len(pts))); rnd.shuffle(idxs)
npts, narr, nwin = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
cnt = collections.Counter()
for i in idxs[:npts]:
    arrs, _ = X.R.enumerate_point(pts[i], keep=True)
    keys = sorted(arrs); rnd.shuffle(keys)
    for s in keys[:narr]:
        cells, clusters, sz, rot = arrs[s]
        a = X.arr_of_s17b(cells, clusters, sz)
        for _ in range(nwin):
            stp = rnd.randrange(K); ln = rnd.randrange(2, 9)
            W = sorted(set((stp + j) % K for j in range(ln)))
            ok, why = X.lmOK(a, W)
            cnt[why] += 1
print(dict(cnt))
