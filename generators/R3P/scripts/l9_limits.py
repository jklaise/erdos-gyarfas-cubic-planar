"""R3P STEP D (12-10): (A) pilot models of models.json whose lmOf-mirror model has a forced pair; (B) the maximum
face count and label count over all local models that S17B's stage 3 used (RUNL run windows, FAM2 pair windows),
from S17B's Model (the mirror has the same faces and the same number of labels)."""
import sys, os, json, gzip, collections
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import l9_lmof as LO
S17B = '/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/S17B'
import s17b_st3 as ST
WD = '/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/R3P/wd/l9'


def part_a():
    models = json.load(open(os.path.join(WD, 'models.json')))
    certs = json.load(open(os.path.join(WD, 'certs.json')))
    pts = LO.R.load_points()
    cache = {}
    out = []
    for idx, d0 in enumerate(models):
        if d0['point'] not in cache:
            cache[d0['point']] = LO.R.enumerate_point(pts[d0['point']], keep=True)[0]
        cells, clusters, sz, rot = cache[d0['point']][d0['arr']]
        a = LO.arr_of_s17b(cells, clusters, sz)
        mm = LO.lmOf(a, sorted(set(p % 17 for p in d0['window'])))
        if mm['forced']:
            out.append((certs[str(idx)]['cnodes'], idx, d0['kind'], len(mm['forced']), len(mm['faces'])))
    out.sort()
    print('A: pilot models with a forced pair:', len(out), 'smallest:', out[:6])


def part_b():
    pts = LO.R.load_points()
    res = {}
    for fn in ['s17b_stage3_0_4', 's17b_stage3_4_25', 's17b_stage3_25_74', 's17b_stage3_74_118']:
        with gzip.open(os.path.join(S17B, fn + '.jsonl.gz'), 'rt') as fh:
            for line in fh:
                r = json.loads(line)
                res[r['i']] = r['res']
    seen = set()
    mf = ml = 0
    hist_f = collections.Counter()
    worst = None
    for i in sorted(res):
        rr = res[i]
        if not rr:
            continue
        arrs, _ = LO.R.enumerate_point(pts[i], keep=True)
        for s, v in rr.items():
            cells, clusters, sz, rot = arrs[s]
            A = LO.KL.Arr(cells, clusters, sz)
            if v['tool'] == 'RUNL':
                todo = [(v['info']['run'], (), True)]
            elif v['tool'] == 'FAM2':
                todo = [(ST.window_between(p, q), ((ST.face_id(A, p), ST.face_id(A, q)),), False)
                        for p, q in v['info']['unc']]
            else:
                continue
            for w, forced, wr in todo:
                key = ST.wkey(A, w, (tuple(sorted(ST._rel_ids(A, w, forced))), (), wr, True))
                if key in seen:
                    continue
                seen.add(key)
                M = LO.LM.Model(A, w)
                nf, nl = len(M.faces), len(M.names)
                hist_f[nf] += 1
                if nf > mf or nl > ml:
                    worst = (i, s, w, nf, nl)
                mf, ml = max(mf, nf), max(ml, nl)
    print('B: distinct used models', len(seen), 'max faces', mf, 'max labels', ml, 'faces > 16:',
          sum(c for f, c in hist_f.items() if f > 16), 'worst', worst)


if __name__ == '__main__':
    part_a()
    part_b()
