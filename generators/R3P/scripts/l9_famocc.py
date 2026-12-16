"""R3P (12-11, RP27 question 1): for every S17B stage-3 FAM2 leftover, can the family reach 15 or 47 with cluster
objects restricted to T54M famOccurs' allowed (class, value) pairs: S35a value 3, S35C values 3 or 4 (S35b none)?"""
import sys, os, json, gzip, collections
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import l9_lmof as LO
S17B = '/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/S17B'
import s17b_st3 as ST
ALLOWED = {'S35a': {3}, 'S35C': {3, 4}}


def reach(valsets):
    sums = {0}
    for vs in valsets:
        sums = {s + v for s in sums for v in vs if s + v <= 47}
    return 15 in sums or 47 in sums


def main():
    pts = LO.R.load_points()
    res = ST_res()
    tot = ok_all = ok_allowed = 0
    bad = collections.Counter()
    for i in sorted(res):
        rr = res[i]
        if not rr:
            continue
        need = {s: v for s, v in rr.items() if v['tool'] == 'FAM2'}
        if not need:
            continue
        arrs, _ = LO.R.enumerate_point(pts[i], keep=True)
        for s, v in need.items():
            cells, clusters, sz, rot = arrs[s]
            A = LO.KL.Arr(cells, clusters, sz)
            objs = ST.fam_objects(A, A.runs())
            by = {}
            for mask, vals, tag in objs:
                by[json.dumps(list(tag) if isinstance(tag, tuple) else tag)] = (vals, tag)
            fam = v['info']['family']
            vs_all, vs_allowed = [], []
            for t in fam:
                key = json.dumps(t)
                vals, tag = by[key]
                vs_all.append(set(vals))
                if t[0] == 'cluster':
                    vs_allowed.append(set(vals) & ALLOWED.get(t[2], set()))
                else:
                    vs_allowed.append(set(vals))
            tot += 1
            ok_all += reach(vs_all)
            r2 = reach(vs_allowed)
            ok_allowed += r2
            if not r2:
                bad[tuple(sorted(t[2] for t in fam if t[0] == 'cluster'))] += 1
        print('point', i, 'families', tot, 'reach (all values)', ok_all, 'reach (allowed only)', ok_allowed, flush=True)
    print('DONE families', tot, 'reach all', ok_all, 'reach allowed', ok_allowed, 'failing by cluster classes',
          dict(bad), flush=True)


def ST_res():
    res = {}
    for fn in ['s17b_stage3_0_4', 's17b_stage3_4_25', 's17b_stage3_25_74', 's17b_stage3_74_118']:
        with gzip.open(os.path.join(S17B, fn + '.jsonl.gz'), 'rt') as fh:
            for line in fh:
                r = json.loads(line)
                res[r['i']] = r['res']
    return res


if __name__ == '__main__':
    main()
