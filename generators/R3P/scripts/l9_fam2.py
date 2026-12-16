"""FAM2 lever (12-10): a frozen-cycle prune for the pair certifications (and RUNL windows).
At every search node, the classes that no later chord can touch (not in the classes of `cand[k]`) are frozen; a U7
cycle among frozen classes survives in every pattern below, so the node is refuted (the witness prune of S17B with
the run boundary replaced by any frozen U7 cycle; in Lean a leaf `prc cyc ed` checked like `pr`).
Sample: distinct used models of S17B's stage 3 (as `l9_savings.py used`), seeded random sample; S17B's search and the
variant with the prune on the same model; search nodes of both.
Usage: l9_fam2.py N_FAM2 N_RUNL SEED [notop]"""
import sys, os, json, gzip, collections, time, random
S17B = '/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/S17B'
sys.path.insert(0, S17B)
import s17b_arr as R
import s17b_kill as KL
import s17b_lm as LM
import s17b_st3 as ST

WD = '/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/R3P/wd/l9'


class PSearch(LM.Search):
    """S17B's Search with the frozen-cycle prune (dfs copied from s17b_lm.Search.dfs, one test added)."""

    def __init__(self, *a, **kw):
        super().__init__(*a, **kw)
        self.pruned2 = 0

    def frozen_cycle(self, k):
        mg = set(self.find(x) for x in self.cand[k])
        nbr = {}
        for fi in range(self.nf):
            cy = self.classes(fi)
            n = len(cy)
            for t in range(n):
                a, b = cy[t], cy[(t + 1) % n]
                if a == b or a in mg or b in mg:
                    continue
                nbr.setdefault(a, set()).add(b)
                nbr.setdefault(b, set()).add(a)
        for fe in self.M.fedges:
            a, b = (self.find(x) for x in fe)
            if a == b or a in mg or b in mg:
                continue
            nbr.setdefault(a, set()).add(b)
            nbr.setdefault(b, set()).add(a)
        if len(nbr) < 4:
            return False
        st, cy = LM.find_cycle_capped(nbr, [L for L in (4, 8, 16, 32) if L <= len(nbr)], 20000)
        return st == 'found'

    def dfs(self, k):
        self.nodes += 1
        if self.nodes > self.cap:
            raise LM._Cap()
        if self.witness is not None:
            cls = [self.find(x) for x in self.witness]
            if len(set(cls)) == len(cls):
                mg = set(self.find(x) for x in self.cand[k])
                if sum(1 for c in cls if c in mg) < 2:
                    self.pruned += 1
                    return False
        if self.frozen_cycle(k):
            self.pruned2 += 1
            return False
        if k == len(self.order):
            self.leaves += 1
            if self.leaf_ok():
                self.survivor = self.snapshot()
                return True
            return False
        i, j = self.order[k]
        pr = (i, j)
        if pr not in self.forced_chords:
            if not self.common(i, j):
                self.rel[pr] = 'non'
                r = self.dfs(k + 1)
                del self.rel[pr]
                if r:
                    return True
        if pr in self.forbid:
            return False
        pij = None
        if self.use_l11:
            pi_, pj_ = self.M.faces[i]['pos'], self.M.faces[j]['pos']
            if pi_ is not None and pj_ is not None:
                pij = (pi_, pj_)
                for (c, d) in self.chosen_pos:
                    if len({pi_, pj_, c, d}) == 4 and LM._inside(pi_, pj_, c) != LM._inside(pi_, pj_, d):
                        return False
        if pij is not None:
            self.chosen_pos.append(pij)
        r = self._chords(k, i, j, pr)
        if pij is not None:
            self.chosen_pos.pop()
        return r


NOTOP = [False]


def run(A, w, forced, wr, cls):
    M = LM.Model(A, w)
    if NOTOP[0]:
        # 12-10 run 35: the sub-model without the top faces of the clusters (forced chords are chain/gap faces)
        M.faces = [f for f in M.faces if f['kind'] != 'top']
        M.fid = {f['id']: i for i, f in enumerate(M.faces)}
        M.pos2face = {f['pos']: i for i, f in enumerate(M.faces) if f['pos'] is not None}
        M._post_faces({s: i for i, s in enumerate(M.names)})
    S = cls(M, cap=30000)
    fc = []
    for a, b in forced:
        i, j = sorted((M.fid[a], M.fid[b]))
        fc.append((i, j))
    S.forced_chords = set(fc)
    S.forbid = set()
    S.witness_positions = wr
    S.use_l11 = True
    st = S.run()
    return st, S.nodes, getattr(S, 'pruned2', 0)


def main():
    nf2, nrl, seed = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
    if len(sys.argv) > 4 and sys.argv[4] == 'notop':
        NOTOP[0] = True
    pts = R.load_points()
    res = {}
    for fn in ['s17b_stage3_0_4', 's17b_stage3_4_25', 's17b_stage3_25_74', 's17b_stage3_74_118']:
        with gzip.open(os.path.join(S17B, fn + '.jsonl.gz'), 'rt') as fh:
            for line in fh:
                r = json.loads(line)
                res[r['i']] = r['res']
    # distinct used models (key -> (point, arrangement string, window, forced, witness run, tool))
    models = {}
    for i in sorted(res):
        rr = res[i]
        if not rr:
            continue
        arrs = None
        for s, v in rr.items():
            if v['tool'] not in ('RUNL', 'FAM2'):
                continue
            if arrs is None:
                arrs, _ = R.enumerate_point(pts[i], keep=True)
            cells, clusters, sz, rot = arrs[s]
            A = KL.Arr(cells, clusters, sz)
            if v['tool'] == 'RUNL':
                todo = [(v['info']['run'], (), v['info']['run'])]
            else:
                todo = [(ST.window_between(p, q), ((ST.face_id(A, p), ST.face_id(A, q)),), None)
                        for p, q in v['info']['unc']]
            for w, forced, wr in todo:
                key = ST.wkey(A, w, (tuple(sorted(ST._rel_ids(A, w, forced))), (), wr is not None, True))
                if key not in models:
                    models[key] = (i, s, w, forced, wr, v['tool'])
    keys = sorted(models, key=repr)
    rnd = random.Random(seed)
    f2 = [k for k in keys if models[k][5] == 'FAM2']
    rl = [k for k in keys if models[k][5] == 'RUNL']
    sample = rnd.sample(f2, min(nf2, len(f2))) + rnd.sample(rl, min(nrl, len(rl)))
    out = []
    tot = collections.Counter()
    t0 = time.time()
    arr_cache = {}
    for n, key in enumerate(sample):
        i, s, w, forced, wr, tool = models[key]
        if i not in arr_cache:
            arr_cache.clear()
            arr_cache[i] = R.enumerate_point(pts[i], keep=True)[0]
        cells, clusters, sz, rot = arr_cache[i][s]
        A = KL.Arr(cells, clusters, sz)
        if NOTOP[0]:
            NOTOP[0] = False
            st0, n0, _ = run(A, w, forced, wr, LM.Search)
            NOTOP[0] = True
            st1, n1, p1 = run(A, w, forced, wr, LM.Search)
        else:
            st0, n0, _ = run(A, w, forced, wr, LM.Search)
            st1, n1, p1 = run(A, w, forced, wr, PSearch)
        out.append((tool, st0, n0, st1, n1, p1))
        tot[tool + '_n'] += 1
        tot[tool + '_base'] += n0
        tot[tool + '_prune'] += n1
        tot[tool + '_ok'] += 1 if st1 == 'refuted' else 0
        if n % 50 == 0:
            print(n, dict(tot), '%.0f s' % (time.time() - t0), flush=True)
    print(json.dumps(dict(tot)))
    for t in ('FAM2', 'RUNL'):
        if tot[t + '_n']:
            print(t, 'models', tot[t + '_n'], 'refuted with prune', tot[t + '_ok'], 'search nodes', tot[t + '_base'],
                  '->', tot[t + '_prune'], '(%.1f%%)' % (100.0 * tot[t + '_prune'] / max(1, tot[t + '_base'])))
    json.dump(out, open(os.path.join(WD, 'fam2_%s_sample.json' % ('notop' if NOTOP[0] else 'prune')), 'w'))
    if NOTOP[0]:
        comb = sum(r[4] if r[3] == 'refuted' else r[4] + r[2] for r in out if r[0] == 'FAM2')
        print('FAM2 combined (no-top first, full model when the no-top model is not refuted):', comb,
              'refuted without tops:', sum(1 for r in out if r[0] == 'FAM2' and r[3] == 'refuted'))


if __name__ == '__main__':
    main()
