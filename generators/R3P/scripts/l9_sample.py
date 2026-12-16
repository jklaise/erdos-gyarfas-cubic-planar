"""L9 pilot (12-08): sample refuted S17B local models (RUNL windows and FAM2 pair certifications) with S17B's own
programs (S17B/, read only, imported), instrument the search (leaf reasons T3/T6/T7, distinct T7 cycles), and write
the model data for the Lean replay. Settings as S17B stage 3: cap 30,000 nodes per model, L11 on, witness prune for
RUNL. Output: wd/l9/models.json (list of models with data + Python stats).
Usage: l9_sample.py NMAX POINT [POINT ...]"""
import sys, os, json, gzip, collections, time
S17B = '/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/S17B'
sys.path.insert(0, S17B)
import s17b_common as C
import s17b_arr as R
import s17b_kill as KL
import s17b_lm as LM
import s17b_st3 as ST

K = 17
OUT = '/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/R3P/wd/l9'


class ISearch(LM.Search):
    """S17B's Search with leaf reasons recorded (same results)."""

    def __init__(self, *a, **kw):
        super().__init__(*a, **kw)
        self.reasons = collections.Counter()
        self.cycles = []

    def leaf_ok(self):
        M = self.M
        nf = self.nf
        fcyc = [self.classes(fi) for fi in range(nf)]
        edges, nbr, vf = {}, {}, {}
        for fi, cy in enumerate(fcyc):
            n = len(cy)
            for k in range(n):
                a, b = cy[k], cy[(k + 1) % n]
                e = (a, b) if a < b else (b, a)
                edges.setdefault(e, set()).add(fi)
                nbr.setdefault(a, set()).add(b)
                nbr.setdefault(b, set()).add(a)
                vf.setdefault(a, set()).add(fi)
        fcls = {}
        for i in M.fpos:
            r = self.find(i)
            fcls[r] = M.fpos[i]
            vf.setdefault(r, set()).add(-1)
        for fe in M.fedges:
            a, b = (self.find(x) for x in fe)
            e = (a, b) if a < b else (b, a)
            edges.setdefault(e, set()).add(-1)
            nbr.setdefault(a, set()).add(b)
            nbr.setdefault(b, set()).add(a)
        for v, ns in nbr.items():
            if len(ns) > 3:
                self.reasons['T3'] += 1
                return False
        if not self.t6(edges, nbr, vf, fcyc, fcls):
            self.reasons['T6'] += 1
            return False
        st, cy = LM.find_cycle_capped(nbr, [L for L in (4, 8, 16, 32) if L <= len(nbr)], self.cyc_cap)
        if st == 'found':
            self.reasons['T7'] += 1
            self.cycles.append(list(cy))
            return False
        if st == 'cap':
            self.cyc_capped = True
        self.reasons['survive'] += 1
        return True


def run_model(A, window, forced=(), witness_run=None):
    M = LM.Model(A, window)
    S = ISearch(M, cap=30000)
    fc = []
    for a, b in forced:
        i, j = sorted((M.fid[a], M.fid[b]))
        fc.append((i, j))
    S.forced_chords = set(fc)
    S.forbid = set()
    S.witness_positions = witness_run
    S.use_l11 = True
    t0 = time.process_time()
    st = S.run()
    dt = time.process_time() - t0
    return st, M, S, dt


def export(A, M, S, st, dt, kind, point, arr, window, forced):
    faces = M.faces
    cyc_set = set()
    hints = []
    for cy in S.cycles:
        n = len(cy)
        rots = [tuple(cy[k:] + cy[:k]) for k in range(n)]
        rr = cy[::-1]
        rots += [tuple(rr[k:] + rr[:k]) for k in range(n)]
        key = min(rots)            # 12-08: canonical cyclic sequence (a vertex set alone loses the cycle order)
        if key not in cyc_set:
            cyc_set.add(key)
            hints.append(cy)
    return {
        'kind': kind, 'point': point, 'arr': arr, 'window': window, 'status': st,
        'nl': M.nl, 'names': M.names,
        'faces': [f['cyc'] for f in faces], 'fsize': [f['size'] for f in faces],
        'fkind': [f['kind'] for f in faces], 'fpos_face': [f['pos'] for f in faces],
        'fids': [f['id'] for f in faces],
        'fpos': sorted([i, p] for i, p in M.fpos.items()),
        'allow': sorted([i, m] for i, m in M.allow.items()),
        'fedges': sorted(sorted(e) for e in M.fedges),
        'forced': [list(x) for x in M.forced],
        'cna': sorted([i, j] for (i, j), r in S.rel.items() if r == 'non'),
        'order': [list(p) for p in S.order],
        'forced_chords': sorted(list(p) for p in S.forced_chords),
        'witness': S.witness if S.witness else [],
        'szat': [0 if A.sz[p] == 'B' else A.sz[p] for p in range(K)],
        'hints': hints,
        'stats': {'nodes': S.nodes, 'leaves': S.leaves, 'pruned': S.pruned, 'reasons': dict(S.reasons),
                  'ncycles': len(hints), 'cyc_capped': S.cyc_capped, 'cpu_s': round(dt, 4), 'nunc': len(S.order),
                  'nfaces': len(faces), 'skipped_gaps': M.skipped_gaps},
    }


def main():
    nmax = int(sys.argv[1])
    points = [int(x) for x in sys.argv[2:]]
    os.makedirs(OUT, exist_ok=True)
    pts = R.load_points()
    surv = {}
    with gzip.open(os.path.join(S17B, 's17b_stage2_survivors.jsonl.gz'), 'rt') as fh:
        for line in fh:
            r = json.loads(line)
            surv[r['i']] = r['survivors']
    seen = set()
    models = []
    per_point = max(1, nmax // len(points))
    for i in points:
        ss = surv.get(i, [])
        if not ss:
            continue
        arrs, _ = R.enumerate_point(pts[i], keep=True)
        got = 0
        for s in ss:
            if got >= per_point or len(models) >= nmax:
                break
            cells, clusters, sz, rot = arrs[s]
            A = KL.Arr(cells, clusters, sz)
            done = False
            for pos, bnd in ST.runl_candidates(A):
                key = ST.wkey(A, pos, ((), (), True, True))
                st, M, S, dt = run_model(A, pos, witness_run=pos)
                if st == 'refuted':
                    if key not in seen:
                        seen.add(key)
                        models.append(export(A, M, S, st, dt, 'RUNL', i, s, pos, []))
                        got += 1
                    done = True
                    break
            if done:
                continue
            fams = ST.blocked_families(A)
            for u, fam in fams:
                for p, q in u:
                    w = ST.window_between(p, q)
                    forced = ((ST.face_id(A, p), ST.face_id(A, q)),)
                    key = ST.wkey(A, w, (tuple(sorted(ST._rel_ids(A, w, forced))), (), False, True))
                    if key in seen:
                        continue
                    st, M, S, dt = run_model(A, w, forced=forced)
                    if st == 'refuted':
                        seen.add(key)
                        models.append(export(A, M, S, st, dt, 'FAM2', i, s, w, [list(forced[0])]))
                        got += 1
                if got >= per_point:
                    break
        print(i, 'models so far', len(models), flush=True)
    json.dump(models, open(os.path.join(OUT, 'models.json'), 'w'))
    agg = collections.Counter()
    for m in models:
        agg['n_' + m['kind']] += 1
        for k, v in m['stats']['reasons'].items():
            agg[k] += v
        agg['nodes'] += m['stats']['nodes']
        agg['leaves'] += m['stats']['leaves']
        agg['pruned'] += m['stats']['pruned']
        agg['cpu_ms'] += int(1000 * m['stats']['cpu_s'])
    print(json.dumps(dict(agg)))
    print('max nodes', max(m['stats']['nodes'] for m in models), 'max ncycles', max(m['stats']['ncycles'] for m in models),
          'max labels', max(m['nl'] for m in models), 'max faces', max(m['stats']['nfaces'] for m in models),
          'max unc', max(m['stats']['nunc'] for m in models))


if __name__ == '__main__':
    main()
