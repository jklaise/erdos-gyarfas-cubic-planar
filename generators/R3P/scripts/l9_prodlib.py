"""R3P production library (12-10): the local model of one S17B use (arrangement, window, forced chords, RUNL run) in
the normalised form of the Lean builder `lmOf` (l9_lmof.lmOf), with its guide computed on the model itself:
  * forced chords: S17B face ids -> descriptors -> face indices of the model;
  * witness (RUNL): S17B's boundary labels of the run -> model labels;
  * order: the UNC pairs of the base model (as `lmPrep` computes them), sorted by S17B's priority (forced first, cyclic
    distance of the face positions, product of the sizes), ties by the pair.
build(A, raw, w, forced_ids, run) -> (d, m, pre) with d the model dict (l9_mirror format), m = l9_mirror.M(d),
pre = l9_mirror.lmPrep(m)."""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import l9_lmof as LO
import l9_mirror as X

K = 17


def desc_of_fid(A, a, fid):
    """S17B face id -> descriptor of the model."""
    if fid[0] == 'g':
        return ('gp', int(fid[1:]))
    ci, nm = fid[1:].split('.', 1)
    ci = int(ci)
    key = LO.C.CLASS_KEY[A.clusters[ci]['cls']]
    names = [n for n, _, _ in LO.BYKEY[key]['faces']] if key != 17 else [n for n, _, _ in LO.FROZEN.VARIANT17['faces']]
    return ('cl', ci, names.index(nm))


def unc_of(m):
    st = X.initLS(m)
    for a, b in m.forced:
        st = X.lmMerge(m, st, a, b)
        if st is None:
            return None
    nf = len(m.faces)
    unc = []
    for i in range(nf):
        for j in range(i + 1, nf):
            com = X.commonC(m, st, i, j)
            if len(com) == 2:
                c0, c1 = com
                if X.consecC(X.classesOf(m, st, i), c0, c1) and X.consecC(X.classesOf(m, st, j), c0, c1):
                    st = st.copy(rel=[((i, j), (c0, c1))] + st.rel)
                else:
                    return None
            elif len(com) != 0:
                return None
            elif (i, j) in m.cna:
                st = st.copy(rel=[((i, j), None)] + st.rel)
            else:
                unc.append((i, j))
    return unc


def build(A, raw, w, forced_ids, run):
    cells, clusters, sz = raw
    a = LO.arr_of_s17b(cells, clusters, sz)
    W = sorted(set(p % K for p in w))
    mm = LO.lmOf(a, W)
    ds = mm['descs']
    idx_d = {d: i for i, d in enumerate(ds)}
    fch = []
    for f1, f2 in forced_ids:
        i, j = idx_d[desc_of_fid(A, a, f1)], idx_d[desc_of_fid(A, a, f2)]
        fch.append((min(i, j), max(i, j)))
    wit = []
    if run:
        M = LO.LM.Model(A, w)
        S = LO.LM.Search(M, cap=10)
        if not S.prepare():
            return None
        freeof = {}
        for f in M.faces:
            if f['kind'] == 'gap':
                freeof[f['pos']] = sum(1 for x in f['cyc'] if M.names[x][0] == 'g')
        idx_l = {x: k for k, x in enumerate(mm['names'])}
        wit = [idx_l[LO.map_label(M.names[x], A, freeof)] for x in S.boundary_labels(run)]
    d = dict(nl=mm['nl'], faces=mm['faces'], fpos=[list(t) for t in mm['fpos']], allow=[list(t) for t in mm['allow']],
             fedges=[list(t) for t in mm['fedges']], forced=[list(t) for t in mm['forced']],
             cna=[list(t) for t in mm['cna']], order=[],
             fpos_face=[None if q == 0 else q - 1 for q in mm['fcp']],
             forced_chords=[list(p) for p in sorted(set(fch))], witness=wit, szat=mm['szat'], hints=[])
    m0 = X.M(d)
    unc = unc_of(m0)
    if unc is None:
        return None
    pos = []
    for dd in ds:
        p = LO.fdPos(a, dd)
        if p is None:
            T = a.slotT(dd[1])
            p = (a.startOf(dd[1])) % K
        pos.append(p)
    size = [len(f) for f in mm['faces']]
    fset = set(tuple(p) for p in d['forced_chords'])

    def prio(pr):
        i, j = pr
        dd = min((pos[i] - pos[j]) % K, (pos[j] - pos[i]) % K)
        return (0 if pr in fset else 1, dd, size[i] * size[j], pr)
    d['order'] = [list(p) for p in sorted(unc, key=prio)]
    m = X.M(d)
    pre, why = X.lmPrep(m)
    if pre is None:
        return None
    return d, m, pre, a, W, mm


def content_key(d):
    return repr((d['nl'], d['faces'], d['fpos'], d['allow'], d['fedges'], d['forced'], d['cna'], d['order'],
                 d['fpos_face'], d['forced_chords'], d['witness'], d['szat']))
