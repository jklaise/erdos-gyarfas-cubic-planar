"""RP27 placeholder matching, part 4 (12-11 06:2x): every leaf of plc_all2.jsonl against R3P's use index
(R3P/wd/l9/prod/use_index.jsonl, read only; R3P replaces models under NEW module names, e.g. M00264b).
A leaf whose arrangement (cls, ori, gl, word) is in the use index takes ONLY the index uses. A leaf that is not in the
index keeps its earlier uses (plc_all3_m.jsonl: models.json, the X use modules, the new models), as a fallback.
Entries carry the module names:
  "runl": [[model, k, USEMOD, MODELMOD], ...]
  "fam2": [[model, k, i, j, p, q, USEMOD, MODELMOD], ...]
USEMOD holds def a<k> (M, U or X module); MODELMOD is the model module (USEMOD itself for an M module, else the
L9.P.M... module that USEMOD imports). (i, j) = forcedCh and p, q = (W[0] + fcp[i] - 1) % 17 come from the Lean source
of MODELMOD (None if the source does not exist yet). Checks: def a<k> exists in USEMOD and its arrangement is the leaf's
(else the entry is dropped and counted).
Output: plc_all4_m.jsonl. Usage: plc_match4.py"""
import json, os, re, glob, collections

W = '/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/RP27/PLC/wd/'
IDX = '/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/R3P/wd/l9/prod/use_index.jsonl'
LP = '/Users/janis.klaise/git/collatz/erdos64/lean/Erdos64/Planar/L9/P/'
SRC = {}


def src(name):
    if name not in SRC:
        p = LP + name + '.lean'
        SRC[name] = open(p).read() if os.path.exists(p) else None
    return SRC[name]


def key(cls, ori, gl, word):
    return (tuple(cls), tuple(bool(x) for x in ori), tuple(gl), int(word))


RA = r'\ndef a%d : Arr := ⟨\[([^\]]*)\], \[([^\]]*)\], \[([^\]]*)\], (\d+)⟩'


ARRS = {}
RAA = re.compile(r'\ndef a(\d+) : Arr := ⟨\[([^\]]*)\], \[([^\]]*)\], \[([^\]]*)\], (\d+)⟩')


def arrs(name):
    """k -> arrangement (cls, ori, gl, word) of every def a<k> of the module source (parsed once)."""
    if name not in ARRS:
        s = src(name) or ''
        ARRS[name] = {int(x.group(1)): (tuple(int(t) for t in x.group(2).split(', ')),
                                         tuple(t == 'true' for t in x.group(3).split(', ')),
                                         tuple(int(t) for t in x.group(4).split(', ')), int(x.group(5)))
                      for x in RAA.finditer(s)}
    return ARRS[name]


def arr_at(name, k):
    return arrs(name).get(k)


def model_of(usemod):
    """The model module of a use module: itself (M...), the M module that it imports, or (no source yet) the name
    with U/X -> M and without the _NN suffix (U00026_03 -> M00026, U00264b_00 -> M00264b)."""
    if usemod.startswith('M'):
        return usemod
    s = src(usemod)
    x = re.search(r'\npublic import Erdos64\.Planar\.L9\.P\.(M\w+)', s) if s else None
    if x:
        return x.group(1)
    y = re.match(r'^[UX](\d{5}[a-z]*)_\d+$', usemod)
    return 'M' + y.group(1) if y else None


UF = {}


def ufiles(mm):
    if mm not in UF:
        UF[mm] = sorted(os.path.basename(p)[:-5] for p in glob.glob(LP + 'U%s_*.lean' % mm[1:]))
    return UF[mm]


def holder(usemod, mm, k, lk):
    """The module that really holds def a<k> with the leaf arrangement: the index module, else the model module, else
    a U file of the model (the 04:34 index names U files for uses that the compiled M file holds, e.g. M00026)."""
    cands = [usemod] + ([mm] if mm else []) + (ufiles(mm) if mm else [])
    for c in cands:
        if src(c) and arr_at(c, k) == lk:
            return c
    return usemod


MODEL = {}


def model_data(mm):
    """(forcedCh, fcp) of the model module, from its Lean source."""
    if mm not in MODEL:
        s = src(mm)
        fc = re.search(r'\n  forcedCh := \[([^\]]*)\]', s) if s else None
        fp = re.search(r'\n  fcp := \[([^\]]*)\]', s) if s else None
        if fc and fp:
            pairs = [tuple(int(t) for t in x) for x in re.findall(r'\((\d+), (\d+)\)', fc.group(1))]
            fcp = [int(t) for t in fp.group(1).split(', ')] if fp.group(1).strip() else []
            MODEL[mm] = (pairs, fcp)
        else:
            MODEL[mm] = None
    return MODEL[mm]


def usemod_of_old(m, k, xm):
    """The module holding def a<k> for an old entry (X module given, else M file or a U file)."""
    if xm:
        return xm
    mm = 'M%05d' % m
    for name in [mm] + sorted(os.path.basename(p)[:-5] for p in glob.glob(LP + 'U%05d_*.lean' % m)):
        if k in arrs(name):
            return name
    return mm


def entry(model, k, tool, W_, usemod, st, lk):
    mm = model_of(usemod)
    um = holder(usemod, mm, k, lk)
    if um != usemod:
        st['holder_moved'] += 1
    usemod = um
    a = arr_at(usemod, k)
    if a is not None and a != lk:
        st['k_mismatch'] += 1
        return None
    if tool == 'RUNL':
        return [model, k, usemod, mm]
    i = j = p = q = None
    md = model_data(mm) if mm else None
    if md and len(md[0]) == 1:
        i, j = md[0][0]
        fcp = md[1]
        wb = W_[0] if W_ else 0
        fi = fcp[i] if i < len(fcp) else 0
        fj = fcp[j] if j < len(fcp) else 0
        p = (wb + fi - 1) % 17 if fi else None
        q = (wb + fj - 1) % 17 if fj else None
    return [model, k, i, j, p, q, usemod, mm]


def main():
    st = collections.Counter()
    idx = collections.defaultdict(list)
    if os.path.exists(IDX):
        for line in open(IDX):
            u = json.loads(line)
            idx[key(u['cls'], u['ori'], u['gl'], u['word'])].append(u)
            st['index_uses'] += 1
    old = {}
    for line in open(W + 'plc_all3_m.jsonl'):
        r = json.loads(line)
        old[(r['code'], key(r['order'], r['ori'], r['gl'], r['word']))] = r
    with open(W + 'plc_all4_m.jsonl.tmp', 'w') as fo:
        for line in open(W + 'plc_all2.jsonl'):
            r = json.loads(line)
            lk = key(r['order'], r['ori'], r['gl'], r['word'])
            runl, fam2 = [], []
            if lk in idx:
                st['leaf_index'] += 1
                for u in idx[lk]:
                    um = u['module'].rsplit('.', 1)[1]
                    e = entry(u['model'], u['use'], u['tool'], u.get('W') or [], um, st, lk)
                    if e is None:
                        continue
                    (runl if u['tool'] == 'RUNL' else fam2).append(e)
            else:
                o = old.get((r['code'], lk))
                st['leaf_fallback'] += 1
                if o:
                    for e in o['runl']:
                        um = usemod_of_old(e[0], e[1], e[2] if len(e) > 2 else None)
                        x = entry(e[0], e[1], 'RUNL', [], um, st, lk)
                        if x:
                            runl.append(x)
                    for u in o['fam2']:
                        um = usemod_of_old(u[0], u[1], u[6] if len(u) > 6 else None)
                        x = [u[0], u[1], u[2], u[3], u[4], u[5], um, model_of(um)]
                        if arr_at(um, u[1]) not in (None, lk):
                            st['k_mismatch'] += 1
                            continue
                        fam2.append(x)
            r['runl'], r['fam2'] = runl, fam2
            st['leaf_' + ('runl' if runl else ('fam2' if fam2 else 'none'))] += 1
            fo.write(json.dumps(r) + '\n')
    os.replace(W + 'plc_all4_m.jsonl.tmp', W + 'plc_all4_m.jsonl')
    print(json.dumps(dict(st)))


main()
