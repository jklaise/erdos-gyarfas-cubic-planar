"""R3P L9 production (12-10).

  l9_prod.py enum OUT.jsonl [POINTS]   all S17B stage-3 uses (RUNL windows, FAM2 pairs) -> normalised models
                                       (l9_prodlib.build), one JSON line per use; POINTS = 'a:b' (default all)
  l9_prod.py models USES.jsonl OUT.json  group the uses by model content -> model list (id, model dict, uses)
  l9_prod.py write MODELS.json IDS B OUTDIR   certificates (l9_cert.gen, with L11 and T6) for the models IDS
                                       ('a:b' or 'i,j,..'), split at branch nodes (blocks of <= B certificate
                                       nodes), one Lean module per model in OUTDIR (= lean/Erdos64/Planar/L9/P);
                                       appends one stats line per model to OUTDIR/../../../../../fullproof/... (stats)
Format of a module: see module_text. Certificate blocks are hex numbers decoded by L9/LcCode.decLC."""
import sys, os, json, gzip, time, collections
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import l9_lmof as LO
import l9_cert as CE
import l9_mirror as X
import l9_prodlib as PL
S17B = '/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/S17B'
import s17b_st3 as ST

WD = '/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/R3P/wd/l9/prod'
K = 17


# ------------------------------------------------------------------ uses
def stage3():
    res = {}
    for fn in ['s17b_stage3_0_4', 's17b_stage3_4_25', 's17b_stage3_25_74', 's17b_stage3_74_118']:
        with gzip.open(os.path.join(S17B, fn + '.jsonl.gz'), 'rt') as fh:
            for line in fh:
                r = json.loads(line)
                res[r['i']] = r['res']
    return res


def enum(out, lo=0, hi=10 ** 9, cap=10 ** 9):
    pts = LO.R.load_points()
    res = stage3()
    n = bad = 0
    t0 = time.time()
    with open(out, 'w') as fo:
        for i in sorted(res):
            if not (lo <= i < hi):
                continue
            rr = res[i]
            if not rr:
                continue
            if n >= cap:
                break
            arrs, _ = LO.R.enumerate_point(pts[i], keep=True)
            for s, v in sorted(rr.items()):
                if v['tool'] not in ('RUNL', 'FAM2'):
                    continue
                cells, clusters, sz, rot = arrs[s]
                A = LO.KL.Arr(cells, clusters, sz)
                if v['tool'] == 'RUNL':
                    todo = [(0, v['info']['run'], (), v['info']['run'])]
                else:
                    todo = [(j, ST.window_between(p, q), ((ST.face_id(A, p), ST.face_id(A, q)),), None)
                            for j, (p, q) in enumerate(v['info']['unc'])]
                for j, w, forced, wr in todo:
                    if n >= cap:
                        break
                    try:
                        r = PL.build(A, (cells, clusters, sz), w, forced, wr)
                        why = 'build'
                    except Exception as e:
                        r, why = None, 'exc %r' % (e,)
                    rec = dict(i=i, s=s, tool=v['tool'], j=j, w=list(w), forced=[list(f) for f in forced],
                               run=list(wr) if wr else None)
                    if r is None:
                        rec['err'] = why
                        bad += 1
                    else:
                        d, m, pre, a, W, mm = r
                        ok = LO.lmOK(a, W)
                        ok = ok[0] if isinstance(ok, tuple) else ok
                        if not ok:
                            rec['err'] = 'lmOK'
                            bad += 1
                        rec.update(a=[a.cls, a.ori, a.gl, a.word], W=W, d=d)
                    fo.write(json.dumps(rec) + '\n')
                    n += 1
            print('point', i, 'uses', n, 'bad', bad, '%.0f s' % (time.time() - t0), flush=True)
    print('DONE uses', n, 'bad', bad, '%.0f s' % (time.time() - t0), flush=True)


def models(uses_fn, out):
    by = collections.OrderedDict()
    n = 0
    for line in open(uses_fn):
        r = json.loads(line)
        n += 1
        if 'err' in r:
            continue
        key = PL.content_key(r['d'])
        if key not in by:
            by[key] = dict(d=r['d'], uses=[])
        by[key]['uses'].append({k: r[k] for k in ('i', 's', 'tool', 'j', 'w', 'forced', 'run', 'a', 'W')})
    ms = [dict(id=k, d=v['d'], uses=v['uses']) for k, v in enumerate(by.values())]
    json.dump(ms, open(out, 'w'))
    print('uses', n, 'models', len(ms))


# ------------------------------------------------------------------ certificate encoding
def toks(c, out):
    """Postorder tokens of the tree c."""
    t = c[0]
    if t == 'node':
        for k in c[1]:
            toks(k, out)
        out += [1, len(c[1])]
    elif t == 'pr':
        out.append(0)
    elif t == 'fm':
        out += [2, c[1], len(c[2])] + list(c[2])
    elif t == 't7':
        out += [3, len(c[1])] + list(c[1]) + [len(c[2])] + [x for e in c[2] for x in e]
    elif t == 't3':
        out += [4, c[1], len(c[2])] + list(c[2]) + [len(c[3])] + [x for e in c[3] for x in e]
    elif t == 't6':
        out += [5, c[1], len(c[2])] + list(c[2]) + [len(c[3])] + list(c[3])
    else:
        raise ValueError(t)
    return out


def enc(trees):
    out = []
    for c in trees:
        toks(c, out)
    assert all(0 <= x < 256 for x in out), max(out)
    n = 0
    for x in reversed(out):
        n = n * 256 + x
    return n, len(out)


def dec(n, ln):
    """Python mirror of LcCode.decLC (test)."""
    ts = [(n >> (8 * i)) & 255 for i in range(ln)]
    st, i = [], 0
    while i < len(ts):
        t = ts[i]
        if t == 0:
            st.append(('pr',)); i += 1
        elif t == 1:
            k = ts[i + 1]; kids = st[len(st) - k:] if k else []; del st[len(st) - k:]
            st.append(('node', kids)); i += 2
        elif t == 2:
            code, m = ts[i + 1], ts[i + 2]; st.append(('fm', code, ts[i + 3:i + 3 + m])); i += 3 + m
        elif t == 3:
            m = ts[i + 1]; cyc = ts[i + 2:i + 2 + m]; i += 2 + m; e = ts[i]
            ed = [(ts[i + 1 + 2 * q], ts[i + 2 + 2 * q]) for q in range(e)]; i += 1 + 2 * e
            st.append(('t7', cyc, ed))
        elif t == 4:
            v, m = ts[i + 1], ts[i + 2]; ws = ts[i + 3:i + 3 + m]; i += 3 + m; e = ts[i]
            ed = [(ts[i + 1 + 2 * q], ts[i + 2 + 2 * q]) for q in range(e)]; i += 1 + 2 * e
            st.append(('t3', v, ws, ed))
        elif t == 5:
            r, m = ts[i + 1], ts[i + 2]; vs = ts[i + 3:i + 3 + m]; i += 3 + m; e = ts[i]
            dd = ts[i + 1:i + 1 + e]; i += 1 + e
            st.append(('t6', r, vs, dd))
        else:
            raise ValueError(t)
    return st


def norm(c):
    if c[0] == 'node':
        return ('node', [norm(k) for k in c[1]])
    return tuple(list(x) if isinstance(x, (list, tuple)) and c[0] != 'pr' and not isinstance(x, int) and
                 all(isinstance(y, int) for y in x) else
                 ([tuple(e) for e in x] if isinstance(x, (list, tuple)) else x) for x in c)


# ------------------------------------------------------------------ split plan
def size(c):
    return 1 + sum(size(k) for k in c[1]) if c[0] == 'node' else 1


def ps_next(m, pre, s, k, o):
    p = m.order[k]
    if o is None:
        return CE.PS(s.par, s.msk, s.fl, s.relN | {p}, s.relE, s.ch)
    return CE.umerge(CE.umerge(CE.chordPre(m, s, p, o), o[0][0], o[1][0]), o[0][1], o[1][1])


def plan(m, pre, cert, B):
    """Spine nodes (subtree > B) as a list in bottom-up order: dict(x, k, parent, opt, segs) with segs a list of
    ('blk', opts, trees) or ('sp', opt, y)."""
    spine = []

    def walk(c, k, s, x_par, opt):
        x = len(spine)
        spine.append(None)
        opts = CE.optsOf(m, pre, s, k)
        assert len(opts) == len(c[1])
        segs, cur_o, cur_t, cur_n = [], [], [], 0
        for o, kid in zip(opts, c[1]):
            sz = size(kid)
            if kid[0] == 'node' and sz > B:
                if cur_t:
                    segs.append(('blk', cur_o, cur_t)); cur_o, cur_t, cur_n = [], [], 0
                y = walk(kid, k + 1, ps_next(m, pre, s, k, o), x, o)
                segs.append(('sp', o, y))
            else:
                if cur_t and cur_n + sz > B:
                    segs.append(('blk', cur_o, cur_t)); cur_o, cur_t, cur_n = [], [], 0
                cur_o.append(o); cur_t.append(kid); cur_n += sz
        if cur_t:
            segs.append(('blk', cur_o, cur_t))
        spine[x] = dict(x=x, k=k, parent=x_par, opt=opt, segs=segs)
        return x
    walk(cert, 0, CE.to_ps(m, pre), None, None)
    return spine


# ------------------------------------------------------------------ Lean text
def L(x):
    if isinstance(x, bool):
        return 'true' if x else 'false'
    if isinstance(x, tuple):
        return '(' + ', '.join(L(y) for y in x) + ')'
    if isinstance(x, list):
        return '[' + ', '.join(L(y) for y in x) + ']'
    return str(x)


def opt_text(o):
    if o is None:
        return 'none'
    return 'some ((%d, %d), (%d, %d))' % (o[0][0], o[0][1], o[1][0], o[1][1])


def opts_text(os_):
    return '[' + ', '.join(opt_text(o) for o in os_) + ']'


def hexn(n):
    return '0x%x' % n


def model_def(d):
    fcp = [0 if p is None else p + 1 for p in d['fpos_face']]
    return '''def M : LModel where
  nl := %d
  faces := %s
  fpos := %s
  allow := %s
  fedges := %s
  forced := %s
  cna := %s
  order := %s
  fcp := %s
  forcedCh := %s
  wit := %s
  szat := %s
  hints := []
  K := 17''' % (d['nl'], L(d['faces']), L([tuple(t) for t in d['fpos']]), L([tuple(t) for t in d['allow']]),
              L([tuple(t) for t in d['fedges']]), L([tuple(t) for t in d['forced']]), L([tuple(t) for t in d['cna']]),
              L([tuple(t) for t in d['order']]), L(fcp), L([tuple(t) for t in d['forced_chords']]), L(d['witness']),
              L(d['szat']))


MAXU = 1200


def use_lines(u, r):
    a = r['a']
    return ['-- use %d: point %d, arrangement %s, %s %d, window %s' % (u, r['i'], r['s'], r['tool'], r['j'], L(r['W'])),
            'def a%d : Arr := ⟨%s, %s, %s, %d⟩' % (u, L(a[0]), L(a[1]), L(a[2]), a[3]),
            'def W%d : List ℕ := %s' % (u, L(r['W'])),
            'theorem ok%d : lmOK a%d W%d = true := by decide +kernel' % (u, u, u),
            'theorem eq%d : lmOf a%d W%d G = M := by decide +kernel' % (u, u, u)]


def use_modules(mid, uses, pfx='P'):
    """Use modules for the uses beyond MAXU: (name, text) pairs; they import the model module."""
    out = []
    for k, lo in enumerate(range(MAXU, len(uses), MAXU)):
        part = uses[lo:lo + MAXU]
        name = 'U%05d_%02d' % (mid, k)
        t = ['''/-
Erdős Problem 64 for cubic planar graphs: L9 production model %d, uses %d-%d (agent R3P, generated by
`R3P/scripts/l9_prod.py`, 2026-12-11).
-/
module

public import Erdos64.Planar.L9.%s.M%05d

@[expose] public section

namespace Erdos64.Planar.L9.%s.%s

open Erdos64.Planar.L9 Erdos64.Planar.L9.%s.M%05d
open Erdos64.Planar.Top.R10F.Arr17K (Arr)

set_option Elab.async false
''' % (mid, lo, lo + len(part) - 1, pfx, mid, pfx, name, pfx, mid)]
        for j, r in enumerate(part):
            t += use_lines(lo + j, r)
        t.append('\nend Erdos64.Planar.L9.%s.%s\n\nend\n' % (pfx, name))
        t.append('#print axioms Erdos64.Planar.L9.%s.%s.eq%d' % (pfx, name, lo))
        out.append((name, '\n'.join(t) + '\n'))
    return out


def module_text(mid, d, uses, cert, B, ncert, pfx='P'):
    out = ['''/-
Erdős Problem 64 for cubic planar graphs: L9 production model %d (agent R3P, generated by `R3P/scripts/l9_prod.py`,
2026-12-10): %d uses, certificate of %d nodes (blocks of at most %d nodes, decoded by `decLC`).
-/
module

public import Erdos64.Planar.L9.LcCode
public import Erdos64.Planar.L9.LmWB
public import Erdos64.Planar.L9.LcF4

@[expose] public section

namespace Erdos64.Planar.L9.%s.M%05d

open Erdos64.Planar.L9
open Erdos64.Planar.Top.R10F.Arr17K (Arr)
''' % (mid, len(uses), ncert, B, pfx, mid)]
    out.append('set_option Elab.async false\n')
    if pfx == 'PT':
        out.append('set_option profiler true\nset_option profiler.threshold 100\n')
    out.append(model_def(d))
    out.append('def G : Guide := ⟨%s, %s, %s, []⟩' % (L([tuple(t) for t in d['order']]),
                                                       L([tuple(t) for t in d['forced_chords']]), L(d['witness'])))
    out.append('theorem wf : lmWF M = true := by decide +kernel')
    out.append('theorem wx : lmWX M = true := by decide +kernel')
    out.append('theorem wb : lmWB M = true := by decide +kernel')
    out.append('noncomputable def P : Prep := (lmPrep M).getD default')
    out.append('theorem hpre : lmPrep M = some P := by decide +kernel')
    if pfx == 'PT':
        for t in range(3):
            out.append('theorem tp%d : (lmPrep M).isSome = true := by decide +kernel' % t)
    m = X.M(d)
    pre, why = X.lmPrep(m)
    if size(cert) <= B:
        n, ln = enc([cert])
        out.append('noncomputable def C : LC := (decLC %s %d).headD LC.pr' % (hexn(n), ln))
        out.append('theorem ref : lcRefuted M C = true := by decide +kernel')
        out.append('theorem f4 : lcF4 M C = true := by decide +kernel')
        nb, ns = 1, 0
    else:
        sp = plan(m, pre, cert, B)
        out.append('noncomputable def S0 : PS := toPS P.st')
        # state defs in top-down order (parents first): spine list is in preorder of walk
        for nd in sp:
            if nd['parent'] is None:
                continue
            par = sp[nd['parent']]
            k = par['k']
            if nd['opt'] is None:
                out.append('noncomputable def S%d : PS := setNon S%d (M.order.getD %d (0, 0))' % (nd['x'], par['x'], k))
            else:
                ab = opt_text(nd['opt'])[5:]
                out.append('noncomputable def S%d : PS := chordPost (chordPre M S%d (M.order.getD %d (0, 0)) %s) %s'
                           % (nd['x'], par['x'], k, ab, ab))
        nb = 0
        for nd in reversed(sp):
            x, k = nd['x'], nd['k']
            parts_ch, parts_os, parts_pf, parts_f4 = [], [], [], []
            for bi, sg in enumerate(nd['segs']):
                if sg[0] == 'blk':
                    n, ln = enc(sg[2])
                    out.append('noncomputable def K%d_%d : List LC := decLC %s %d' % (x, bi, hexn(n), ln))
                    out.append('def O%d_%d : List (Option ((ℕ × ℕ) × (ℕ × ℕ))) := %s' % (x, bi, opts_text(sg[1])))
                    out.append('theorem b%d_%d : chkKidsLC M P %d S%d O%d_%d K%d_%d = true := by decide +kernel'
                               % (x, bi, k, x, x, bi, x, bi))
                    out.append('theorem g%d_%d : lcF4L M K%d_%d = true := by decide +kernel' % (x, bi, x, bi))
                    parts_ch.append('K%d_%d' % (x, bi))
                    parts_os.append('O%d_%d' % (x, bi))
                    parts_pf.append('b%d_%d' % (x, bi))
                    parts_f4.append('g%d_%d' % (x, bi))
                    nb += 1
                else:
                    o, y = sg[1], sg[2]
                    parts_ch.append('[LC.node CH%d]' % y)
                    parts_os.append('[%s]' % opt_text(o))
                    parts_f4.append('(lcF4L_one_true h%d)' % y)
                    if o is None:
                        parts_pf.append('(chkKidsLC_one_true (chkOneLC_none_node (m := M) (pre := P) (k := %d) '
                                        '(s := S%d) n%d))' % (k, x, y))
                    else:
                        parts_pf.append('(chkKidsLC_one_true (chkOneLC_some_node (m := M) (pre := P) (k := %d) '
                                        '(s := S%d) (ab := %s) n%d))' % (k, x, opt_text(o)[5:], y))

            def nest(ps):
                return ps[0] if len(ps) == 1 else '%s ++ (%s)' % (ps[0], nest(ps[1:]))

            def nestpf(ps):
                return ps[0] if len(ps) == 1 else '(chkKidsLC_append %s %s)' % (ps[0], nestpf(ps[1:]))
            def nestf4(ps):
                return ps[0] if len(ps) == 1 else '(lcF4L_append_true %s %s)' % (ps[0], nestf4(ps[1:]))
            out.append('noncomputable def CH%d : List LC := %s' % (x, nest(parts_ch)))
            out.append('theorem h%d : lcF4 M (LC.node CH%d) = true := lcF4_node_true %s' % (x, x, nestf4(parts_f4)))
            out.append('theorem n%d : chkLC M P %d S%d (LC.node CH%d) = true :=\n'
                       '  chkLC_node_true (os := %s) (by decide +kernel) (by decide +kernel)\n    %s'
                       % (x, k, x, x, nest(parts_os), nestpf(parts_pf)))
        out.append('theorem ref : lcRefuted M (LC.node CH0) = true := lcRefuted_of_pre hpre n0')
        out.append('theorem f4 : lcF4 M (LC.node CH0) = true := h0')
        ns = len(sp)
    for u, r in enumerate(uses[:MAXU]):
        out += use_lines(u, r)
    out.append('\nend Erdos64.Planar.L9.%s.M%05d\n\nend\n' % (pfx, mid))
    out.append('#print axioms Erdos64.Planar.L9.%s.M%05d.ref' % (pfx, mid))
    out.append('#print axioms Erdos64.Planar.L9.%s.M%05d.f4' % (pfx, mid))
    out.append('#print axioms Erdos64.Planar.L9.%s.M%05d.wf' % (pfx, mid))
    if uses:
        out.append('#print axioms Erdos64.Planar.L9.%s.M%05d.eq0' % (pfx, mid))
    return '\n'.join(out) + '\n', nb, ns


def write(models_fn, ids, B, outdir, stats_fn, pfx='P'):
    ms = json.load(open(models_fn))
    if ':' in ids:
        a, b = ids.split(':')
        sel = list(range(int(a), min(int(b), len(ms))))
    else:
        sel = [int(x) for x in ids.split(',')]
    os.makedirs(outdir, exist_ok=True)
    with open(stats_fn, 'a') as fs:
        for mid in sel:
            t0 = time.time()
            rec = ms[mid]
            d = rec['d']
            m = X.M(d)
            pre, why = X.lmPrep(m)
            assert pre is not None, (mid, why)
            cert = CE.gen(m, pre, pre['st'], 0)
            if cert is None:
                fs.write(json.dumps(dict(id=mid, err='no certificate')) + '\n')
                print('model', mid, 'NO CERTIFICATE', flush=True)
                continue
            cert = CE.tuple_of(cert)
            nc = CE.count(cert)
            text, nb, ns = module_text(mid, d, rec['uses'], cert, B, nc, pfx)
            fn = os.path.join(outdir, 'M%05d.lean' % mid)
            open(fn, 'w').write(text)
            st = dict(id=mid, cnodes=nc, blocks=nb, spine=ns, uses=len(rec['uses']), bytes=len(text),
                      sec=round(time.time() - t0, 2))
            fs.write(json.dumps(st) + '\n')
            fs.flush()
            print(st, flush=True)


if __name__ == '__main__':
    cmd = sys.argv[1]
    if cmd == 'enum':
        lo, hi = 0, 10 ** 9
        if len(sys.argv) > 3:
            lo, hi = [int(x) for x in sys.argv[3].split(':')]
        cap = int(sys.argv[4]) if len(sys.argv) > 4 else 10 ** 9
        enum(sys.argv[2], lo, hi, cap)
    elif cmd == 'models':
        models(sys.argv[2], sys.argv[3])
    elif cmd == 'write':
        write(sys.argv[2], sys.argv[3], int(sys.argv[4]), sys.argv[5], sys.argv[6], *(sys.argv[7:8]))


# ------------------------------------------------------------------ pair order (12-11: fail-first halves the certificates)
def order_C(d, pre):
    """Fail-first order: forced chords first, then fewer chord options, then smaller size product, ties: d's order."""
    A = [tuple(p) for p in d['order']]
    rank = {p: k for k, p in enumerate(A)}
    fset = set(tuple(p) for p in d['forced_chords'])
    size = [len(f) for f in d['faces']]
    nopt = {p: len(X.chordsOf(pre, p[0], p[1])) for p in A}
    return sorted(A, key=lambda p: (p not in fset, nopt[p], size[p[0]] * size[p[1]], rank[p]))


def mirror_ok(d, cert):
    """The Python mirror of the Lean checker accepts the certificate (12-11 repair step (a))."""
    m = X.M(d)
    pre, why = X.lmPrep(m)
    return pre is not None and CE.chkLC(m, pre, 0, CE.to_ps(m, pre), cert)


def checked_cert(d):
    """(d', cert, nodes) for the smaller certificate of orders A and C that the mirror accepts, or None."""
    m = X.M(d)
    pre, why = X.lmPrep(m)
    if pre is None:
        return None
    oc = order_C(d, pre)
    cands = []
    for o in ([tuple(p) for p in d['order']], oc):
        dd = dict(d)
        dd['order'] = [list(p) for p in o]
        mm = X.M(dd)
        pp, why = X.lmPrep(mm)
        if pp is None:
            continue
        c = CE.gen(mm, pp, pp['st'], 0)
        if c is None:
            continue
        c = CE.tuple_of(c)
        if CE.chkLC(mm, pp, 0, CE.to_ps(mm, pp), c) and CE.lcf4(mm, c):
            cands.append((CE.count(c), dd, c))
    if not cands:
        return None
    cands.sort(key=lambda t: t[0])
    n, dd, c = cands[0]
    return dd, c, n


def best_cert(d, cnodes_A=None):
    """(d', cert, nodes): the certificate with the smaller tree of orders A (d's order) and C."""
    m = X.M(d)
    pre, why = X.lmPrep(m)
    if pre is None:
        return None
    oc = order_C(d, pre)
    dc = dict(d)
    dc['order'] = [list(p) for p in oc]
    mc = X.M(dc)
    prec, why = X.lmPrep(mc)
    cc = CE.gen(mc, prec, prec['st'], 0) if prec is not None else None
    nc = CE.count(CE.tuple_of(cc)) if cc is not None else None
    if cnodes_A is not None and nc is not None and nc >= cnodes_A:
        return 'keepA'
    if cnodes_A is None:
        ca = CE.gen(m, pre, pre['st'], 0)
        na = CE.count(CE.tuple_of(ca)) if ca is not None else None
        if na is not None and (nc is None or na <= nc):
            return d, CE.tuple_of(ca), na
    if nc is None:
        return None
    return dc, CE.tuple_of(cc), nc


# ------------------------------------------------------------------ feeder
def est_sec(cnodes, uses):
    return 3.0 + cnodes * 0.0037 + uses * 0.2


def feed(models_fn, hours, B=1200, outdir='/Users/janis.klaise/git/collatz/erdos64/lean/Erdos64/Planar/L9/P'):
    """Write production modules in id order and queue them in ~30-minute manifests, lanes balanced by estimated
    time; stops after about HOURS of new work per lane (state in WD/feed_state.json, so the next call continues)."""
    import l9_q
    lanes = ['l9a', 'l9b', 'l9c']
    stf = os.path.join(WD, 'feed_state.json')
    state = json.load(open(stf)) if os.path.exists(stf) else dict(next=0, load={ln: 0.0 for ln in lanes},
                                                                   batch={ln: 0 for ln in lanes})
    ms = json.load(open(models_fn))
    stats_fn = os.path.join(WD, 'prod_stats.jsonl')
    start_load = dict(state['load'])
    pend = state.get('pend', {ln: [] for ln in lanes})
    pend_s = state.get('pend_s', {ln: 0.0 for ln in lanes})
    state['pend'], state['pend_s'] = pend, pend_s
    os.makedirs(outdir, exist_ok=True)

    def flush(ln):
        if not pend[ln]:
            return
        state['batch'][ln] += 1
        name = 'q_0000_%s_c%03d' % (ln, state['batch'][ln])
        l9_q.queue(name, [i if isinstance(i, str) else 'L9/P/M%05d' % i for i in pend[ln]],
                   outdir=os.path.join(WD, 'out', ln))
        print('queued', name, len(pend[ln]), 'modules', '%.0f s' % pend_s[ln], flush=True)
        pend[ln].clear()
        pend_s[ln] = 0.0
    with open(stats_fn, 'a') as fs:
        while state['next'] < len(ms):
            if all(state['load'][ln] - start_load[ln] >= hours * 3600 for ln in lanes):
                break
            mid = state['next']
            rec = ms[mid]
            bc = checked_cert(rec['d'])
            state['next'] = mid + 1
            if bc is None:
                fs.write(json.dumps(dict(id=mid, err='no checked certificate')) + '\n')
                fs.flush()
                print('model', mid, 'NO CERTIFICATE', flush=True)
                continue
            d, cert, nc = bc
            text, nb, ns = module_text(mid, d, rec['uses'], cert, B, nc, 'P')
            open(os.path.join(outdir, 'M%05d.lean' % mid), 'w').write(text)
            ums = use_modules(mid, rec['uses'], 'P')
            for name, t in ums:
                open(os.path.join(outdir, name + '.lean'), 'w').write(t)
            e = est_sec(nc, len(rec['uses']))
            ln = min(lanes, key=lambda x: state['load'][x])
            state['load'][ln] += e
            fs.write(json.dumps(dict(id=mid, cnodes=nc, blocks=nb, spine=ns, uses=len(rec['uses']), bytes=len(text),
                                     est=round(e, 1), lane=ln)) + '\n')
            fs.flush()
            pend[ln].append(mid)
            pend[ln].extend('L9/P/' + name for name, _ in ums)
            pend_s[ln] += e
            if pend_s[ln] >= 1800:
                flush(ln)
                json.dump(state, open(stf, 'w'))
        for ln in lanes:
            flush(ln)
        json.dump(state, open(stf, 'w'))
    print('FEED DONE next', state['next'], 'of', len(ms), 'loads (h)',
          {ln: round(v / 3600, 1) for ln, v in state['load'].items()}, flush=True)


def rewrite(models_fn, ids, B=1800, outdir='/Users/janis.klaise/git/collatz/erdos64/lean/Erdos64/Planar/L9/P'):
    ms = json.load(open(models_fn))
    names = []
    for mid in ids:
        rec = ms[mid]
        d = rec['d']
        m = X.M(d)
        pre, why = X.lmPrep(m)
        cert = CE.tuple_of(CE.gen(m, pre, pre['st'], 0))
        text, nb, ns = module_text(mid, d, rec['uses'], cert, B, CE.count(cert), 'P')
        open(os.path.join(outdir, 'M%05d.lean' % mid), 'w').write(text)
        for name, t in use_modules(mid, rec['uses'], 'P'):
            open(os.path.join(outdir, name + '.lean'), 'w').write(t)
            names.append(name)
        print('rewrote', mid, 'uses', len(rec['uses']), flush=True)
    print('USE MODULES', ' '.join(names), flush=True)


def reorder(models_fn, ids, B=1200, outdir='/Users/janis.klaise/git/collatz/erdos64/lean/Erdos64/Planar/L9/P'):
    """Rewrite the modules of the given (queued, not started) models with order C where it is at least 10% smaller.
    A module is skipped if its compile has started (an .err file in a lane folder)."""
    ms = json.load(open(models_fn))
    st = {}
    for line in open(os.path.join(WD, 'prod_stats.jsonl')):
        r = json.loads(line)
        st[r['id']] = r
    with open(os.path.join(WD, 'reorder_stats.jsonl'), 'a') as fs:
        for mid in ids:
            na = st[mid]['cnodes']
            if any(os.path.exists(os.path.join(WD, 'out', ln, 'M%05d.err' % mid)) for ln in ('l9a', 'l9b', 'l9c')):
                continue
            rec = ms[mid]
            bc = best_cert(rec['d'], na)
            if bc is None or bc == 'keepA' or bc[2] > 0.9 * na:
                fs.write(json.dumps(dict(id=mid, A=na, C=None if bc in (None, 'keepA') else bc[2], kept=True)) + '\n')
                fs.flush()
                continue
            d, cert, nc = bc
            if any(os.path.exists(os.path.join(WD, 'out', ln, 'M%05d.err' % mid)) for ln in ('l9a', 'l9b', 'l9c')):
                continue
            text, nb, ns = module_text(mid, d, rec['uses'], cert, B, nc, 'P')
            open(os.path.join(outdir, 'M%05d.lean' % mid), 'w').write(text)
            for name, t in use_modules(mid, rec['uses'], 'P'):
                open(os.path.join(outdir, name + '.lean'), 'w').write(t)
            fs.write(json.dumps(dict(id=mid, A=na, C=nc, kept=False)) + '\n')
            fs.flush()
            print('reordered', mid, na, '->', nc, flush=True)


if __name__ == '__main__' and sys.argv[1] == 'reorder':
    reorder(sys.argv[2], [int(x) for x in open(sys.argv[3]).read().split()])
if __name__ == '__main__' and sys.argv[1] == 'feed':
    feed(sys.argv[2], float(sys.argv[3]))
if __name__ == '__main__' and sys.argv[1] == 'rewrite':
    rewrite(sys.argv[2], [int(x) for x in sys.argv[3].split(',')])
