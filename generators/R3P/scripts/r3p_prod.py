"""R3P production (Step 2 (c)): shortened (all-k) R3 runs for sorted =P key pairs, plus the exact runs of the open
classes of the survivor pairs at the given sizes. Writes Lean modules into OUTDIR (HK/S4/R3S/) and a JSON line per
pair into OUTDIR/../../../../../fullproof/lean/R3P/wd/prod_<TAG>.jsonl (stats, module list).

Shortened runs: for B = ctcC k1 + ctcC k2 (24 -> 1, 27 -> 1, else 0), every orientation o and every
(s1, s2) with (s1 - 2)^+ + (s2 - 2)^+ <= 4B, a run at K = m1 + m2 + s1 + s2, a = m1 + s1 (transferable leaves: CTC
mode S, anchored t1, wl2, dl, acc; no t1f, no h235; leaf order 'cheap'). A class (o, g1, g2) is closed when all its
offset runs close; open classes (survivor pairs) get exact runs (mode D, t1f allowed) at each size of SIZES.
Lean per pair: parts R3S_<k1>_<k2>_pNN (SRun groups / split runs, import R3CertS), parts R3X_<k1>_<k2>_n<N>_pNN
(exact runs, import R3Cert), pair module R3S_<k1>_<k2> (imports R3ShortTop + parts): either
`r3S_<k1>_<k2>_pair : ∀ n ≤ 128, R3PairAt (unfolded)` (no open class) or `r3S_<k1>_<k2>_n<N>_pair` per size.
Usage: r3p_prod.py OUTDIR TAG SIZES k1,k2 [k1,k2 ...]   (SIZES e.g. 20-24 or 20-24,25-31)"""
import sys, os, json, time, collections
_A = list(sys.argv)
sys.argv = ['x']
exec(open('/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/R3P/scripts/r3p_gen.py').read().rsplit(
    "if __name__ == '__main__':", 1)[0])
exec(open('/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/R3P/scripts/r3p_write.py').read().rsplit(
    "if __name__ == '__main__':", 1)[0])
sys.argv = _A
LEAF_ORDER[0] = 'cheap'
CTF = {24: 1, 27: 1}
GSIZE, PSIZE = 300, 3000
WD = '/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/R3P/wd'
_h235 = h235_witness


def offsets(B):
    return [(s1, s2) for s1 in range(3 + 4 * B) for s2 in range(3 + 4 * B)
            if max(0, s1 - 2) + max(0, s2 - 2) <= 4 * B]


def rleaf_full_S(P, st2):
    s = survivor(P, st2, 'S')
    if s is not None:
        kind, text = s
        if kind == 'dl':
            return ('dl', text.replace('YCert.dl', 'RCert.dl'))
        return (kind, 'RCert.x (%s)' % text)
    return None


_rleaf_full_D = rleaf_full


def gen_run(k1, k2, o, K, a, mode):
    """One run (mode 'S': shortened kinds; 'D': exact kinds). Returns a run dict with a structured tree."""
    global rleaf_full, h235_witness
    if mode == 'S':
        rleaf_full, h235_witness = rleaf_full_S, (lambda P, st: None)
    else:
        rleaf_full, h235_witness = _rleaf_full_D, _h235
    set_mode(mode)
    P = em.mkP(k1, k2, OO[o], K, a)
    nc = row_wits(P)
    ncset = set(sv for sv, _ in nc)
    P.order = late_order(P, ncset)
    stats = collections.Counter()
    opens = []
    st0 = g.init_state(P)
    if not P.order:
        t = 'RCert.acc' if not shared(P, st0) else 'RCert.open'
        if t == 'RCert.open':
            stats['OPEN'] += 1
    else:
        root = rleaf_partial(P, st0)
        if root is not None:
            t = root[1]
        else:
            t = emit_r(P, st0, 0, ncset, stats, opens)
    return {'o': o, 'K': K, 'a': a, 'order': ', '.join('(%d, %d)' % sv for sv in P.order),
            'nc': ', '.join('((%d, %d), (%d, %d))' % (sv[0], sv[1], w[0], w[1]) for sv, w in nc),
            'tree': t, 'leaves': tleaves(t), 'open': stats.get('OPEN', 0)}


def run_text_s(r, tree_text):
    return '⟨%d, %d, %d, [%s], [%s], %s⟩' % (r['o'], r['K'], r['a'], r['order'], r['nc'], tree_text)


class SplitS(Split):
    """A split shortened run: the tree as in `Split`, then the `rOK` fact and `sRunChk`."""

    def build(self):
        r = self.r
        P, NC = self.nm + '_P', self.nm + '_nc'
        self.decls.append('def %s : Pair := pairOf (tdxT1 %d %d) (tdxT2 %d %d) %d %d [%s]\n' % (
            P, self.k1, r['o'], self.k2, r['o'], r['K'], r['a'], r['order']))
        self.decls.append('def %s : List ((ℕ × ℕ) × (ℕ × ℕ)) := [%s]\n' % (NC, r['nc']))
        td, tp = self.node(r['tree'], 0, '(initState %s)' % P)
        self.decls.append('theorem %s_top : chkTopR true %s %s %s = true :=\n  r_top_split (P := %s) (nc := %s) '
                          '(c := %s) (by decide +kernel) %s\n' % (self.nm, P, NC, td, P, NC, td, tp))
        self.decls.append('theorem %s_rok : rOK %s = true := by decide +kernel\n' % (self.nm, td))
        self.decls.append('def %s : SRun := ⟨%d, %d, %d, [%s], %s, %s⟩\n' % (
            self.nm, r['o'], r['K'], r['a'], r['order'], NC, td))
        self.decls.append(('theorem %s_ok : sRunChk %d %d %s = true := by\n'
                           '  show (chkTopR true %s %s %s && rOK %s) = true\n'
                           '  simp only [%s_top, %s_rok, Bool.and_self]\n') % (
            self.nm, self.k1, self.k2, self.nm, P, NC, td, td, self.nm, self.nm))
        return self.decls


class SplitX(Split):
    """A split exact run at length n (as the pilot)."""
    pass


def pack(runs, nm, k1, k2, kind, n=None):
    """Bodies of part modules for a run list: groups of runs up to GSIZE leaves per decide, larger runs split.
    Returns ([(part_body, leaves)], list names, ok names)."""
    items, cur, curl = [], [], 0
    for r in runs:
        if r['leaves'] > GSIZE and not isinstance(r['tree'], str):
            items.append(('split', r, r['leaves']))
            continue
        if cur and curl + r['leaves'] > GSIZE:
            items.append(('group', cur, curl))
            cur, curl = [], 0
        cur.append(r)
        curl += r['leaves']
    if cur:
        items.append(('group', cur, curl))
    parts, cur, curl = [], [], 0
    for it in items:
        if cur and curl + it[2] > PSIZE:
            parts.append(cur)
            cur, curl = [], 0
        cur.append(it)
        curl += it[2]
    if cur:
        parts.append(cur)
    out, names, oks = [], [], []
    gi, si = 0, 0
    for part in parts:
        body, pl = [], 0
        for it in part:
            pl += it[2]
            if it[0] == 'group':
                gi += 1
                gname = '%s_g%03d' % (nm, gi)
                if kind == 'S':
                    body.append('set_option maxRecDepth 8000 in\ndef %s : List SRun := [\n  %s]\n' % (
                        gname, ',\n  '.join(run_text_s(r, ttext(r['tree'])) for r in it[1])))
                    body.append('theorem %s_ok : (%s).all (sRunChk %d %d) = true := by decide +kernel\n' % (
                        gname, gname, k1, k2))
                else:
                    body.append('set_option maxRecDepth 8000 in\ndef %s : List RRun := [\n  %s]\n' % (
                        gname, ',\n  '.join(run_text(r, ttext(r['tree'])) for r in it[1])))
                    body.append('theorem %s_ok : (%s).all (r3RunChk %d %d %d) = true := by decide +kernel\n' % (
                        gname, gname, k1, k2, n))
                names.append(gname)
                oks.append(gname + '_ok')
            else:
                si += 1
                sname = '%s_r%03d' % (nm, si)
                if kind == 'S':
                    body.extend(SplitS(sname, k1, k2, it[1]['K'], it[1]).build())
                else:
                    body.extend(Split(sname, k1, k2, n, it[1]).build())
                names.append('[%s]' % sname)
                oks.append(sname + '_ok')
        out.append((body, pl))
    return out, names, oks


HEADS = '''/-
Erdős Problem 64 for cubic planar graphs: shortened R3 runs of the pair (%d,%d)%s (agent R3P, generated by
`R3P/scripts/r3p_prod.py`).
-/
module

%s

@[expose] public section

namespace Erdos64.Planar.HK.S3.Tree

open Erdos64.Planar.HK.S3
'''

STATEMENT = ('∀ (f : H.ρ.Face) (c1 c2 : Cluster H f) (o a : ℕ), o < 4 → c1.T = tdxT1 %d o →\n'
             '      c2.T = tdxT2 %d o → H.ρ.faceLen f = %s → tdxM %d ≤ a → a + tdxM %d ≤ %s →\n'
             '      c2.d₀ = H.ρ.fdart c1.d₀ a → c1 ∈ PiF H f → c2 ∈ PiF H f →\n'
             '      ∀ (v : Fin c1.T.n) (w : Fin c2.T.n), c1.φ v = c2.φ w → c1.φ v ∈ H.ρ.faceVerts f')


def simp_ok(lname, names, oks, chk):
    return ('theorem %s_ok : (%s).all (%s) = true := by\n  simp only [%s, List.all_append, List.all_cons, '
            'List.all_nil, %s, Bool.and_self, Bool.and_true]\n') % (lname, lname, chk, lname, ', '.join(oks))


def write_pair(k1, k2, sruns, cls_closed, xruns_by_n, outdir):
    """Write the modules of one pair; return the module list (in compile order)."""
    mods = []
    nmS = 'r3S_%d_%d' % (k1, k2)
    partsS, namesS, oksS = pack(sruns, nmS, k1, k2, 'S')
    for pi, (body, pl) in enumerate(partsS, 1):
        mname = 'R3S_%d_%d_p%02d' % (k1, k2, pi)
        text = HEADS % (k1, k2, ', part %d of %d (%d leaves)' % (pi, len(partsS), pl),
                        'public import Erdos64.Planar.HK.S4.R3CertS')
        text += '\n' + '\n'.join(body) + '\nend Erdos64.Planar.HK.S3.Tree\n\nend\n'
        open(os.path.join(outdir, mname + '.lean'), 'w').write(text)
        mods.append(mname)
    xinfo = {}
    for n, xruns in sorted(xruns_by_n.items()):
        nmX = 'r3X_%d_%d_n%d' % (k1, k2, n)
        partsX, namesX, oksX = pack(xruns, nmX, k1, k2, 'X', n) if xruns else ([], [], [])
        for pi, (body, pl) in enumerate(partsX, 1):
            mname = 'R3X_%d_%d_n%d_p%02d' % (k1, k2, n, pi)
            text = HEADS % (k1, k2, ', exact runs at face length %d, part %d of %d (%d leaves)' % (
                n, pi, len(partsX), pl), 'public import Erdos64.Planar.HK.S4.R3Cert')
            text += '\n' + '\n'.join(body) + '\nend Erdos64.Planar.HK.S3.Tree\n\nend\n'
            open(os.path.join(outdir, mname + '.lean'), 'w').write(text)
            mods.append(mname)
        xinfo[n] = (nmX, namesX, oksX)
    imports = ['public import Erdos64.Planar.HK.S4.R3ShortTop'] + [
        'public import Erdos64.Planar.HK.S4.R3S.%s' % m for m in mods]
    text = HEADS % (k1, k2, '', '\n'.join(imports))
    text += '\nvariable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]\n\n'
    text += 'def %s : List SRun := %s\n\n' % (nmS, ' ++ '.join(namesS) if namesS else '[]')
    if namesS:
        text += simp_ok(nmS, namesS, oksS, 'sRunChk %d %d' % (k1, k2)) + '\n'
    else:
        text += 'theorem %s_ok : (%s).all (sRunChk %d %d) = true := rfl\n\n' % (nmS, nmS, k1, k2)
    text += 'theorem %s_dat : ctcPairData %d %d = true := by decide +kernel\n\n' % (nmS, k1, k2)
    text += 'theorem %s_B : r3B %d %d = ctcC %d + ctcC %d := by decide +kernel\n\n' % (nmS, k1, k2, k1, k2)
    thms = []
    if not xruns_by_n:
        text += 'theorem %s_cov : sCoverAll %d %d %s = true := by decide +kernel\n\n' % (nmS, k1, k2, nmS)
        text += ('/-- **R3 for the pair (%d,%d) at every face length `n ≤ 128`** (shortened runs). -/\n'
                 'theorem %s_pair (H : HK.HKData G) : ∀ n, n ≤ 128 →\n    %s :=\n'
                 '  r3_pairAt_allS H %d %d %s %s_ok %s_cov %s_dat %s_B\n\n') % (
            k1, k2, nmS, STATEMENT % (k1, k2, 'n', k1, k2, 'n'), k1, k2, nmS, nmS, nmS, nmS, nmS)
        thms.append(nmS + '_pair')
    else:
        cl = ', '.join('(%d, %d, %d)' % c for c in cls_closed)
        text += 'def %s_cls : List (ℕ × ℕ × ℕ) := [%s]\n\n' % (nmS, cl)
        text += ('theorem %s_clsok : (%s_cls).all (fun c => sClassOK %d %d c.1 c.2.1 c.2.2 %s) = true := '
                 'by decide +kernel\n\n') % (nmS, nmS, k1, k2, nmS)
        for n, (nmX, namesX, oksX) in sorted(xinfo.items()):
            text += 'def %s : List RRun := %s\n\n' % (nmX, ' ++ '.join(namesX) if namesX else '[]')
            if namesX:
                text += simp_ok(nmX, namesX, oksX, 'r3RunChk %d %d %d' % (k1, k2, n)) + '\n'
            else:
                text += 'theorem %s_ok : (%s).all (r3RunChk %d %d %d) = true := rfl\n\n' % (nmX, nmX, k1, k2, n)
            text += 'theorem %s_cov : r3CoverMix %d %d %d %s_cls %s = true := by decide +kernel\n\n' % (
                nmX, k1, k2, n, nmS, nmX)
            text += ('/-- **R3 for the pair (%d,%d) at face length %d** (shortened and exact runs). -/\n'
                     'theorem %s_n%d_pair (H : HK.HKData G) :\n    %s :=\n'
                     '  r3_pairAt_mix H %d %d %d %s %s %s_cls %s_ok %s_ok %s_clsok %s_cov %s_dat %s_B '
                     '(by decide)\n\n') % (
                k1, k2, n, nmS, n, STATEMENT % (k1, k2, str(n), k1, k2, str(n)), n, k1, k2, nmS, nmX, nmS,
                nmS, nmX, nmS, nmX, nmS, nmS)
            thms.append('%s_n%d_pair' % (nmS, n))
    text += 'end Erdos64.Planar.HK.S3.Tree\n\nend\n\n' + ''.join(
        '#print axioms Erdos64.Planar.HK.S3.Tree.%s\n' % t for t in thms)
    fname = 'R3S_%d_%d' % (k1, k2)
    open(os.path.join(outdir, fname + '.lean'), 'w').write(text)
    mods.append(fname)
    return mods, thms


def do_pair(k1, k2, sizes, outdir):
    t0 = time.process_time()
    m1, m2 = len(em.T[k1]['path']), len(em.T[k2]['path'])
    B = CTF.get(k1, 0) + CTF.get(k2, 0)
    sruns_all = {}
    for o in range(4):
        for (s1, s2) in offsets(B):
            sruns_all[(o, s1, s2)] = gen_run(k1, k2, o, m1 + m2 + s1 + s2, m1 + s1, 'S')
    closed, openc = [], []
    for o in range(4):
        for g1 in range(3):
            for g2 in range(3):
                ok = all(not sruns_all[(o, g1 + t1, g2 + t2)]['open']
                         for t1 in range(4 * B + 1) for t2 in range(4 * B + 1 - t1))
                (closed if ok else openc).append((o, g1, g2))
    keep = set()
    for (o, g1, g2) in closed:
        for t1 in range(4 * B + 1):
            for t2 in range(4 * B + 1 - t1):
                keep.add((o, g1 + t1, g2 + t2))
    sruns = [sruns_all[k] for k in sorted(keep)]
    assert all(not r['open'] for r in sruns)
    xruns_by_n, xopen = {}, 0
    if openc:
        oset = set(openc)
        for n in sizes:
            xr = []
            for o in range(4):
                for a in range(m1, n - m2 + 1):
                    if (o, min(a - m1, 2), min(n - a - m2, 2)) in oset:
                        r = gen_run(k1, k2, o, n, a, 'D')
                        xopen += r['open']
                        xr.append(r)
            xruns_by_n[n] = xr
    if xopen:
        return {'pair': [k1, k2], 'error': 'open exact states', 'xopen': xopen}
    mods, thms = write_pair(k1, k2, sruns, closed, xruns_by_n, outdir)
    return {'pair': [k1, k2], 'B': B, 'sruns': len(sruns), 'sleaves': sum(r['leaves'] for r in sruns),
            'open_classes': openc, 'xruns': {n: len(v) for n, v in xruns_by_n.items()},
            'xleaves': {n: sum(r['leaves'] for r in v) for n, v in xruns_by_n.items()},
            'max_run': max([r['leaves'] for r in sruns] + [r['leaves'] for v in xruns_by_n.values() for r in v]),
            'modules': mods, 'theorems': thms, 'cpu_s': round(time.process_time() - t0, 1)}


def main():
    outdir, tag, sz = sys.argv[1], sys.argv[2], sys.argv[3]
    sizes = []
    for part in sz.split(','):
        lo, hi = map(int, part.split('-'))
        sizes.extend(range(lo, hi + 1))
    os.makedirs(outdir, exist_ok=True)
    out = os.path.join(WD, 'prod_%s.jsonl' % tag)
    done = set()
    if os.path.exists(out):
        for line in open(out):
            done.add(tuple(json.loads(line)['pair']))
    for pr in sys.argv[4:]:
        k1, k2 = map(int, pr.split(','))
        if (k1, k2) in done:
            continue
        rec = do_pair(k1, k2, sizes, outdir)
        with open(out, 'a') as fo:
            fo.write(json.dumps(rec) + '\n')
        print(json.dumps({k: rec.get(k) for k in ('pair', 'B', 'sruns', 'sleaves', 'open_classes', 'xleaves',
                                                   'max_run', 'cpu_s', 'error')}), flush=True)


if __name__ == '__main__':
    main()
