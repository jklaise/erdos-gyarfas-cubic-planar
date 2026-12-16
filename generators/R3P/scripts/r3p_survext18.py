"""R3P survivor extension at 18 (12-08; module R3E18_<k1>_<k2>, data wd/prod_ext18.jsonl; else as r3p_survext.py): exact runs of the open classes of a survivor pair at extra sizes, and an extension pair
module R3E_<k1>_<k2> (imports the compiled pair module R3S_<k1>_<k2> for its shortened runs, classes and facts) with
`r3S_<k1>_<k2>_n<N>_pair` for each size N (r3_pairAt_mix). Lists of more than 10 items are chunked.
Usage: r3p_survext.py OUTDIR SIZES k1,k2 [k1,k2 ...]   (SIZES e.g. 19,25-31,57-63)"""
import sys, os, json, time, collections
_ARGS_SE = list(sys.argv)
sys.argv = ['x']
exec(open('/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/R3P/scripts/r3p_prod.py').read().rsplit(
    "if __name__ == '__main__':", 1)[0])
sys.argv = _ARGS_SE
WD = '/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/R3P/wd'


def chunk_list(name, typ, items, chk):
    """Definitions of a run list in chunks of <= 10 items, with the `_ok` facts (as r3p_chunkok.py)."""
    def okb(nm, its):
        oks = [it.strip('[]') + '_ok' for it in its]
        return ('set_option maxRecDepth 100000 in\ntheorem %s_ok : (%s).all (%s) = true := by\n  simp only [%s, '
                'List.all_append, List.all_cons, List.all_nil, %s, Bool.and_self, Bool.and_true]\n') % (
            nm, nm, chk, nm, ', '.join(oks))
    out = []
    if not items:
        out.append('def %s : List %s := []\n' % (name, typ))
        out.append('theorem %s_ok : (%s).all (%s) = true := rfl\n' % (name, name, chk))
        return out
    if len(items) <= 10:
        out.append('def %s : List %s := %s\n' % (name, typ, ' ++ '.join(items)))
        out.append(okb(name, items))
        return out
    cn = []
    for ci in range(0, len(items), 10):
        c = '%s_c%02d' % (name, ci // 10 + 1)
        cn.append(c)
        out.append('def %s : List %s := %s\n' % (c, typ, ' ++ '.join(items[ci:ci + 10])))
        out.append(okb(c, items[ci:ci + 10]))
    out.append('def %s : List %s := %s\n' % (name, typ, ' ++ '.join(cn)))
    out.append(okb(name, cn))
    return out


def ext_pair(k1, k2, sizes, outdir, openc):
    m1, m2 = len(em.T[k1]['path']), len(em.T[k2]['path'])
    oset = set(tuple(c) for c in openc)
    mods, rec = [], {'pair': [k1, k2], 'xleaves': {}, 'xruns': {}, 'xopen': 0}
    blocks = []
    nmS = 'r3S_%d_%d' % (k1, k2)
    for n in sizes:
        xr = []
        for o in range(4):
            for a in range(m1, n - m2 + 1):
                if (o, min(a - m1, 2), min(n - a - m2, 2)) in oset:
                    r = gen_run(k1, k2, o, n, a, 'D')
                    rec['xopen'] += r['open']
                    xr.append(r)
        rec['xleaves'][n] = sum(r['leaves'] for r in xr)
        rec['xruns'][n] = len(xr)
        if rec['xopen']:
            return rec, mods
        nmX = 'r3X_%d_%d_n%d' % (k1, k2, n)
        partsX, namesX, oksX = pack(xr, nmX, k1, k2, 'X', n) if xr else ([], [], [])
        for pi, (body, pl) in enumerate(partsX, 1):
            mname = 'R3X_%d_%d_n%d_p%02d' % (k1, k2, n, pi)
            text = HEADS % (k1, k2, ', exact runs at face length %d, part %d of %d (%d leaves)' % (
                n, pi, len(partsX), pl), 'public import Erdos64.Planar.HK.S4.R3Cert')
            text += '\n' + '\n'.join(body) + '\nend Erdos64.Planar.HK.S3.Tree\n\nend\n'
            open(os.path.join(outdir, mname + '.lean'), 'w').write(text)
            mods.append(mname)
        blk = chunk_list(nmX, 'RRun', namesX, 'r3RunChk %d %d %d' % (k1, k2, n))
        blk.append('theorem %s_cov : r3CoverMix %d %d %d %s_cls %s = true := by decide +kernel\n' % (
            nmX, k1, k2, n, nmS, nmX))
        blk.append(('/-- **R3 for the pair (%d,%d) at face length %d** (shortened and exact runs). -/\n'
                    'theorem %s_n%d_pair (H : HK.HKData G) :\n    %s :=\n'
                    '  r3_pairAt_mix H %d %d %d %s %s %s_cls %s_ok %s_ok %s_clsok %s_cov %s_dat %s_B '
                    '(by decide)\n') % (
            k1, k2, n, nmS, n, STATEMENT % (k1, k2, str(n), k1, k2, str(n)), n, k1, k2, nmS, nmX, nmS,
            nmS, nmX, nmS, nmX, nmS, nmS))
        blocks.append((n, blk))
    imports = ['public import Erdos64.Planar.HK.S4.R3ShortTop', 'public import Erdos64.Planar.HK.S4.R3S.R3S_%d_%d' % (
        k1, k2)] + ['public import Erdos64.Planar.HK.S4.R3S.%s' % m for m in mods]
    text = HEADS % (k1, k2, ': exact runs of the open classes at the sizes %s' % ', '.join(str(n) for n in sizes),
                    '\n'.join(imports))
    text += '\nvariable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]\n\n'
    thms = []
    for n, blk in blocks:
        text += '\n'.join(blk) + '\n'
        thms.append('r3S_%d_%d_n%d_pair' % (k1, k2, n))
    text += 'end Erdos64.Planar.HK.S3.Tree\n\nend\n\n' + ''.join(
        '#print axioms Erdos64.Planar.HK.S3.Tree.%s\n' % t for t in thms)
    fname = 'R3E18_%d_%d' % (k1, k2)
    open(os.path.join(outdir, fname + '.lean'), 'w').write(text)
    mods.append(fname)
    rec['modules'] = mods
    rec['theorems'] = thms
    rec['sleaves'] = 0
    return rec, mods


def main():
    outdir, sz = sys.argv[1], sys.argv[2]
    sizes = []
    for part in sz.split(','):
        if '-' in part:
            lo, hi = map(int, part.split('-'))
            sizes.extend(range(lo, hi + 1))
        else:
            sizes.append(int(part))
    recs = {}
    for f in ['prod_A.jsonl', 'prod_B.jsonl', 'prod_test.jsonl']:
        for l in open(os.path.join(WD, f)):
            r = json.loads(l)
            recs[tuple(r['pair'])] = r
    out = os.path.join(WD, 'prod_ext18.jsonl')
    for pr in sys.argv[3:]:
        k1, k2 = map(int, pr.split(','))
        t0 = time.process_time()
        rec, mods = ext_pair(k1, k2, sizes, outdir, recs[(k1, k2)]['open_classes'])
        rec['cpu_s'] = round(time.process_time() - t0, 1)
        with open(out, 'a') as fo:
            fo.write(json.dumps(rec) + '\n')
        print(json.dumps({k: rec.get(k) for k in ('pair', 'xleaves', 'xopen', 'cpu_s')}), flush=True)


if __name__ == '__main__':
    main()
