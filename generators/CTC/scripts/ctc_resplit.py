"""Re-split generated pairs into modules with smaller parts, without regenerating the trees. Reads the run lines of
CTC/prod/CtcZ_k1_k2*.lean (in run order) and the Dmax of CTC/prod/status_*.json, and writes the modules with
write_pair_c of ctc_pairgen.py into OUTDIR. Writes OUTDIR/resplit.json (per pair: modules, leaves, max run).
Usage: ctc_resplit.py OUTDIR PSIZE PBYTES k1,k2 [k1,k2 ...]"""
import sys, json, glob, os, re
CTC = '/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/CTC/'
_A = list(sys.argv)
sys.argv = ['x']
exec(open(CTC + 'scripts/ctc_pairgen.py').read().rsplit("if __name__ == '__main__':", 1)[0])
sys.argv = _A


SRC = os.environ.get('CTC_SRC', 'prod')   # CTC3 2026-12-01: source directory of the trees (prod or hard)


def runs_of(k1, k2):
    parts = sorted(glob.glob(CTC + SRC + '/CtcZ_%d_%d_p*.lean' % (k1, k2)),
                   key=lambda f: int(re.search(r'_p(\d+)\.lean$', f).group(1)))
    files = parts if parts else [CTC + SRC + '/CtcZ_%d_%d.lean' % (k1, k2)]
    out = []
    for f in files:
        for line in open(f):
            if line.startswith('  ⟨'):
                t = line.rstrip('\n')[2:]
                if t.endswith(',') or t.endswith(']'):
                    t = t[:-1]
                assert t.startswith('⟨') and t.endswith('⟩'), (f, t[:40], t[-40:])
                out.append(t)
    return out


def main():
    outdir, psize, pbytes = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
    globals()['PSIZE'] = psize
    PBYTES[0] = pbytes
    if os.environ.get('CTC_GSIZE'):
        globals()['GSIZE'] = int(os.environ['CTC_GSIZE'])
    if os.environ.get('CTC_GRUNS'):
        GRUNS[0] = int(os.environ['CTC_GRUNS'])
    st = {}
    for f in glob.glob(CTC + SRC + '/status_*.json'):
        st.update(json.load(open(f)))
    rp = outdir + '/resplit.json'
    res = json.load(open(rp)) if os.path.exists(rp) else {}
    for pr in sys.argv[4:]:
        k1, k2 = map(int, pr.split(','))
        rec = st['%d,%d' % (k1, k2)]
        texts = runs_of(k1, k2)
        assert len(texts) == rec['runs'], (pr, len(texts), rec['runs'])
        rl = [(len(re.findall(LEAFRE, t)), t, None, None) for t in texts]
        assert sum(r[0] for r in rl) == rec['leaves'], (pr, sum(r[0] for r in rl), rec['leaves'])
        mods, ng = write_pair_c(k1, k2, rl, rec['dmax'], outdir)
        res[pr] = {'modules': mods, 'groups': ng, 'leaves': rec['leaves'], 'runs': rec['runs'],
                   'maxrun': max(r[0] for r in rl), 'dmax': rec['dmax']}
    json.dump(res, open(rp, 'w'), indent=1)
    print('resplit', len(sys.argv) - 4, 'pairs; total in file', len(res))


if __name__ == '__main__':
    main()
