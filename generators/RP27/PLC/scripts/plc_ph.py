"""RP27 chunk/piece theorems of R10F's interface (step 0, Top/R10FPh17.lean) for the codes of compiled leaf modules.

For each leaf module Top/PLB17/G<tag>_<batch> (plb_modules_<batch>.json) this writes Top/PLB17/H<tag>_<batch> with, per
code X of the leaf module:
  hw_X : phWordsList (first :: perm) (((tplList first perm).drop k0).take (k1 - k0)) X = w_X     (range chunk)
         prefixWords first perm k vs X = w_X                                                     (prefix piece)
         (decide +kernel; R10F's word file wd10/r10f_ph_words.jsonl gives the kind and the parameters)
  ph_X (H) (hS : LcSoundSXB H) : PhList … / PhPrefix …   (chunkPh_of_words / piecePh_of_words, `rw [hw_X]`, `cl_X H hS`)
Usage: plc_ph.py BATCH [BATCH ...]"""
import sys, os, json

W = '/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/RP27/PLC/wd/'
LEANP = '/Users/janis.klaise/git/collatz/erdos64/lean/Erdos64/Planar/'
PHW = '/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/R10F/wd10/r10f_ph_words.jsonl'
SERIES = os.environ.get('PLC_SERIES', 'PLT4')  # 12-11 06:2x: PLT4 = LcSoundT4 series (PLC, PLB, PLT superseded)
NS = 'Erdos64.Planar.Top.RP27.' + os.environ.get('PLC_NS', SERIES)  # dev tests: another namespace
DIR = {'PLT4': 'Top/PLT17b'}.get(SERIES, 'Top/%s17' % SERIES)
PRE = SERIES.lower()
BR_HYP = os.environ.get('PLC_BR_HYP') or {'PLB': 'LcSoundSXB', 'PLT': 'LcSoundT', 'PLT4': 'LcSoundT4'}.get(SERIES, '')  # 12-11: parametrised (T series next)
RECDEPTH = int(os.environ.get('PLC_RECDEPTH', '100000'))  # zz08: 8000 passes 37 of 41 pieces; zz09: 100000 passes the other 4
HYPTEST = os.environ.get('PLC_HYPTEST') == '1'  # dev test: ph_X from a hypothesis hcl (no leaf module, no R3P module)


def nlist(xs):
    return '[%s]' % ', '.join(str(x) for x in xs)


def main():
    ph = {}
    for line in open(PHW):
        d = json.loads(line)
        if d['leaves']:
            ph[d['name']] = d
    out = []
    if HYPTEST:  # PLC_HYPTEST=1 plc_ph.py NAME CODE ...: module Top/<DIR>/T<NAME> with w_X and ph_X from a hypothesis
        mods = [{'module': None, 'codes': sys.argv[2:], 'tname': 'T' + sys.argv[1]}]
    else:
        mods = [m for batch in sys.argv[1:] for m in json.load(open(W + '%s_modules_%s.json' % (PRE, batch)))]
    for m in mods:
            leafmod = m['module']
            name = m['tname'] if HYPTEST else 'H' + leafmod.split('/')[-1][1:]
            imports = {'Erdos64.Planar.Top.R10FPh17'} | (set() if HYPTEST else
                                                        {'Erdos64.Planar.' + leafmod.replace('/', '.')})
            body = []
            for code in m['codes']:
                d = ph[code]
                imports.add('Erdos64.Planar.Top.' + d['module'].replace('/', '.'))
                first, perm = d['first'], d['perm']
                fp = '(%d :: %s)' % (first, nlist(perm))
                C = 'R10F.Arr17C.%s' % code
                if d['kind'] == 'range':
                    k0, k1 = d['k0'], d['k1']
                    lhs = ('R10F.Arr17C.phWordsList %s (((R10F.Arr17C.tplList %d %s).drop %d).take (%d - %d)) %s' % (
                        fp, first, nlist(perm), k0, k1, k0, C))
                    stmt = ('R10F.Arr17C.PhList (fun o gl => R10F.Arr17C.Closed H %s o gl) %s\n      '
                            '(((R10F.Arr17C.tplList %d %s).drop %d).take (%d - %d)) %s') % (
                        fp, fp, first, nlist(perm), k0, k1, k0, C)
                    red = 'R10F.Arr17C.chunkPh_of_words %d %s %d %d %s' % (first, nlist(perm), k0, k1, C)
                else:
                    k, vs = d['k'], d['vs']
                    lhs = 'R10F.Arr17C.prefixWords %d %s %d %s %s' % (first, nlist(perm), k, nlist(vs), C)
                    stmt = ('R10F.Arr17C.PhPrefix (fun o gl => R10F.Arr17C.Closed H %s o gl) %d %s %d %s %s') % (
                        fp, first, nlist(perm), k, nlist(vs), C)
                    red = 'R10F.Arr17C.piecePh_of_words %d %s %d %s %s' % (first, nlist(perm), k, nlist(vs), C)
                if HYPTEST:
                    words = ',\n  '.join('(%s, %s, %d)' % ('[%s]' % ', '.join('true' if b else 'false' for b in x[0]),
                                                           nlist(x[1]), int(x[2])) for x in d['leaves'])
                    body.append(('def w_%s : List (List Bool × List ℕ × ℕ) := [%s]\n\n'
                                 'theorem hw_%s : %s = w_%s := by\n  decide +kernel\n\n'
                                 'set_option maxRecDepth ' + str(RECDEPTH) + ' in\ntheorem ph_%s (H : HK.HKData G)\n    (hcl : ∀ x ∈ w_%s, R10F.Arr17C.Closed H %s x.1 '
                                 'x.2.1 x.2.2) :\n    %s :=\n  %s (by rw [hw_%s]; exact hcl)\n') % (
                        code, words, code, lhs, code, code, code, fp, stmt, red, code))
                    continue
                body.append(('theorem hw_%s : %s = w_%s := by\n  decide +kernel\n\n'
                             'set_option maxRecDepth ' + str(RECDEPTH) + ' in  -- zz06: prefix pieces need it (default depth fails)\n'
                             'theorem ph_%s (H : HK.HKData G) (hS : ' + BR_HYP + ' H) :\n    %s :=\n'
                             '  %s (by rw [hw_%s]; exact cl_%s H hS)\n') % (code, lhs, code, code, stmt, red, code, code))
            text = ('/-\nErdős Problem 64 for cubic planar graphs: R10F\'s placeholder obligations of the codes of `%s` '
                    '(agent RP27,\ngenerated by `RP27/PLC/scripts/plc_ph.py`).\n-/\nmodule\n\n%s\n\n'
                    '@[expose] public section\n\nnamespace %s\n\n'
                    + ('open Erdos64.Planar HK.S3\n\n' if HYPTEST else
                       'open Erdos64.Planar HK.S3 Erdos64.Planar.L9 Erdos64.Planar.Top.RP27.Place\n\n') +
                    'variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]\n\n'
                    '%s\nend %s\n\nend\n\n%s') % (
                leafmod or 'test', '\n'.join('public import %s' % i for i in sorted(imports)), NS, '\n'.join(body), NS,
                ''.join('#print axioms %s.ph_%s\n' % (NS, c) for c in m['codes']))
            if os.path.exists(LEANP + '%s/%s.lean' % (DIR, name)):  # NEW files only
                raise SystemExit('exists: %s/%s' % (DIR, name))
            open(LEANP + '%s/%s.lean' % (DIR, name), 'w').write(text)
            out.append({'module': '%s/%s' % (DIR, name), 'codes': m['codes'], 'leafmod': leafmod})
    if not HYPTEST:
        json.dump(out, open(W + '%s_ph_%s.json' % (PRE, '_'.join(sys.argv[1:])), 'w'), indent=0)
    print(json.dumps({'modules': len(out), 'codes': sum(len(o['codes']) for o in out)}))


main()
