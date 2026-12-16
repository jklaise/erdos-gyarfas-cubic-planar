"""RP27 placeholder leaf modules (production generator), series PLT4 (12-11 06:2x): hypothesis `LcSoundT4 H`
(Top/RP27PlaceT4), folder Top/PLT17b, namespace Erdos64.Planar.Top.RP27.PLT4, files PLC/wd/plt4_*.
(The earlier series PLC, PLB, PLT are SUPERSEDED; plc_gen_t.py is the PLT version.)

Input: plc_all4_m.jsonl (plc_match4.py; entries with use and model module names) and plc_all4_f2.jsonl (FAM2 data).
For every R10F code module and every code list in it, the leaves (placeholder records `23`, in walk order) are either
AVAILABLE or not:
  RUNL : one use (model module MM, use module U holding a<k>) with U and MM compiled clean (LAST queue compile: exit 0, not
         killed, .out without 'error' / 'sorry', standard axioms, olean newer than source), a<k> equal to the leaf
         arrangement, and an f4 fact for MM (see F4);
  FAM2 : fam_ok, and every certified pair use is available in the same sense.
A code list is READY if all its leaves are available. Per R10F module this writes Lean modules
Top/PLT17b/G<c|d><Nnnn|Pnnn>_<batch>[_<part>].lean with, for every ready code list X not done or skipped:
  leaf theorems  l_X_i (H) (hS : LcSoundT4 H) : Closed H order o gl w  (closed_runlT4 / R10F.Max9.closed_fam2_35 +
                 pairNA_of_modelT4)
  def w_X ; theorem cl_X (H) (hS) : ∀ x ∈ w_X, Closed H order x.1 x.2.1 x.2.2
hwb: R3P's MM.wb if present, else a local wb_<module>_<MM> : lmWB L9.P.MM.M = true (by decide +kernel; accepted 06:0x).
F4 (env PLC_F4, default 'own'): hf4 is R3P's MM.f4 if present; else
  'own'  : the leaf waits;
  'local': a local f4_<module>_<MM> : lcF4 L9.P.MM.M <certificate of MM.ref> = true (by decide +kernel);
  'check': R3P's check theorem from PLC_F4MAP (JSON lines {"model": MM, "module": <Lean module>, "thm": <name>}).
Writes plt4_modules_<batch>.json, plt4_done_<batch>.json, plt4_lists_<batch>.json.
Usage: plc_gen.py BATCH MAXLEAVES [R10F_MODULE ...]   (no modules: all)"""
import sys, os, re, json, csv, collections, glob

W = '/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/RP27/PLC/wd/'
LEANP = '/Users/janis.klaise/git/collatz/erdos64/lean/Erdos64/Planar/'
BUILD = '/Users/janis.klaise/git/collatz/erdos64/lean/.lake/build/lib/lean/Erdos64/Planar/'
CSV = '/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/COORD/qwd/combined_results.csv'
SERIES = os.environ.get('PLC_SERIES', 'PLT4')
NS = 'Erdos64.Planar.Top.RP27.' + os.environ.get('PLC_NS', SERIES)
DIR = {'PLT4': 'Top/PLT17b'}.get(SERIES, 'Top/%s17' % SERIES)
PRE = SERIES.lower()
MFILE = os.environ.get('PLC_M', W + 'plc_all4_m.jsonl')
F2FILE = os.environ.get('PLC_F2', W + 'plc_all4_f2.jsonl')
CODES = set(os.environ['PLC_CODES'].split(',')) if os.environ.get('PLC_CODES') else None  # dev tests: these codes
MAXIMP = int(os.environ.get('PLC_MAXIMP', '60'))  # production imports per module (zw01: 45 imports, 2.61 GB)
BR_IMP, BR_HYP, BR_RUNL, BR_PAIR = ('Erdos64.Planar.Top.RP27PlaceT4', 'LcSoundT4', 'closed_runlT4', 'pairNA_of_modelT4')
F4MODE = os.environ.get('PLC_F4', 'own')
F4MAP = {}
if os.environ.get('PLC_F4MAP') and os.path.exists(os.environ['PLC_F4MAP']):
    for _line in open(os.environ['PLC_F4MAP']):
        _d = json.loads(_line)
        _m, _t = _d['module'], _d['thm']
        if _t.startswith(_m + '.'):  # coordinator 12-11: R3P's map gives the full name
            _t = _t[len(_m) + 1:]
        F4MAP[_d['model']] = (_m, _t)
STD = {'propext', 'Classical.choice', 'Quot.sound'}
REJECTED = {}


def blist(xs):
    return '[%s]' % ', '.join('true' if x else 'false' for x in xs)


def nlist(xs):
    return '[%s]' % ', '.join(str(x) for x in xs)


def r3p_outs():
    """tag -> .out path of R3P's production jobs (all queue manifests, pending or done)."""
    qd = os.path.join(os.path.dirname(CSV), 'queue')
    out = {}
    for fn in os.listdir(qd):
        if not (fn.startswith('q_') and (fn.endswith('.json') or fn.endswith('.json.done'))):
            continue
        try:
            jobs = json.load(open(os.path.join(qd, fn)))
        except Exception:
            continue
        for j in jobs if isinstance(jobs, list) else []:
            if isinstance(j, dict) and str(j.get('tag', '')).startswith('r3p_') and j.get('out'):
                out[j['tag']] = j['out']
    return out


def compiled_modules():
    """Production modules (L9/P: M..., U..., X..., also new names such as M00264b) whose LAST queue compile is clean:
    exit 0, not killed, .out without 'error' / 'sorry', only standard axioms, olean newer than the source."""
    last = {}
    for row in csv.reader(open(CSV)):
        if len(row) < 3:
            continue
        m = re.match(r'r3p_\w+?_([MUX]\d{5}\w*)$', row[0])
        if m and os.path.exists(LEANP + 'L9/P/%s.lean' % m.group(1)):
            last[m.group(1)] = row
    outs = r3p_outs()
    REJECTED.clear()
    res = set()
    for name, row in last.items():
        if row[1] != '0' or row[2] != 'False':
            REJECTED[name] = 'exit'
            continue
        src, ol = LEANP + 'L9/P/%s.lean' % name, BUILD + 'L9/P/%s.olean' % name
        if not (os.path.exists(ol) and os.path.getmtime(ol) >= os.path.getmtime(src)):
            REJECTED[name] = 'olean'
            continue
        o = outs.get(row[0])
        if not o or not os.path.exists(o):
            REJECTED[name] = 'no .out'
            continue
        txt = open(o, errors='replace').read()
        if 'error' in txt or 'sorry' in txt:
            REJECTED[name] = 'error/sorry'
            continue
        bad = False
        for line in txt.splitlines():
            if 'depends on axioms' in line:
                ax = line.rstrip().rsplit('[', 1)[1].rstrip(']').split(', ')
                if not set(a.strip() for a in ax) <= STD:
                    bad = True
        if bad:
            REJECTED[name] = 'axioms'
            continue
        res.add(name)
    return res


UCACHE = {}


def src_of(name):
    if name not in UCACHE:
        p = LEANP + 'L9/P/%s.lean' % name
        UCACHE[name] = open(p).read() if os.path.exists(p) else ''
    return UCACHE[name]


RA = r'\ndef a%d : Arr := ⟨\[([^\]]*)\], \[([^\]]*)\], \[([^\]]*)\], (\d+)⟩'


ARRS = {}
RAA = re.compile(r'\ndef a(\d+) : Arr := ⟨\[([^\]]*)\], \[([^\]]*)\], \[([^\]]*)\], (\d+)⟩')


def arrs(name):
    """k -> arrangement (cls, ori, gl, word) of every def a<k> of the module source (parsed once)."""
    if name not in ARRS:
        s = src_of(name) or ''
        ARRS[name] = {int(x.group(1)): (tuple(int(t) for t in x.group(2).split(', ')),
                                         tuple(t == 'true' for t in x.group(3).split(', ')),
                                         tuple(int(t) for t in x.group(4).split(', ')), int(x.group(5)))
                      for x in RAA.finditer(s)}
    return ARRS[name]


def arr_at(name, k):
    return arrs(name).get(k)


def norm_runl(e):
    """(model, k, use module or None, model module) from an entry of any format."""
    if len(e) >= 4:
        return e[0], e[1], e[2], e[3]
    return e[0], e[1], (e[2] if len(e) > 2 else None), 'M%05d' % e[0]


def norm_fam2(u):
    if len(u) >= 8:
        return u[0], u[1], u[2], u[3], u[4], u[5], u[6], u[7]
    return u[0], u[1], u[2], u[3], u[4], u[5], (u[6] if len(u) > 6 else None), 'M%05d' % u[0]


def use_module(m, k, comp, mod, key, mm):
    """The module holding a<k> (given, or M file / U files of model m), if it and the model module mm are compiled
    clean and a<k> is the leaf arrangement `key`."""
    if mm is None:
        return None
    names = [mod] if mod else [mm] + sorted(os.path.basename(x)[:-5] for x in glob.glob(LEANP + 'L9/P/U%05d_*.lean' % m))
    for name in names:
        if k in arrs(name):
            if arr_at(name, k) != key:
                return None
            return name if (name in comp and mm in comp) else None
    return None


def has_wb(mm):
    return re.search(r'\ntheorem wb : lmWB M = true', src_of(mm)) is not None


def has_f4(mm):
    return re.search(r'\ntheorem f4 : lcF4 M ', src_of(mm)) is not None


def cert_of(mm):
    """The certificate term of mm.ref, qualified (C -> L9.P.mm.C, CHn -> L9.P.mm.CHn), or None."""
    x = re.search(r'\ntheorem ref : lcRefuted M (.+?) = true :=', src_of(mm))
    if not x:
        return None
    return re.sub(r'\b(C|CH\d+)\b', lambda y: 'L9.P.%s.%s' % (mm, y.group(1)), x.group(1))


F4LOCALMAX = int(os.environ.get('PLC_F4LOCALMAX', '20000'))  # zz12: local lcF4 decide = 4.1 GB on a 110 KB spine


def f4_ok(mm):
    if has_f4(mm):
        return True
    if F4MODE == 'local':  # only one-block certificates of small models (zz12: spine certificates blow the memory)
        return cert_of(mm) == 'L9.P.%s.C' % mm and len(src_of(mm)) < F4LOCALMAX
    if F4MODE == 'check':
        return mm in F4MAP
    return False


def main():
    batch, maxleaves = sys.argv[1], int(sys.argv[2])
    want = set(sys.argv[3:])
    comp = compiled_modules()
    done = set(json.load(open(W + PRE + '_done.json'))) if os.path.exists(W + PRE + '_done.json') else set()
    if os.environ.get('PLC_SKIP'):  # driver: codes in flight or failed
        done |= set(json.load(open(os.environ['PLC_SKIP'])))
    maxtotal = int(os.environ.get('PLC_MAXTOTAL', '10000000'))  # driver: leaves per run (manifest cap)
    f2 = {}
    for line in open(F2FILE):
        r = json.loads(line)
        f2[(r['code'], tuple(r['ori']), tuple(r['gl']), r['word'])] = r
    bymod = collections.OrderedDict()
    for line in open(MFILE):
        r = json.loads(line)
        bymod.setdefault(r['module'], collections.OrderedDict()).setdefault(r['code'], []).append(r)
    lists = {'nomodel': [], 'waiting': [], 'nof4': []}
    written, modules_out = [], []
    for mod, codes in bymod.items():
        if want and mod not in want:
            continue
        if sum(mo['leaves'] for mo in modules_out) >= maxtotal:
            break
        ready = []
        for code, leaves in codes.items():
            if CODES is not None:
                if code not in CODES:
                    continue
            elif code in done:
                continue
            ok = True
            plan = []
            for r in leaves:
                lk = (tuple(r['order']), tuple(r['ori']), tuple(r['gl']), r['word'])
                if r['runl']:
                    got = None
                    for e in r['runl']:
                        m, k, xm, mm = norm_runl(e)
                        um = use_module(m, k, comp, xm, lk, mm)
                        if um and f4_ok(mm):
                            got = (k, um, mm)
                            break
                        if um:
                            lists['nof4'].append(mm)
                    if got:
                        plan.append(('R', r, got))
                    else:
                        ok = False
                        lists['waiting'].append([code, r['word']])
                elif r['fam2']:
                    d = f2.get((code, tuple(r['ori']), tuple(r['gl']), r['word']))
                    if d is None or not d['fam_ok']:
                        ok = False
                        lists['waiting'].append([code, r['word'], 'nofam'])
                        continue
                    us = [norm_fam2(u) for u in d['cpuse']]
                    ums = [use_module(u[0], u[1], comp, u[6], lk, u[7]) for u in us]
                    if not all(ums) or not all(f4_ok(u[7]) for u in us):
                        ok = False
                        lists['waiting'].append([code, r['word']])
                        continue
                    plan.append(('F', d, list(zip(us, ums))))
                else:
                    ok = False
                    lists['nomodel'].append([code, r['word']])
            if ok:
                ready.append((code, leaves[0]['order'], plan))
        if not ready:
            continue

        def code_imports(plan):
            imp = set()
            for kind, r, x in plan:
                if kind == 'R':
                    imp |= {x[1], x[2]}
                else:
                    for u, um in x:
                        imp |= {um, u[7]}
            return imp
        cur, curn, curimp = [], 0, set()
        groups = []
        for item in ready:
            imp = code_imports(item[2])
            if cur and (curn + len(item[2]) > maxleaves or len(curimp | imp) > MAXIMP):
                groups.append(cur)
                cur, curn, curimp = [], 0, set()
            cur.append(item)
            curn += len(item[2])
            curimp |= imp
        if cur:
            groups.append(cur)
        tag = ('c' if 'R10FC17c' in mod else 'd') + mod.split('/')[-1]
        for gi, grp in enumerate(groups):
            name = 'G%s_%s%s' % (tag, batch, '' if len(groups) == 1 else '_%d' % gi)
            target = LEANP + '%s/%s.lean' % (DIR, name)
            if os.path.exists(target):  # NEW files only: never overwrite a written module
                raise SystemExit('exists: %s' % target)
            imports, localwb, localf4, extimp = set(), set(), set(), set()

            def wb(mm):
                if has_wb(mm):
                    return 'L9.P.%s.wb' % mm
                localwb.add(mm)
                return 'wb_%s_%s' % (name, mm)

            def f4(mm):
                if has_f4(mm):
                    return 'L9.P.%s.f4' % mm
                if F4MODE == 'check':
                    extimp.add(F4MAP[mm][0])
                    return '%s.%s' % F4MAP[mm]
                localf4.add(mm)
                return 'f4_%s_%s' % (name, mm)
            body = []
            for code, order, plan in grp:
                words = []
                for n, (kind, r, x) in enumerate(plan):
                    stmt = 'R10F.Arr17C.Closed H %s %s %s %d' % (nlist(order), blist(r['ori']), nlist(r['gl']),
                                                                r['word'])
                    words.append('(%s, %s, %d)' % (blist(r['ori']), nlist(r['gl']), r['word']))
                    if kind == 'R':
                        k, um, mm = x
                        imports |= {um, mm}
                        U, Mm = 'L9.P.%s' % um, 'L9.P.%s' % mm
                        body.append(('theorem l_%s_%d (H : HK.HKData G) (hS : %s H) :\n    %s :=\n'
                                     '  %s H hS %s.a%d (by decide +kernel) (by decide +kernel) (by decide +kernel)\n'
                                     '    %s.ok%d %s.eq%d %s.wf %s.wx %s %s rfl %s.ref\n') % (
                            code, n, BR_HYP, stmt, BR_RUNL, U, k, U, k, U, k, Mm, Mm, wb(mm), f4(mm), Mm))
                    else:
                        u0, um0 = x[0]
                        a0 = 'L9.P.%s.a%d' % (um0, u0[1])
                        cps = '[%s]' % ', '.join('(%d, %d)' % (p, q) for p, q in r['cp'])
                        pats = ' | '.join(['rfl'] * len(r['cp']))
                        cases = []
                        for u, um in x:
                            mm = u[7]
                            imports |= {um, mm}
                            U, Mm = 'L9.P.%s' % um, 'L9.P.%s' % mm
                            cases.append(('    · exact %s H hS %s.a%d (i := %d) (j := %d) (by decide +kernel) '
                                          '%s.ok%d %s.eq%d\n        %s.wf %s.wx %s %s rfl %s.ref (by decide +kernel) '
                                          '(by decide +kernel) (by decide +kernel)\n        (by decide +kernel) '
                                          '(by decide +kernel) (by norm_num) (by norm_num)\n') % (
                                BR_PAIR, U, u[1], u[2], u[3], U, u[1], U, u[1], Mm, Mm, wb(mm), f4(mm), Mm))
                        body.append(('theorem l_%s_%d (H : HK.HKData G) (hS : %s H) :\n    %s :=\n'
                                     '  R10F.Max9.closed_fam2_35 H %s %s %s (by decide +kernel) (by decide +kernel) '
                                     '(by decide +kernel)\n    (by decide +kernel) (by decide +kernel) (by\n'
                                     '    intro pq hpq\n    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpq\n'
                                     '    rcases hpq with %s\n%s    )\n') % (code, n, BR_HYP, stmt, a0, nlist(r['obs']),
                                                                          cps, pats, ''.join(cases)))
                chain = 'List.forall_mem_nil _'
                for n in range(len(plan) - 1, -1, -1):
                    chain = 'List.forall_mem_cons.2 ⟨l_%s_%d H hS, %s⟩' % (code, n, chain)
                # coordinator 12-14: the nested chain needs about 3-4 recursion levels per leaf; at the default
                # maxRecDepth 512 a chain of 168 leaves failed (cn115_4, batch f044), 138 compiled. Long chains get
                # a higher limit (same remedy as plc_ph.py's ph_ theorems).
                rd = ('set_option maxRecDepth 4096 in  -- chain of %d leaves (default depth fails above ~140)\n'
                      % len(plan)) if len(plan) > 100 else ''
                body.append(('/-- The placeholder words of the code `%s` (walk order). -/\n'
                             'def w_%s : List (List Bool × List ℕ × ℕ) := [%s]\n\n'
                             '%stheorem cl_%s (H : HK.HKData G) (hS : %s H) :\n'
                             '    ∀ x ∈ w_%s, R10F.Arr17C.Closed H %s x.1 x.2.1 x.2.2 :=\n  %s\n') % (
                    code, code, ',\n  '.join(words), rd, code, BR_HYP, code, nlist(order), chain))
                written.append(code)
            facts = ''.join('theorem wb_%s_%s : lmWB L9.P.%s.M = true := by decide +kernel\n' % (name, mm, mm)
                            for mm in sorted(localwb))
            facts += ''.join('theorem f4_%s_%s : lcF4 L9.P.%s.M %s = true := by decide +kernel\n' % (
                name, mm, mm, cert_of(mm)) for mm in sorted(localf4))
            text = ('/-\nErdős Problem 64 for cubic planar graphs: placeholder leaves of R10F\'s module %s (agent RP27, '
                    'generated by\n`RP27/PLC/scripts/plc_gen.py`, series %s, batch %s).\n-/\nmodule\n\n'
                    'public import %s\npublic import Erdos64.Planar.Top.MX9Fam35P\n%s\n\n'
                    '@[expose] public section\n\nnamespace %s\n\n'
                    'open Erdos64.Planar HK.S3 Erdos64.Planar.L9 Erdos64.Planar.Top.RP27.Place\n\n'
                    'variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]\n\n'
                    '%s\n%s\nend %s\n\nend\n\n%s') % (
                mod, SERIES, batch, BR_IMP,
                '\n'.join(['public import Erdos64.Planar.L9.P.%s' % u for u in sorted(imports)] +
                          ['public import %s' % e for e in sorted(extimp)]),
                NS, facts, '\n'.join(body), NS, ''.join('#print axioms %s.cl_%s\n' % (NS, c) for c, _, _ in grp))
            os.makedirs(LEANP + DIR, exist_ok=True)
            open(target, 'w').write(text)
            modules_out.append({'module': '%s/%s' % (DIR, name), 'codes': [c for c, _, _ in grp],
                                'leaves': sum(len(p) for _, _, p in grp), 'imports': len(imports),
                                'localwb': len(localwb), 'localf4': len(localf4)})
    lists['nof4'] = sorted(set(lists['nof4']))
    json.dump(lists, open(W + '%s_lists_%s.json' % (PRE, batch), 'w'))
    json.dump(sorted(done | set(written)), open(W + '%s_done_%s.json' % (PRE, batch), 'w'))
    json.dump(modules_out, open(W + '%s_modules_%s.json' % (PRE, batch), 'w'), indent=0)
    print(json.dumps({'modules': len(modules_out), 'codes': len(written),
                      'leaves': sum(m['leaves'] for m in modules_out),
                      'max_imports': max([m['imports'] for m in modules_out] or [0]),
                      'nomodel': len(lists['nomodel']), 'waiting': len(lists['waiting']),
                      'models_without_f4': len(lists['nof4'])}))


main()
