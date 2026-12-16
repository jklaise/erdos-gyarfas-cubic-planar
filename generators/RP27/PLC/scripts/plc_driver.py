"""RP27 autonomous production driver for the placeholder leaves, series PLT4 (target LcSoundT4; coordinator 12-11).

Run (one process):  /usr/sbin/taskpolicy -c utility /usr/bin/python3 -I -B PLC/scripts/plc_driver.py [--daemon]
(--daemon: detach by a double fork. Stop: kill <PID in PLC/wd/plc_driver.pid>, or create PLC/wd/plc_driver.stop.)
Every cycle (CYCLE seconds, default 1200):
 1. Re-match (plc_match4.py: R3P's use_index.jsonl, re-read every cycle; fallback plc_all3 entries for leaves not in
    the index) and FAM2 data (plc_fam2.fam_one only for leaves whose uses changed) -> plc_all4_m.jsonl,
    plc_all4_f2.jsonl.
 2. Check every finished driver manifest (q_0000_p_rp27g_f<NNN>.json.done) not yet processed, job by job: exit 0, not
    killed, no 'error' / 'sorry' in the .out, standard axioms, olean newer than the source. Clean G modules ->
    plt4_done.json, clean H modules -> plt4_ph_done.json, clean A modules -> plt4_asm_done.json. Failed jobs ->
    plc_failures.jsonl and plc_failed.json (codes / data modules); NO retry, no Lean patch.
 3. If the bridge olean (Top/RP27PlaceT4) is there and fewer than MAXPEND driver manifests are pending: A modules
    (plc_asm.py) for the data modules whose code lists all have ph_X; plc_gen.py + plc_ph.py for the ready code lists
    (production modules with a clean LAST compile only, see plc_gen.py; at most MAXTOTAL leaves); one manifest
    q_0000_p_rp27g_f<NNN> with the jobs in the order A, G, H.
 4. One status line in PLC/wd/plc_driver.log.
Config (re-read every cycle): PLC/wd/plc_driver_cfg.json, e.g. {"f4": "own"} ("own" | "local" | "check"; "f4map": path
of the JSON lines file for "check"); see plc_gen.py.
It stops when all 3,433 code lists have ph_X and all 437 A modules compiled, or when the stop file exists.
State: PLC/wd/plc_driver_state.json. Tracebacks: PLC/wd/plc_driver_err.log."""
import os, sys, io, json, csv, time, traceback, contextlib

R = '/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/RP27/'
S = R + 'PLC/scripts/'
W = R + 'PLC/wd/'
QD = '/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/COORD/qwd/queue/'
CSVF = '/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/COORD/qwd/combined_results.csv'
LEANP = '/Users/janis.klaise/git/collatz/erdos64/lean/Erdos64/Planar/'
BUILD = '/Users/janis.klaise/git/collatz/erdos64/lean/.lake/build/lib/lean/Erdos64/Planar/'
PHW = '/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/R10F/wd10/r10f_ph_words.jsonl'
DIR, PRE = 'Top/PLT17b', 'plt4'
BRIDGE = 'Top/RP27PlaceT4'
CYCLE = int(os.environ.get('PLC_CYCLE', '1200'))
MAXPEND = int(os.environ.get('PLC_MAXPEND', '2'))
MAXTOTAL = int(os.environ.get('PLC_MAXTOTAL', '20000'))
ONCE = os.environ.get('PLC_ONCE') == '1'  # one cycle only (test)
STD = {'propext', 'Classical.choice', 'Quot.sound'}
LOG, ERR, STATE, STOP = W + 'plc_driver.log', W + 'plc_driver_err.log', W + 'plc_driver_state.json', W + 'plc_driver.stop'
CFG = W + 'plc_driver_cfg.json'


def now():
    return time.strftime('%Y-%m-%d %H:%M:%S %Z')


def jload(p, d):
    return json.load(open(p)) if os.path.exists(p) else d


def jsave(p, x):
    json.dump(x, open(p + '.tmp', 'w'), indent=0)
    os.replace(p + '.tmp', p)


def run_script(path, argv, env=None, strip_main=False):
    """Run one of my scripts in this process (no subprocess). Returns (stdout text, globals)."""
    src = open(path).read()
    if strip_main:
        src = src.rsplit('\nmain()', 1)[0]
    old_argv, old_env = sys.argv, {}
    for k, v in (env or {}).items():
        old_env[k] = os.environ.get(k)
        os.environ[k] = v
    sys.argv = list(argv)
    g = {'__name__': '__main__', '__file__': path}
    buf = io.StringIO()
    try:
        with contextlib.redirect_stdout(buf):
            exec(compile(src, path, 'exec'), g)
    finally:
        sys.argv = old_argv
        for k, v in old_env.items():
            if v is None:
                os.environ.pop(k, None)
            else:
                os.environ[k] = v
    return buf.getvalue(), g


def norm6(fam2):
    return json.dumps([list(u[:6]) for u in fam2])


def rematch():
    """plc_match4 (every cycle) and the FAM2 data of the leaves whose uses changed. Returns counts."""
    out, _ = run_script(S + 'plc_match4.py', ['plc_match4.py'])
    st = json.loads(out.strip().splitlines()[-1])
    cache = {}
    for f in (W + 'plc_all3_f2.jsonl', W + 'plc_all4_f2.jsonl'):  # later file wins
        if os.path.exists(f):
            for line in open(f):
                r = json.loads(line)
                cache[(r['code'], tuple(r['ori']), tuple(r['gl']), r['word'], norm6(r['fam2']))] = r
    g = None
    n = {'reused': 0, 'new': 0}
    with open(W + 'plc_all4_f2.jsonl.tmp', 'w') as fo:
        for line in open(W + 'plc_all4_m.jsonl'):
            r = json.loads(line)
            if r['runl'] or not r['fam2']:
                continue
            c = cache.get((r['code'], tuple(r['ori']), tuple(r['gl']), r['word'], norm6(r['fam2'])))
            if c is not None and c.get('cpuse') is not None:
                old6 = [list(u[:6]) for u in c['fam2']]
                try:
                    r['cpuse'] = [r['fam2'][old6.index(list(u[:6]))] for u in c['cpuse']]
                    for k in ('obs', 'cp', 'fam_ok', 'occ_ok', 'family'):
                        r[k] = c.get(k)
                    n['reused'] += 1
                    fo.write(json.dumps(r) + '\n')
                    continue
                except ValueError:
                    pass
            if c is not None and c.get('cpuse') is None:  # no family before, same uses: no family now
                for k in ('obs', 'cp', 'cpuse', 'fam_ok', 'occ_ok'):
                    r[k] = c.get(k)
                n['reused'] += 1
                fo.write(json.dumps(r) + '\n')
                continue
            if g is None:
                _, g = run_script(S + 'plc_fam2.py', ['plc_fam2.py', '-', '-'], strip_main=True)
            fo.write(json.dumps(g['fam_one'](r)) + '\n')
            n['new'] += 1
    os.replace(W + 'plc_all4_f2.jsonl.tmp', W + 'plc_all4_f2.jsonl')
    st.update(n)
    return st


def last_rows(prefix):
    res = {}
    for row in csv.reader(open(CSVF)):
        if row and row[0].startswith(prefix):
            res[row[0]] = row
    return res


def check_job(j, row):
    """Reasons why a finished job is not clean ([] = clean); and the peak in bytes."""
    why, pk = [], 0
    if row is None:
        return ['no result'], 0
    if row[1] != '0' or row[2] != 'False':
        why.append('exit %s killed %s' % (row[1], row[2]))
    out = open(j['out'], errors='replace').read() if os.path.exists(j['out']) else ''
    if 'error' in out or 'sorry' in out:
        why.append('error or sorry in .out')
    for line in out.splitlines():
        if 'depends on axioms' in line:
            ax = line.rstrip().rsplit('[', 1)[1].rstrip(']').split(', ')
            if not set(a.strip() for a in ax) <= STD:
                why.append('axioms: ' + line.strip()[:200])
    src, olean = j['cmd'][-1], j['cmd'][j['cmd'].index('-o') + 1]
    if not os.path.exists(olean) or os.path.getmtime(olean) < os.path.getmtime(src):
        why.append('olean missing or older than source')
    if os.path.exists(j['err']):
        for line in open(j['err'], errors='replace'):
            if 'maximum resident set size' in line:
                pk = int(line.split()[0])
    return why, pk


def process_finished(state, done, phd, asmd, fails):
    n = 0
    for b, info in sorted(state['batches'].items()):
        if info.get('processed'):
            continue
        man = QD + 'q_0000_p_rp27g_%s.json.done' % b
        if not os.path.exists(man):
            continue
        jobs = json.load(open(man))
        rows = last_rows('rp27_%s_' % b)
        for j in jobs:
            mod = j['cmd'][-1].split('/Erdos64/Planar/', 1)[1][:-5]
            why, pk = check_job(j, rows.get(j['tag']))
            name = mod.rsplit('/', 1)[1]
            if pk >= 3 * 10 ** 9:
                with open(W + 'plc_failures.jsonl', 'a') as fo:
                    fo.write(json.dumps({'time': now(), 'batch': b, 'module': mod, 'warn': 'peak %d' % pk}) + '\n')
            if why:
                with open(W + 'plc_failures.jsonl', 'a') as fo:
                    fo.write(json.dumps({'time': now(), 'batch': b, 'module': mod, 'reasons': why}) + '\n')
                fails['modules'].append(mod)
                if name.startswith('A'):
                    fails['asm'].append(info['A'][mod])
                else:
                    fails['codes'].extend(info['G'].get(mod, []) + info['H'].get(mod, []))
                continue
            if name.startswith('G'):
                done.extend(info['G'][mod])
            elif name.startswith('H'):
                for c in info['H'][mod]:
                    phd[c] = mod
            elif name.startswith('A'):
                asmd.append(info['A'][mod])
        info['processed'] = now()
        n += 1
    return n


def pending(state):
    return [b for b, info in state['batches'].items()
            if not info.get('processed') and not os.path.exists(QD + 'q_0000_p_rp27g_%s.json.done' % b)]


def run_mkman(b, mods):
    path = R + 'scripts/rp27_mkman.py'
    out, _ = run_script(path, ['rp27_mkman.py', '--bulk', b] + mods)
    return out


def bridge_ready():
    s, o = LEANP + BRIDGE + '.lean', BUILD + BRIDGE + '.olean'
    return os.path.exists(o) and os.path.getmtime(o) >= os.path.getmtime(s)


def cycle(state):
    msg = {}
    cfg = jload(CFG, {'f4': 'own'})
    msg['rematch'] = rematch()
    done = jload(W + PRE + '_done.json', [])
    phd = jload(W + PRE + '_ph_done.json', {})
    asmd = jload(W + PRE + '_asm_done.json', [])
    fails = jload(W + 'plc_failed.json', {'codes': [], 'asm': [], 'modules': []})
    msg['processed'] = process_finished(state, done, phd, asmd, fails)
    jsave(W + PRE + '_done.json', sorted(set(done)))
    jsave(W + PRE + '_ph_done.json', phd)
    jsave(W + PRE + '_asm_done.json', sorted(set(asmd)))
    jsave(W + 'plc_failed.json', fails)
    new = None
    if not bridge_ready():
        msg['wait'] = 'bridge olean'
    elif len(pending(state)) < MAXPEND:
        b = 'f%03d' % state['next']
        _, ga = run_script(S + 'plc_asm.py', ['plc_asm.py'], strip_main=True)
        pm = ga['phmod_codes']()
        inflight_asm = {t for info in state['batches'].values() if not info.get('processed') for t in info['A'].values()}
        asm_new, asm_old = [], []
        for mname, codes in sorted(pm.items()):
            tag = ('d' if mname.startswith('P') else 'c') + mname
            if tag in asmd or tag in fails['asm'] or tag in inflight_asm or not all(c in phd for c in codes):
                continue
            # an A file without a manifest (an earlier cycle stopped early) is compiled as it is (same inputs)
            (asm_old if os.path.exists(LEANP + '%s/A%s.lean' % (DIR, tag)) else asm_new).append(tag)
        if asm_new:
            run_script(S + 'plc_asm.py', ['plc_asm.py'] + asm_new)
        A = {'%s/A%s' % (DIR, t): t for t in asm_old + asm_new if os.path.exists(LEANP + '%s/A%s.lean' % (DIR, t))}
        inflight = [c for info in state['batches'].values() if not info.get('processed')
                    for cs in info['G'].values() for c in cs]
        jsave(W + PRE + '_skip.json', sorted(set(done) | set(inflight) | set(fails['codes'])))
        env = {'PLC_SKIP': W + PRE + '_skip.json', 'PLC_MAXTOTAL': str(MAXTOTAL), 'PLC_F4': cfg.get('f4', 'own'),
               'PLC_F4MAP': cfg.get('f4map', '')}
        out, gg = run_script(S + 'plc_gen.py', ['plc_gen.py', b, '400'], env=env)
        msg['gen'] = json.loads(out.strip().splitlines()[-1]) if out.strip() else {}
        msg['prod_rejected'] = len(gg.get('REJECTED', {}))
        gm = jload(W + '%s_modules_%s.json' % (PRE, b), [])
        G = {m['module']: m['codes'] for m in gm}
        H = {}
        if gm or A:
            state['next'] += 1  # the batch name is used (Lean files written): never reuse it
            jsave(STATE, state)
        if gm:
            run_script(S + 'plc_ph.py', ['plc_ph.py', b])
            H = {m['module']: m['codes'] for m in jload(W + '%s_ph_%s.json' % (PRE, b), [])}
        mods = list(A) + list(G) + list(H)
        if mods:
            o = run_mkman(b, mods)
            assert 'q_0000_p_rp27g_%s.json' % b in o, o
            state['batches'][b] = {'A': A, 'G': G, 'H': H, 'leaves': sum(m['leaves'] for m in gm), 'time': now()}
            new = (b, len(A), len(G), len(H), state['batches'][b]['leaves'])
    words = {}
    for line in open(PHW):
        d = json.loads(line)
        if d['leaves']:
            words[d['name']] = len(d['leaves'])
    lv = sum(words.get(c, 0) for c in phd)
    nfail = sum(1 for _ in open(W + 'plc_failures.jsonl')) if os.path.exists(W + 'plc_failures.jsonl') else 0
    rm = msg['rematch']
    gen = msg.get('gen', {})
    line = ('%s cycle %d | ph_X %d/3433 lists, %d/64038 leaves | A %d/437 | pending %d | new %s | failures %d | '
            'f4 %s | ready-wait leaves %s, models without f4 %s | prod rejected %s | match: index %s, fallback %s, '
            'none %s, k-mismatch %s, fam2 new %s%s%s' % (
                now(), state['cycle'], len(phd), lv, len(set(asmd)), len(pending(state)),
                ('%s (A %d, G %d, H %d, %d leaves)' % new) if new else '-', nfail, cfg.get('f4', 'own'),
                gen.get('waiting', '-'), gen.get('models_without_f4', '-'), msg.get('prod_rejected', '-'),
                rm.get('leaf_index'), rm.get('leaf_fallback'), rm.get('leaf_none', 0), rm.get('k_mismatch', 0),
                rm.get('new'), (' | processed %d' % msg['processed']) if msg['processed'] else '',
                (' | WAIT %s' % msg['wait']) if 'wait' in msg else ''))
    with open(LOG, 'a') as fo:
        fo.write(line + '\n')
    return len(phd) >= 3433 and len(set(asmd)) >= 437


def daemonize():
    """Detach from the starting shell (double fork), so that the driver runs on after the starting agent stops."""
    if os.fork() > 0:
        os._exit(0)
    os.setsid()
    if os.fork() > 0:
        os._exit(0)
    si = open(os.devnull)
    so = open(W + 'plc_driver_stdout.log', 'a')
    os.dup2(si.fileno(), 0)
    os.dup2(so.fileno(), 1)
    os.dup2(so.fileno(), 2)


def main():
    if '--daemon' in sys.argv[1:]:
        daemonize()
    open(W + 'plc_driver.pid', 'w').write('%d\n' % os.getpid())
    state = jload(STATE, {'cycle': 0, 'next': 1, 'batches': {}})
    with open(LOG, 'a') as fo:
        fo.write('%s start pid %d, series PLT4 (cycle %d s, max pending %d, max leaves per manifest %d)\n' % (
            now(), os.getpid(), CYCLE, MAXPEND, MAXTOTAL))
    while True:
        if os.path.exists(STOP):
            with open(LOG, 'a') as fo:
                fo.write('%s stop file found, exit\n' % now())
            return
        state['cycle'] += 1
        fin = False
        try:
            fin = cycle(state)
        except BaseException as e:  # noqa: BLE001 (SystemExit from a script must not end the driver)
            if isinstance(e, KeyboardInterrupt):
                raise
            with open(ERR, 'a') as fo:
                fo.write('%s cycle %d\n%s\n' % (now(), state['cycle'], traceback.format_exc()))
            with open(LOG, 'a') as fo:
                fo.write('%s cycle %d | ERROR %s (see plc_driver_err.log)\n' % (now(), state['cycle'], repr(e)[:200]))
        jsave(STATE, state)
        if fin:
            with open(LOG, 'a') as fo:
                fo.write('%s DONE: all 3,433 code lists and 437 A modules\n' % now())
            return
        if ONCE:
            return
        for _ in range(max(1, CYCLE // 60)):
            if os.path.exists(STOP):
                break
            time.sleep(60)


main()
