"""R3P (12-11): `lcF4` facts for the production models.
  l9_f4groups.py plan [--dry]   group the compiled-clean models whose module has no `f4` (written before the f4 change)
      into check modules L9/PF/F<nnnn> (per-block form, scripts/l9_f4check.py), queue them (q_0000_<lane>_b<nnn>,
      before the remaining production manifests of the lane), and rewrite the map file.
  l9_f4groups.py map            only rewrite the map file.
Map: wd/l9/prod/f4_map.jsonl, one JSON per line {"model": "M<id>", "module": <Lean module>, "thm": <theorem>}: the
check module entry for an old module, `M<id>.f4` for a module that carries f4. An entry is usable once the named
module has compiled clean (its olean exists).
State: wd/l9/prod/f4_state.json {"next": n, "batch": {lane: n}, "assigned": {id: "F<nnnn>"}}."""
import sys, os, re, json
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import l9_f4check as FC
WD = '/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/R3P/wd/l9/prod'
LEAN = '/Users/janis.klaise/git/collatz/erdos64/lean/Erdos64/Planar/L9'
LANES = ['l9a', 'l9b', 'l9c']
TIME_MAX = 1800.0      # estimated seconds per check module (0.30 x production time)
BYTES_MAX = 10_000_000  # source bytes of the imported modules
COUNT_MAX = 80


def modules():
    """{id: has_f4} for the production model modules M<id>.lean."""
    out = {}
    for fn in os.listdir(os.path.join(LEAN, 'P')):
        m = re.match(r'^M(\d{5})\.lean$', fn)
        if m:
            src = open(os.path.join(LEAN, 'P', fn)).read()
            out[int(m.group(1))] = bool(re.search(r'^theorem f4 ', src, re.M))
    return out


def compiled():
    """{id: real seconds} for the clean production compiles (last .err with a time line, .out without errors)."""
    res = {}
    for ln in LANES:
        d = os.path.join(WD, 'out', ln)
        if not os.path.isdir(d):
            continue
        for fn in os.listdir(d):
            m = re.match(r'^M(\d{5})\.err$', fn)
            if not m:
                continue
            err = open(os.path.join(d, fn)).read()
            mt = re.search(r'([\d.]+) real', err)
            if not mt or 'maximum resident' not in err:
                continue
            out = open(os.path.join(d, fn[:-4] + '.out')).read()
            if re.search(r'error', out) or 'sorryAx' in out:
                continue
            res[int(m.group(1))] = float(mt.group(1))
    return res


def rejected():
    bad = set()
    fn = os.path.join(WD, 'verify.jsonl')
    if os.path.exists(fn):
        for l in open(fn):
            r = json.loads(l)
            if not r['ok']:
                bad.add(r['id'])
    return bad


def write_map(state, mods):
    lines = []
    for mid in sorted(mods):
        if mods[mid]:
            ns = 'Erdos64.Planar.L9.P.M%05d' % mid
            lines.append(dict(model='M%05d' % mid, module=ns, thm=ns + '.f4'))
        elif str(mid) in state['assigned']:
            ns = 'Erdos64.Planar.L9.PF.' + state['assigned'][str(mid)]
            lines.append(dict(model='M%05d' % mid, module=ns, thm='%s.f4_%d' % (ns, mid)))
    tmp = os.path.join(WD, 'f4_map.jsonl.tmp')
    open(tmp, 'w').write(''.join(json.dumps(r) + '\n' for r in lines))
    os.replace(tmp, os.path.join(WD, 'f4_map.jsonl'))
    return len(lines)


def plan(dry):
    import l9_q
    os.makedirs(os.path.join(WD, 'out', 'pf'), exist_ok=True)
    stf = os.path.join(WD, 'f4_state.json')
    state = json.load(open(stf)) if os.path.exists(stf) else dict(next=1, batch={ln: 0 for ln in LANES}, assigned={})
    mods = modules()
    comp = compiled()
    bad = rejected()
    todo = sorted(mid for mid, has in mods.items()
                  if not has and mid in comp and mid not in bad and str(mid) not in state['assigned'])
    groups, cur, t, b = [], [], 0.0, 0
    for mid in todo:
        sz = os.path.getsize(os.path.join(LEAN, 'P', 'M%05d.lean' % mid))
        e = 0.30 * comp[mid]
        if cur and (t + e > TIME_MAX or b + sz > BYTES_MAX or len(cur) >= COUNT_MAX):
            groups.append((cur, t))
            cur, t, b = [], 0.0, 0
        cur.append(mid)
        t += e
        b += sz
    if cur:
        groups.append((cur, t))
    load = {ln: 0.0 for ln in LANES}
    for ids, t in groups:
        name = 'F%04d' % state['next']
        ln = min(LANES, key=lambda x: load[x])
        print(name, ln, len(ids), 'models', '%.0f s est' % t, ids[:3], '...' if len(ids) > 3 else '', flush=True)
        if dry:
            state['next'] += 1
            continue
        sys.argv = ['l9_f4check.py', name] + [str(i) for i in ids]
        FC.main()
        state['batch'][ln] += 1
        l9_q.queue('q_0000_%s_b%03d' % (ln, state['batch'][ln]), ['L9/PF/' + name],
                   outdir=os.path.join(WD, 'out', 'pf'))
        load[ln] += t
        for i in ids:
            state['assigned'][str(i)] = name
        state['next'] += 1
        json.dump(state, open(stf, 'w'))
    if not dry:
        n = write_map(state, mods)
        print('map entries', n, flush=True)
    print('groups', len(groups), 'models', len(todo), 'old modules not compiled yet',
          sum(1 for mid, has in mods.items() if not has and mid not in comp and mid not in bad), flush=True)


RESULTS = '/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/COORD/qwd/combined_results.csv'
BUILD = '/Users/janis.klaise/git/collatz/erdos64/lean/.lake/build/lib/lean/Erdos64/Planar/L9'


def last_results():
    """{module base name: (exit, killed)} from the LAST runner row of each module."""
    import csv
    res = {}
    with open(RESULTS) as fh:
        for row in csv.DictReader(fh):
            base = row['tag'].rsplit('_', 1)[-1]
            res[base] = (row['exit'], row['killed'])
    return res


def clean(kind, base, res):
    """The LAST compile of module `base` (kind 'PF' or 'P') is clean: runner exit 0 and not killed, no error and no
    sorryAx in its .out, and its olean is newer than its source."""
    if res.get(base) != ('0', 'False'):
        return False
    if kind == 'PF':
        outs = [os.path.join(WD, 'out', 'pf', base + '.out')]
    else:
        outs = [os.path.join(WD, 'out', ln, base + '.out') for ln in LANES]
    outs = [o for o in outs if os.path.exists(o)]
    if not outs:
        return False
    out = max(outs, key=os.path.getmtime)
    txt = open(out).read()
    if re.search(r'error', txt) or 'sorryAx' in txt:
        return False
    olean = os.path.join(BUILD, kind, base + '.olean')
    src = os.path.join(LEAN, kind, base + '.lean')
    return os.path.exists(olean) and os.path.getmtime(olean) > os.path.getmtime(src)


def write_ready():
    """wd/l9/prod/f4_map_ready.jsonl: the entries of f4_map.jsonl whose module's last compile is clean."""
    res = last_results()
    lines = []
    for l in open(os.path.join(WD, 'f4_map.jsonl')):
        r = json.loads(l)
        kind = 'PF' if '.PF.' in r['module'] else 'P'
        if clean(kind, r['module'].split('.')[-1], res):
            lines.append(l if l.endswith('\n') else l + '\n')
    tmp = os.path.join(WD, 'f4_map_ready.jsonl.tmp')
    open(tmp, 'w').write(''.join(lines))
    os.replace(tmp, os.path.join(WD, 'f4_map_ready.jsonl'))
    return len(lines)


def watch(period):
    import time
    while True:
        try:
            plan(False)
            n = write_ready()
            print(time.strftime('%H:%M:%S'), 'ready entries', n, flush=True)
        except Exception as e:
            print(time.strftime('%H:%M:%S'), 'watch error', repr(e), flush=True)
        if os.path.exists(os.path.join(WD, 'f4_watch_stop')):
            print('stop file seen', flush=True)
            return
        time.sleep(period)


if __name__ == '__main__':
    if sys.argv[1] == 'plan':
        plan('--dry' in sys.argv)
    elif sys.argv[1] == 'ready':
        print('ready entries', write_ready())
    elif sys.argv[1] == 'watch':
        watch(int(sys.argv[2]) if len(sys.argv) > 2 else 300)
    else:
        stf = os.path.join(WD, 'f4_state.json')
        st = json.load(open(stf)) if os.path.exists(stf) else dict(assigned={})
        print('map entries', write_map(st, modules()))
