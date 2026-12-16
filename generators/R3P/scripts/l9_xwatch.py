"""R3P (12-11, coordinator 09:1x): queue the extra use modules X<model>_<kk> that wait for their model module
(wd/l9/prod/pending_x.txt, run 68). Every PERIOD seconds (default 300): an X module whose model module M<model> has a
clean LAST compile is queued in a manifest q_0000_<lane>_bx<nnn> (lanes in turn, at most 60 modules per manifest).
Clean = the test of RP27's driver (plc_gen.compiled_modules): the last runner row of the module has exit 0 and is not
killed, the olean is not older than the source, the .out has no 'error' and no 'sorry', only the standard axioms.
An X module that a queue manifest already names is not queued again; X modules on rejected models are never queued.
One log line per action: wd/l9/prod/xwatch.log. Stops when nothing is pending or when wd/l9/prod/xwatch_stop exists.
State: wd/l9/prod/xwatch_state.json.
Run: /usr/sbin/taskpolicy -c utility /usr/bin/python3 -I -B l9_xwatch.py [PERIOD]"""
import os, sys, re, csv, json, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import l9_q

WD = '/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/R3P/wd/l9/prod'
LEANP = '/Users/janis.klaise/git/collatz/erdos64/lean/Erdos64/Planar/'
BUILD = '/Users/janis.klaise/git/collatz/erdos64/lean/.lake/build/lib/lean/Erdos64/Planar/'
CSV = '/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/COORD/qwd/combined_results.csv'
QD = '/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/COORD/qwd/queue'
STD = {'propext', 'Classical.choice', 'Quot.sound'}
REJ = {240, 264, 327, 341, 1020, 1029, 1247, 1267, 1706, 1787, 1933, 2546, 3053, 3110}
LANES = ['l9a', 'l9b', 'l9c']
STATE = os.path.join(WD, 'xwatch_state.json')
LOG = os.path.join(WD, 'xwatch.log')
STOP = os.path.join(WD, 'xwatch_stop')
CAP = 60


def log(msg):
    with open(LOG, 'a') as f:
        f.write('%s %s\n' % (time.strftime('%Y-%m-%d %H:%M:%S'), msg))


def last_rows():
    last = {}
    for row in csv.reader(open(CSV)):
        if len(row) < 3:
            continue
        m = re.match(r'r3p_\w+?_([MUX]\d{5}\w*)$', row[0])
        if m:
            last[m.group(1)] = row
    return last


def manifests():
    """(tag -> .out path, names of the modules in any manifest) over all queue manifests, pending or done."""
    out, names = {}, set()
    for fn in os.listdir(QD):
        if not (fn.startswith('q_') and (fn.endswith('.json') or fn.endswith('.json.done'))):
            continue
        try:
            jobs = json.load(open(os.path.join(QD, fn)))
        except Exception:
            continue
        for j in jobs if isinstance(jobs, list) else []:
            if isinstance(j, dict) and str(j.get('tag', '')).startswith('r3p_'):
                m = re.match(r'r3p_\w+?_([MUX]\d{5}\w*)$', j['tag'])
                if m:
                    names.add(m.group(1))
                if j.get('out'):
                    out[j['tag']] = j['out']
    return out, names


def clean(name, last, outs):
    row = last.get(name)
    if row is None or row[1] != '0' or row[2] != 'False':
        return False
    src, ol = LEANP + 'L9/P/%s.lean' % name, BUILD + 'L9/P/%s.olean' % name
    if not (os.path.exists(ol) and os.path.exists(src) and os.path.getmtime(ol) >= os.path.getmtime(src)):
        return False
    o = outs.get(row[0])
    if not o or not os.path.exists(o):
        return False
    txt = open(o, errors='replace').read()
    if 'error' in txt or 'sorry' in txt:
        return False
    for line in txt.splitlines():
        if 'depends on axioms' in line:
            ax = line.rstrip().rsplit('[', 1)[1].rstrip(']').split(', ')
            if not set(a.strip() for a in ax) <= STD:
                return False
    return True


def main():
    period = int(sys.argv[1]) if len(sys.argv) > 1 else 300
    if os.path.exists(STATE):
        st = json.load(open(STATE))
    else:
        pend = []
        for fn in ('pending_x.txt', 'pending_x2.txt'):
            if os.path.exists(os.path.join(WD, fn)):
                pend += [x.strip() for x in open(os.path.join(WD, fn)) if x.strip() and x.strip() not in pend]
        st = dict(pending=[], never=[], queued={}, n=0, batch={ln: 0 for ln in LANES})
        for x in pend:
            (st['never'] if int(x[1:6]) in REJ else st['pending']).append(x)
        json.dump(st, open(STATE, 'w'))
        log('start: %d pending X modules, %d on rejected models never queued (%s)' %
            (len(st['pending']), len(st['never']), ' '.join(st['never'])))
    log('watch loop started, PID %d, period %d s' % (os.getpid(), period))
    while True:
        try:
            last = last_rows()
            outs, names = manifests()
            ready, already = [], []
            for x in st['pending']:
                if x in names:
                    already.append(x)
                elif clean('M' + x[1:6], last, outs):
                    ready.append(x)
            for x in already:
                st['pending'].remove(x)
                log('%s is already in a queue manifest: not queued again' % x)
            while ready:
                part, ready = ready[:CAP], ready[CAP:]
                ln = LANES[st['n'] % len(LANES)]
                st['n'] += 1
                st['batch'][ln] += 1
                name = 'q_0000_%s_bx%03d' % (ln, st['batch'][ln])
                l9_q.queue(name, ['L9/P/' + x for x in part], outdir=os.path.join(WD, 'out', ln))
                for x in part:
                    st['pending'].remove(x)
                    st['queued'][x] = name
                log('queued %s: %d X modules (model last compile clean): %s' % (name, len(part), ' '.join(part)))
            tmp = STATE + '.tmp'
            json.dump(st, open(tmp, 'w'))
            os.replace(tmp, STATE)
        except Exception as e:
            log('error %r' % (e,))
        if not st['pending']:
            log('nothing pending: stop')
            return
        if os.path.exists(STOP):
            log('stop file seen: stop (%d pending)' % len(st['pending']))
            return
        time.sleep(period)


if __name__ == '__main__':
    main()
