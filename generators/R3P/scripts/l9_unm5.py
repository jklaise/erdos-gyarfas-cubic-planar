"""R3P (12-11): queue the production for the unmatched leaves: new model modules (d-series) and the extra use modules
X (x-series) whose model module has a fresh olean; the other X modules are listed in wd/l9/prod/pending_x.txt."""
import sys, os, json
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import l9_q
WD = '/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/R3P/wd/l9/prod'
ROOT = '/Users/janis.klaise/git/collatz/erdos64/lean'
LANES = ['l9a', 'l9b', 'l9c']


def fresh(mod):
    src = '%s/Erdos64/Planar/L9/P/%s.lean' % (ROOT, mod)
    ol = '%s/.lake/build/lib/lean/Erdos64/Planar/L9/P/%s.olean' % (ROOT, mod)
    return os.path.exists(ol) and os.path.getmtime(ol) > os.path.getmtime(src)


def pack(items, series):
    load = {ln: 0.0 for ln in LANES}
    per = {ln: [] for ln in LANES}
    for name, e in sorted(items, key=lambda t: -t[1]):
        ln = min(LANES, key=lambda x: load[x])
        load[ln] += e
        per[ln].append((name, e))
    out = []
    for ln in LANES:
        cur, cs, k = [], 0.0, 0
        for name, e in sorted(per[ln]):
            if cur and cs + e > 1800:
                k += 1
                out.append(l9_q.queue('q_0000_%s_%s%03d' % (ln, series, k), ['L9/P/' + n for n in cur],
                                      outdir=os.path.join(WD, 'out', ln)))
                cur, cs = [], 0.0
            cur.append(name)
            cs += e
        if cur:
            k += 1
            out.append(l9_q.queue('q_0000_%s_%s%03d' % (ln, series, k), ['L9/P/' + n for n in cur],
                                  outdir=os.path.join(WD, 'out', ln)))
    return out, load


def main():
    new, xs = [], []
    for line in open(os.path.join(WD, 'unm_stats.jsonl')):
        r = json.loads(line)
        if 'xmodule' in r:
            xs.append(r)
        elif 'err' not in r:
            new.append(('M%05d' % r['id'], r['est']))
    q1, l1 = pack(new, 'd')
    ready = [(r['xmodule'], 3.0 + 0.2 * r['uses']) for r in xs if fresh('M%05d' % r['model'])]
    wait = [r['xmodule'] for r in xs if not fresh('M%05d' % r['model'])]
    q2, l2 = pack(ready, 'x')
    open(os.path.join(WD, 'pending_x.txt'), 'w').write('\n'.join(wait) + '\n')
    print('new model manifests', len(q1), 'loads h', {k: round(v / 3600, 2) for k, v in l1.items()})
    print('X manifests', len(q2), 'ready', len(ready), 'pending (model not compiled yet)', len(wait))


if __name__ == '__main__':
    main()
