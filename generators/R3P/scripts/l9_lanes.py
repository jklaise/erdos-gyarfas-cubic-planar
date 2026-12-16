"""R3P L9 production lanes (12-10): pack written modules into ~30-minute manifests for the three lanes.

  l9_lanes.py STATS.jsonl SUBDIR IDS TAG [--dry]
    STATS = stats lines of l9_prod.py write; SUBDIR = module directory below L9 (P or PT);
    IDS = 'a:b' or 'i,j,..' (models to queue); TAG = batch tag (e.g. b001).
Estimated seconds per module = T0 + cnodes * TN + uses * TU (constants below, calibrated by the pilots).
Lanes l9a, l9b, l9c get modules greedily (largest first, to the least loaded lane); each lane's modules are cut into
manifests of at most MAXS seconds: q_0000_<lane>_<TAG>_<k>.json. Prints the plan; queues unless --dry."""
import sys, os, json
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import l9_q

T0, TN, TU = 3.0, 0.0016, 0.3
MAXS = 1800
LANES = ['l9a', 'l9b', 'l9c']
OUT = '/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/R3P/wd/l9/prod/out'


def est(st):
    return T0 + st['cnodes'] * TN + st['uses'] * TU


def main():
    stats_fn, sub, ids, tag = sys.argv[1:5]
    dry = '--dry' in sys.argv
    st = {}
    for line in open(stats_fn):
        r = json.loads(line)
        if 'err' not in r:
            st[r['id']] = r
    if ':' in ids:
        a, b = ids.split(':')
        sel = [i for i in range(int(a), int(b)) if i in st]
    else:
        sel = [int(x) for x in ids.split(',') if int(x) in st]
    sel.sort(key=lambda i: -est(st[i]))
    load = {ln: 0.0 for ln in LANES}
    mods = {ln: [] for ln in LANES}
    for i in sel:
        ln = min(LANES, key=lambda x: load[x])
        load[ln] += est(st[i])
        mods[ln].append(i)
    for ln in LANES:
        cur, cur_s, k = [], 0.0, 0
        batches = []
        for i in sorted(mods[ln]):
            e = est(st[i])
            if cur and cur_s + e > MAXS:
                batches.append(cur)
                cur, cur_s = [], 0.0
            cur.append(i)
            cur_s += e
        if cur:
            batches.append(cur)
        for k, b in enumerate(batches):
            name = 'q_0000_%s_%s_%02d' % (ln, tag, k)
            secs = sum(est(st[i]) for i in b)
            print(name, len(b), 'modules', '%.0f s' % secs, b[:6], '...' if len(b) > 6 else '')
            if not dry:
                l9_q.queue(name, ['L9/%s/M%05d' % (sub, i) for i in b], outdir=os.path.join(OUT, ln))
    print('lane loads (s):', {ln: round(v) for ln, v in load.items()})


if __name__ == '__main__':
    main()
