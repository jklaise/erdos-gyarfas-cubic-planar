"""R3P (12-11): rebuild RP27's unmatched placeholder leaves as S17B arrangements (build_template + sizes from the
word) and test S17B's enumeration constraints; report which constraint kinds fail, and the canonical-class match with
S17B's enumeration."""
import sys, os, json, collections
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import l9_lmof as LO
R = LO.R
K = 17
LEAVES = '/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/RP27/PLC/wd/plc_all2_m.jsonl'
NAME = {v: k for k, v in LO.CODE.items()}


def rebuild(r):
    order = [NAME[c] for c in r['order']]
    orients = [1 if o else -1 for o in r['ori']]
    cells, clusters = R.build_template(order, orients, list(r['gl']))
    sz = []
    for p in range(K):
        c = cells[p]
        if c[0] == 'c':
            sz.append(c[3])
        else:
            v = (r['word'] >> (4 * p)) & 15
            sz.append('B' if v == 0 else v)
    return cells, clusters, sz


def main():
    fails = collections.Counter(); tot = collections.Counter(); ok_all = collections.Counter(); ex = {}
    canon_hit = collections.Counter()
    pts = R.load_points()
    key_of_pt = {tuple(sorted(LO.CODE[c] for c, k in p.items() for _ in range(k))): i for i, p in enumerate(pts)}
    enum_cache = {}
    for line in open(LEAVES):
        r = json.loads(line)
        if r['runl'] or r['fam2'] or 21 in r['order']:
            continue
        key = tuple(sorted(r['order']))
        tot[key] += 1
        try:
            cells, clusters, sz = rebuild(r)
        except Exception as e:
            fails[(key, 'rebuild ' + repr(e)[:60])] += 1
            continue
        cons = R.constraints(cells, clusters)
        bad = [con for con in cons if not R.check(con, sz)]
        if not bad:
            ok_all[key] += 1
        else:
            for con in bad[:1]:
                fails[(key, str(con[0])[:40])] += 1
                ex.setdefault(key, (r['order'], r['ori'], r['gl'], r['w'], str(con)[:200]))
        # canonical class match against S17B's enumeration of the point
        i = key_of_pt[key]
        if i not in enum_cache:
            arrs, _ = R.enumerate_point(pts[i], keep=True)
            enum_cache[i] = set(arrs.keys())
        toks = []
        for p in range(K):
            c = cells[p]
            toks.append('%s/%d' % (clusters[c[1]]['cls'], c[3]) if c[0] == 'c' else 'g/%s' % sz[p])
        s, rot = R.canonical(toks, True)
        if s in enum_cache[i]:
            canon_hit[key] += 1
    for k in sorted(tot):
        print(k, 'leaves', tot[k], 'pass S17B constraints', ok_all[k], 'canonical class in S17B enumeration', canon_hit[k])
    print('failing constraint kinds:', dict(fails))
    for k, v in ex.items():
        print('example', k, v)


if __name__ == '__main__':
    main()
