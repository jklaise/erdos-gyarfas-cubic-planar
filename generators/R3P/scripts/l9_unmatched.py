"""R3P (12-11): RP27's unmatched placeholder leaves (plc_all2_m.jsonl, runl = fam2 = []): are they arrangements of S17B's
enumeration of their point (any representative), and what does S17B's stage-1/2/3 do with them?"""
import sys, os, json, gzip, collections
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import l9_lmof as LO
LEAVES = '/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/RP27/PLC/wd/plc_all2_m.jsonl'


def main():
    pts = LO.R.load_points()
    key_of_pt = {tuple(sorted(LO.CODE[c] for c, k in p.items() for _ in range(k))): i for i, p in enumerate(pts)}
    um = collections.defaultdict(list)
    for line in open(LEAVES):
        r = json.loads(line)
        if r['runl'] or r['fam2']:
            continue
        um[tuple(sorted(r['order']))].append(r)
    for key, leaves in sorted(um.items()):
        i = key_of_pt.get(key)
        if i is None:
            print(key, len(leaves), 'NOT an S17B point')
            continue
        arrs, _ = LO.R.enumerate_point(pts[i], keep=True)
        idx = {}
        for s, (cells, clusters, sz, rot) in arrs.items():
            a = LO.arr_of_s17b(cells, clusters, sz)
            idx[(tuple(a.cls), tuple(a.ori), tuple(a.gl), a.word)] = s
        hit = sum(1 for r in leaves if (tuple(r['order']), tuple(r['ori']), tuple(r['gl']), r['word']) in idx)
        print(key, 'point', i, 'leaves', len(leaves), 'S17B arrangements', len(arrs), 'leaves found in S17B enumeration', hit,
              flush=True)


if __name__ == '__main__':
    main()
