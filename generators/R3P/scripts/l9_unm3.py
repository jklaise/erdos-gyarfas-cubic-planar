"""R3P (12-11): S17B's stage-3 choice (ST.analyse) on RP27's unmatched placeholder leaves (rebuilt as S17B arrangements
at the leaf's own representative), and normalised models for the chosen RUNL window / FAM2 pairs.
Writes wd/l9/prod/unm_uses.jsonl (same format as uses.jsonl, plus the leaf record) and prints the tool counts."""
import sys, os, json, collections, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import l9_lmof as LO
import l9_prodlib as PL
from l9_unm2 import rebuild
S17B = '/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/S17B'
import s17b_st3 as ST
LEAVES = '/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/RP27/PLC/wd/plc_all2_m.jsonl'
OUT = '/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/R3P/wd/l9/prod/unm_uses.jsonl'


def main():
    if hasattr(ST, 'L11'):
        ST.L11[0] = True
    tools = collections.Counter(); bad = collections.Counter(); n = 0; t0 = time.time()
    with open(OUT, 'w') as fo:
        for line in open(LEAVES):
            r = json.loads(line)
            if r['runl'] or r['fam2'] or 21 in r['order']:
                continue
            cells, clusters, sz = rebuild(r)
            A = LO.KL.Arr(cells, clusters, sz)
            tool, info = ST.analyse(A)
            tools[tool] += 1
            n += 1
            leaf = {k: r[k] for k in ('module', 'code', 'order', 'ori', 'gl', 'word')}
            if tool == 'RUNL':
                todo = [(0, info['run'], (), info['run'])]
            elif tool == 'FAM2':
                todo = [(j, ST.window_between(p, q), ((ST.face_id(A, p), ST.face_id(A, q)),), None)
                        for j, (p, q) in enumerate(info['unc'])]
            else:
                fo.write(json.dumps(dict(leaf=leaf, err='tool %s' % tool, info=str(info)[:200])) + '\n')
                continue
            for j, w, forced, wr in todo:
                rec = dict(leaf=leaf, i=-1, s='leaf', tool=tool, j=j, w=list(w), forced=[list(f) for f in forced],
                           run=list(wr) if wr else None)
                try:
                    res = PL.build(A, (cells, clusters, sz), w, forced, wr)
                except Exception as e:
                    res = None
                    rec['err'] = 'exc %r' % (e,)
                if res is None:
                    rec.setdefault('err', 'build')
                    bad['build'] += 1
                else:
                    d, m, pre, a, W, mm = res
                    if (list(a.cls), list(a.ori), list(a.gl), a.word) != (r['order'], r['ori'], r['gl'], r['word']):
                        rec['err'] = 'arr mismatch'
                        bad['arr'] += 1
                    ok = LO.lmOK(a, W)
                    ok = ok[0] if isinstance(ok, tuple) else ok
                    if not ok:
                        rec['err'] = 'lmOK'
                        bad['lmOK'] += 1
                    rec.update(a=[a.cls, a.ori, a.gl, a.word], W=W, d=d)
                fo.write(json.dumps(rec) + '\n')
            if n % 200 == 0:
                print(n, dict(tools), dict(bad), '%.0f s' % (time.time() - t0), flush=True)
    print('DONE leaves', n, 'tools', dict(tools), 'problems', dict(bad), '%.0f s' % (time.time() - t0), flush=True)


if __name__ == '__main__':
    main()
