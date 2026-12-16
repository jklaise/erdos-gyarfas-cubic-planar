"""R3P (12-11): the 36 placeholder leaves of the two T653 points. S17B's tables get the class T653 (key 24, the
geometry geo(24): chain LF RF F5 T3, sizes 6 6 5 3) at run time (S17B's files unchanged); then the same pipeline as
the class-8 leaves: rebuild at the leaf's representative, ST.analyse (L11 on), normalised models, certificates
(best of orders A/C), modules L9/P/M<id> (ids after 3178) with wb, stats wd/l9/prod/t653_stats.jsonl.
A leaf without a refuting model is printed as GAP."""
import sys, os, json, collections
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import l9_lmof as LO
LO.C.CLASS_KEY['T653'] = 24
LO.CODE['T653'] = 21
import l9_unm2
l9_unm2.NAME[21] = 'T653'
from l9_unm2 import rebuild
import l9_prodlib as PL
import l9_prod as PR
import s17b_st3 as ST
LEAVES = '/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/RP27/PLC/wd/plc_all2_m.jsonl'
WD = '/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/R3P/wd/l9/prod'
OUTD = '/Users/janis.klaise/git/collatz/erdos64/lean/Erdos64/Planar/L9/P'
FIRST_ID = 3179


def main():
    ST.L11[0] = True
    tools = collections.Counter(); gaps = []
    uses = []
    for line in open(LEAVES):
        r = json.loads(line)
        if r['runl'] or r['fam2'] or 21 not in r['order']:
            continue
        leaf = {k: r[k] for k in ('module', 'code', 'order', 'ori', 'gl', 'word')}
        cells, clusters, sz = rebuild(r)
        A = LO.KL.Arr(cells, clusters, sz)
        tool, info = ST.analyse(A)
        tools[tool] += 1
        if tool == 'RUNL':
            todo = [(0, info['run'], (), info['run'])]
        elif tool == 'FAM2':
            todo = [(j, ST.window_between(p, q), ((ST.face_id(A, p), ST.face_id(A, q)),), None)
                    for j, (p, q) in enumerate(info['unc'])]
        else:
            gaps.append((leaf, 'tool %s %s' % (tool, str(info)[:100])))
            continue
        for j, w, forced, wr in todo:
            res = PL.build(A, (cells, clusters, sz), w, forced, wr)
            if res is None:
                gaps.append((leaf, 'build'))
                continue
            d, m, pre, a, W, mm = res
            ok = LO.lmOK(a, W)
            ok = ok[0] if isinstance(ok, tuple) else ok
            if (list(a.cls), list(a.ori), list(a.gl), a.word) != (r['order'], r['ori'], r['gl'], r['word']) or not ok:
                gaps.append((leaf, 'arr/lmOK'))
                continue
            uses.append(dict(leaf=leaf, i=-1, s='leaf', tool=tool, j=j, w=list(w), forced=[list(f) for f in forced],
                             run=list(wr) if wr else None, a=[a.cls, a.ori, a.gl, a.word], W=W, d=d))
    print('leaves by tool', dict(tools), 'uses', len(uses), 'gaps', len(gaps), flush=True)
    for g in gaps:
        print('GAP', json.dumps(g)[:300], flush=True)
    # group into models, certificates, modules
    by = collections.OrderedDict()
    for u in uses:
        by.setdefault(PL.content_key(u['d']), dict(d=u['d'], uses=[]))['uses'].append(
            {k: u[k] for k in ('leaf', 'i', 's', 'tool', 'j', 'w', 'forced', 'run', 'a', 'W')})
    with open(os.path.join(WD, 't653_stats.jsonl'), 'w') as fs:
        for k, (key, rec) in enumerate(by.items()):
            mid = FIRST_ID + k
            bc = PR.best_cert(rec['d'])
            if bc is None:
                print('GAP model', mid, 'no certificate; leaves', [u['leaf']['code'] for u in rec['uses']], flush=True)
                fs.write(json.dumps(dict(id=mid, err='no certificate')) + '\n')
                continue
            d, cert, nc = bc
            text, nb, ns = PR.module_text(mid, d, rec['uses'], cert, 1200, nc, 'P')
            open(os.path.join(OUTD, 'M%05d.lean' % mid), 'w').write(text)
            fs.write(json.dumps(dict(id=mid, cnodes=nc, blocks=nb, spine=ns, uses=len(rec['uses']),
                                     est=round(PR.est_sec(nc, len(rec['uses'])), 1))) + '\n')
            fs.flush()
            print('model', mid, 'nodes', nc, 'uses', len(rec['uses']), flush=True)
    json.dump([dict(id=FIRST_ID + k, d=rec['d'], uses=rec['uses']) for k, (key, rec) in enumerate(by.items())],
              open(os.path.join(WD, 't653_models.json'), 'w'))
    print('DONE models', len(by), flush=True)


if __name__ == '__main__':
    main()
