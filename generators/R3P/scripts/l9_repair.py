"""R3P (12-11) repair step (c) for models whose certificate the mirror rejects (wd/l9/prod/verify.jsonl, ok false):
  1. the other pair order (checked_cert tries orders A and C, each checked by the mirror): if accepted, the module
     M<id> is written again (same uses);
  2. else, per use, wider windows (FAM2: the pair window widened by up to 3 positions on each side; RUNL: the run
     window widened the same way, the witness run unchanged): the first window whose model has a mirror-checked
     certificate; equal models are grouped into new modules M<id> from FIRST_NEW;
  3. a use with no accepted model = GAP (printed with its leaf data; repair step (d): stop and report).
Writes wd/l9/prod/repair.jsonl and the modules; prints the summary."""
import sys, os, json, collections
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import l9_lmof as LO
LO.C.CLASS_KEY['T653'] = 24
LO.CODE['T653'] = 21
import l9_unm2
l9_unm2.NAME[21] = 'T653'
import l9_prodlib as PL
import l9_prod as PR
import s17b_st3 as ST
WD = '/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/R3P/wd/l9/prod'
OUTD = '/Users/janis.klaise/git/collatz/erdos64/lean/Erdos64/Planar/L9/P'
K = 17
FIRST_NEW = 3188


def arrangement(u, cache):
    """(A, raw) of a use: S17B point arrangement or a placeholder leaf."""
    if 'leaf' in u:
        r = dict(u['leaf'])
        cells, clusters, sz = l9_unm2.rebuild(r)
    else:
        key = u['i']
        if key not in cache:
            pts = LO.R.load_points()
            cache[key] = LO.R.enumerate_point(pts[key], keep=True)[0]
        cells, clusters, sz, rot = cache[key][u['s']]
    return LO.KL.Arr(cells, clusters, sz), (cells, clusters, sz)


def windows(w):
    """Wider contiguous windows around the window w (in increasing size)."""
    lo, L = w[0], len(w)
    out = []
    for extra in range(1, 7):
        for left in range(0, extra + 1):
            right = extra - left
            if left > 3 or right > 3 or L + extra > 16:
                continue
            out.append([(lo - left + t) % K for t in range(L + extra)])
    return out


def main():
    ST.L11[0] = True
    bad = [json.loads(l)['id'] for l in open(os.path.join(WD, 'verify.jsonl')) if not json.loads(l)['ok']]
    bad = sorted(set(bad))
    ms = {m['id']: m for m in json.load(open(os.path.join(WD, 'models.json')))}
    um = json.load(open(os.path.join(WD, 'unm_models.json')))
    for m in um['new']:
        ms[m['id']] = m
    for m in json.load(open(os.path.join(WD, 't653_models.json'))):
        ms[m['id']] = m
    cache = {}
    newm = collections.OrderedDict()
    gaps = []
    fixed_order = []
    with open(os.path.join(WD, 'repair.jsonl'), 'a') as fo:
        for mid in bad:
            rec = ms[mid]
            cc = PR.checked_cert(rec['d'])
            if cc is not None:
                d, cert, nc = cc
                text, nb, ns = PR.module_text(mid, d, rec['uses'], cert, 1200, nc, 'P')
                open(os.path.join(OUTD, 'M%05d.lean' % mid), 'w').write(text)
                for name, t in PR.use_modules(mid, rec['uses'], 'P'):
                    open(os.path.join(OUTD, name + '.lean'), 'w').write(t)
                fixed_order.append(mid)
                fo.write(json.dumps(dict(id=mid, fix='order', nodes=nc)) + '\n')
                fo.flush()
                print('model', mid, 'fixed by the other order', nc, flush=True)
                continue
            # per use: wider windows
            for u in rec['uses']:
                A, raw = arrangement(u, cache)
                done = False
                for w2 in windows(u['w']):
                    forced = [tuple(f) for f in u['forced']]
                    res = PL.build(A, raw, w2, forced, u['run'])
                    if res is None:
                        continue
                    d2, m2, pre2, a2, W2, mm2 = res
                    ok = LO.lmOK(a2, W2)
                    if not (ok[0] if isinstance(ok, tuple) else ok):
                        continue
                    cc2 = PR.checked_cert(d2)
                    if cc2 is None:
                        continue
                    key = PL.content_key(cc2[0])
                    ent = newm.setdefault(key, dict(d=cc2[0], cert=cc2[1], nodes=cc2[2], uses=[]))
                    u2 = dict(u)
                    u2.update(w=w2, a=[a2.cls, a2.ori, a2.gl, a2.word], W=W2)
                    ent['uses'].append(u2)
                    fo.write(json.dumps(dict(id=mid, fix='window', use=[u.get('i'), u.get('s'), u['tool'], u['j']],
                                             W=W2, nodes=cc2[2])) + '\n')
                    fo.flush()
                    done = True
                    break
                if not done:
                    gaps.append(dict(model=mid, use=u))
                    fo.write(json.dumps(dict(id=mid, fix='GAP', use=u)) + '\n')
                    fo.flush()
                    print('GAP model', mid, 'use', u.get('i'), u.get('s'), u['tool'], u['j'], u['W'], flush=True)
    # new models from wider windows
    ids = []
    for k, (key, ent) in enumerate(newm.items()):
        nid = FIRST_NEW + k
        text, nb, ns = PR.module_text(nid, ent['d'], ent['uses'], ent['cert'], 1200, ent['nodes'], 'P')
        open(os.path.join(OUTD, 'M%05d.lean' % nid), 'w').write(text)
        for name, t in PR.use_modules(nid, ent['uses'], 'P'):
            open(os.path.join(OUTD, name + '.lean'), 'w').write(t)
        ids.append(nid)
    json.dump([dict(id=FIRST_NEW + k, d=ent['d'], uses=ent['uses']) for k, (key, ent) in enumerate(newm.items())],
              open(os.path.join(WD, 'repair_models.json'), 'w'))
    print('DONE bad models', len(bad), 'fixed by order', len(fixed_order), fixed_order, 'new window models', len(ids),
          'gaps', len(gaps), flush=True)


if __name__ == '__main__':
    main()
