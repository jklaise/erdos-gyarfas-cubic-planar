"""R3P (12-11): resumable repair step (c) with a time limit per window (replaces the stopped run of l9_repair.py).
Reads wd/l9/prod/repair.jsonl (records of the first run): a use with a "window" record is rebuilt directly with its
recorded window; a "GAP" use stays a gap; other uses search the wider windows (up to 3 positions on each side, total
length <= 16), each window limited to LIMIT seconds (SIGALRM; a timeout counts as no model). Models without records
first try the other pair order (module rewritten in place: none of them compiled clean).
Writes wd/l9/prod/repair2.jsonl, the new window models (ids from FIRST_NEW, f4 inline) and repair_models.json."""
import sys, os, json, signal, collections, time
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
LIMIT = 90


class Timeout(Exception):
    pass


def _alarm(signum, frame):
    raise Timeout()


def ukey(mid, u):
    return (mid, u.get('i'), u.get('s'), u.get('tool'), u.get('j'))


def arrangement(u, cache):
    if 'leaf' in u:
        cells, clusters, sz = l9_unm2.rebuild(dict(u['leaf']))
    else:
        key = u['i']
        if key not in cache:
            pts = LO.R.load_points()
            cache[key] = LO.R.enumerate_point(pts[key], keep=True)[0]
        cells, clusters, sz, rot = cache[key][u['s']]
    return LO.KL.Arr(cells, clusters, sz), (cells, clusters, sz)


def window_of(W):
    """The contiguous cyclic window with position set W."""
    S = set(W)
    for p in W:
        if (p - 1) % K not in S:
            return [(p + t) % K for t in range(len(W))]
    return sorted(W)


def windows(w):
    lo, L = w[0], len(w)
    out = []
    for extra in range(1, 7):
        for left in range(0, extra + 1):
            right = extra - left
            if left > 3 or right > 3 or L + extra > 16:
                continue
            out.append([(lo - left + t) % K for t in range(L + extra)])
    return out


def try_window(A, raw, w2, forced, run):
    """(d', cert, nodes, a, W) of an accepted model of the window, or None (also on timeout)."""
    signal.alarm(LIMIT)
    try:
        res = PL.build(A, raw, w2, forced, run)
        if res is None:
            return None
        d2, m2, pre2, a2, W2, mm2 = res
        ok = LO.lmOK(a2, W2)
        if not (ok[0] if isinstance(ok, tuple) else ok):
            return None
        cc = PR.checked_cert(d2)
        if cc is None:
            return None
        return cc[0], cc[1], cc[2], a2, W2
    except Timeout:
        return 'timeout'
    finally:
        signal.alarm(0)


def main():
    signal.signal(signal.SIGALRM, _alarm)
    ST.L11[0] = True
    prev = {}
    for l in open(os.path.join(WD, 'repair.jsonl')):
        r = json.loads(l)
        if r['fix'] == 'window':
            i, s_, tool, j = r['use']
            prev[(r['id'], i, s_, tool, j)] = ('window', r['W'])
        elif r['fix'] == 'GAP':
            prev[ukey(r['id'], r['use'])] = ('GAP', None)
        elif r['fix'] == 'order':
            prev[('order', r['id'])] = ('order', None)
    bad = sorted(set(json.loads(l)['id'] for l in open(os.path.join(WD, 'verify.jsonl')) if not json.loads(l)['ok']))
    ms = {m['id']: m for m in json.load(open(os.path.join(WD, 'models.json')))}
    um = json.load(open(os.path.join(WD, 'unm_models.json')))
    for m in um['new']:
        ms[m['id']] = m
    for m in json.load(open(os.path.join(WD, 't653_models.json'))):
        ms[m['id']] = m
    cache = {}
    newm = collections.OrderedDict()
    gaps = []
    t0 = time.time()
    with open(os.path.join(WD, 'repair2.jsonl'), 'a') as fo:
        for mid in bad:
            rec = ms[mid]
            seen = any(k[0] == mid for k in prev if k[0] != 'order')
            if not seen and ('order', mid) not in prev:
                signal.alarm(LIMIT * 4)
                try:
                    cc = PR.checked_cert(rec['d'])
                except Timeout:
                    cc = None
                finally:
                    signal.alarm(0)
                if cc is not None:
                    d, cert, nc = cc
                    text, nb, ns = PR.module_text(mid, d, rec['uses'], cert, 1200, nc, 'P')
                    open(os.path.join(OUTD, 'M%05d.lean' % mid), 'w').write(text)
                    for name, t in PR.use_modules(mid, rec['uses'], 'P'):
                        open(os.path.join(OUTD, name + '.lean'), 'w').write(t)
                    fo.write(json.dumps(dict(id=mid, fix='order', nodes=nc)) + '\n')
                    fo.flush()
                    print('model', mid, 'fixed by the other order', nc, flush=True)
                    continue
            for u in rec['uses']:
                k = ukey(mid, u)
                forced = [tuple(f) for f in u['forced']]
                if k in prev and prev[k][0] == 'GAP':
                    gaps.append(dict(model=mid, use=u))
                    fo.write(json.dumps(dict(id=mid, fix='GAP', use=u, from_run=1)) + '\n')
                    fo.flush()
                    continue
                A, raw = arrangement(u, cache)
                cands = [window_of(prev[k][1])] if k in prev else windows(u['w'])
                done = False
                timeouts = 0
                for w2 in cands:
                    res = try_window(A, raw, w2, forced, u['run'])
                    if res == 'timeout':
                        timeouts += 1
                        continue
                    if res is None:
                        continue
                    d2, cert2, nc2, a2, W2 = res
                    key = PL.content_key(d2)
                    ent = newm.setdefault(key, dict(d=d2, cert=cert2, nodes=nc2, uses=[]))
                    u2 = dict(u)
                    u2.update(w=w2, a=[a2.cls, a2.ori, a2.gl, a2.word], W=W2)
                    ent['uses'].append(u2)
                    fo.write(json.dumps(dict(id=mid, fix='window', use=[u.get('i'), u.get('s'), u['tool'], u['j']],
                                             W=W2, nodes=nc2)) + '\n')
                    fo.flush()
                    done = True
                    break
                if not done:
                    gaps.append(dict(model=mid, use=u))
                    fo.write(json.dumps(dict(id=mid, fix='GAP', use=u, timeouts=timeouts)) + '\n')
                    fo.flush()
                    print('GAP model', mid, 'use', u.get('i'), u['tool'], u['j'], u['W'], 'timeouts', timeouts,
                          '%.0f s' % (time.time() - t0), flush=True)
            print('model', mid, 'done', '%.0f s' % (time.time() - t0), flush=True)
    ids = []
    for kk, (key, ent) in enumerate(newm.items()):
        nid = FIRST_NEW + kk
        text, nb, ns = PR.module_text(nid, ent['d'], ent['uses'], ent['cert'], 1200, ent['nodes'], 'P')
        open(os.path.join(OUTD, 'M%05d.lean' % nid), 'w').write(text)
        for name, t in PR.use_modules(nid, ent['uses'], 'P'):
            open(os.path.join(OUTD, name + '.lean'), 'w').write(t)
        ids.append(nid)
    json.dump([dict(id=FIRST_NEW + kk, d=ent['d'], uses=ent['uses'], nodes=ent['nodes'])
               for kk, (key, ent) in enumerate(newm.items())], open(os.path.join(WD, 'repair_models.json'), 'w'))
    print('DONE bad models', len(bad), 'new window models', len(ids), 'gap uses', len(gaps),
          '%.0f s' % (time.time() - t0), flush=True)


if __name__ == '__main__':
    main()
