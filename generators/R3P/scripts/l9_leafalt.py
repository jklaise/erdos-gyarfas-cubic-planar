"""R3P (12-11): leaf-level alternatives for the placeholder leaves whose chosen FAM2 family uses a GAP pair
(repair step (c), wd/l9/prod/repair.jsonl "fix": "GAP"); coordinator 06:5x.
For each affected leaf (RP27's FAM2 record, PLC/wd/plc_all4_f2.jsonl, whose cpuse names a GAP use), with the exact
checker mirror (`l9_prod.checked_cert`: certificate of order A or C accepted by the mirror and lcF4):
  (ii)  a RUNL window: S17B's runl_candidates(A), model with the run as window and witness;
  (i)   another blocked family: S17B's blocked_families(A), every UNC pair (p, q) certified by a model of the window
        window_between(p, q) with the forced chord (face_id p, face_id q);
  (iii) wider windows for the GAP pairs: up to EXTRA positions on each side (total length <= 16).
Writes wd/l9/prod/leafalt.jsonl (one line per leaf: record + result) and wd/l9/prod/gap_open_leaves.jsonl (open leaves:
point, cls, ori, gl, word, module, code)."""
import sys, os, json, time, signal
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import l9_lmof as LO
import l9_unm2
import l9_prodlib as PL
import l9_prod as PR
import s17b_st3 as ST
WD = '/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/R3P/wd/l9/prod'
F2 = '/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/RP27/PLC/wd/plc_all4_f2.jsonl'
K = 17
EXTRA = 5


def gap_uses():
    """{(model, use index)} of the GAP uses."""
    ms = {m['id']: m for m in json.load(open(os.path.join(WD, 'models.json')))}
    um = json.load(open(os.path.join(WD, 'unm_models.json')))
    for m in um['new']:
        ms[m['id']] = m
    out = {}
    for l in open(os.path.join(WD, 'repair2.jsonl')):
        r = json.loads(l)
        if r.get('fix') != 'GAP':
            continue
        u = r['use']
        for k, v in enumerate(ms[r['id']]['uses']):
            if all(v.get(key) == u.get(key) for key in ('i', 's', 'tool', 'j', 'w', 'forced', 'a')):
                out[(r['id'], k)] = u
                break
        else:
            print('GAP use not found in its model', r['id'], u.get('s'), flush=True)
    return out


class Timeout(Exception):
    pass


def _alarm(signum, frame):
    raise Timeout()


LIMIT = 60
TIMEOUTS = [0]


def accepted(A, raw, w, forced, run, cache):
    key = (tuple(w), tuple(tuple(f) for f in forced), tuple(run) if run else None)
    if key in cache:
        return cache[key]
    ok = False
    signal.alarm(LIMIT)
    try:
        res = PL.build(A, raw, w, forced, run)
        if res is not None:
            d, m, pre, a, W, mm = res
            lo = LO.lmOK(a, W)
            if (lo[0] if isinstance(lo, tuple) else lo) and PR.checked_cert(d) is not None:
                ok = True
    except Timeout:
        TIMEOUTS[0] += 1
    except Exception:
        pass
    finally:
        signal.alarm(0)
    cache[key] = ok
    return ok


def wider(w):
    lo, L = w[0], len(w)
    out = []
    for extra in range(1, 2 * EXTRA + 1):
        for left in range(0, extra + 1):
            right = extra - left
            if left > EXTRA or right > EXTRA or L + extra > 16:
                continue
            out.append([(lo - left + t) % K for t in range(L + extra)])
    return out


def main():
    signal.signal(signal.SIGALRM, _alarm)
    ST.L11[0] = True
    gaps = gap_uses()
    print('gap uses', len(gaps), flush=True)
    leaves = []
    for line in open(F2):
        r = json.loads(line)
        if any((u[0], u[1]) in gaps for u in (r.get('cpuse') or [])):
            leaves.append(r)
    print('affected leaves', len(leaves), flush=True)
    t0 = time.time()
    nopen = 0
    with open(os.path.join(WD, 'leafalt.jsonl'), 'w') as fo, open(os.path.join(WD, 'gap_open_leaves.jsonl'), 'w') as fg:
        for n, r in enumerate(leaves):
            cells, clusters, sz = l9_unm2.rebuild(r)
            A = LO.KL.Arr(cells, clusters, sz)
            raw = (cells, clusters, sz)
            cache = {}
            how = None
            # (ii) RUNL windows
            for pos, bnd in ST.runl_candidates(A):
                if accepted(A, raw, pos, [], pos, cache):
                    how = ['RUNL', pos]
                    break
            # (i) other blocked families
            if how is None:
                for unc, fam in ST.blocked_families(A):
                    good = True
                    for p, q in unc:
                        w = ST.window_between(p, q)
                        forced = [(ST.face_id(A, p), ST.face_id(A, q))]
                        if not accepted(A, raw, w, forced, None, cache):
                            good = False
                            break
                    if good:
                        how = ['FAM2', [list(pq) for pq in unc], [list(t) if isinstance(t, tuple) else t for t in fam]]
                        break
            # (iii) wider windows for the GAP pairs of the chosen family
            if how is None:
                ok_all = True
                wins = []
                for u in r['cpuse']:
                    if (u[0], u[1]) not in gaps:
                        continue
                    g = gaps[(u[0], u[1])]
                    forced = [tuple(f) for f in g['forced']]
                    found = None
                    for w2 in wider(g['w']):
                        if accepted(A, raw, w2, forced, None, cache):
                            found = w2
                            break
                    if found is None:
                        ok_all = False
                        break
                    wins.append(found)
                if ok_all:
                    how = ['WIDER', wins]
            rec = dict(module=r['module'], code=r['code'], order=r['order'], ori=r['ori'], gl=r['gl'], word=r['word'],
                       point=[g['i'] for (mk, g) in gaps.items() if any((u[0], u[1]) == mk for u in r['cpuse'])][:1],
                       how=how, tested=len(cache), timeouts=TIMEOUTS[0])
            fo.write(json.dumps(rec) + '\n')
            fo.flush()
            if how is None:
                nopen += 1
                fg.write(json.dumps(dict(point=rec['point'], cls=r['order'], ori=r['ori'], gl=r['gl'], word=r['word'],
                                         module=r['module'], code=r['code'])) + '\n')
                fg.flush()
            print(n, r['module'], r['code'], 'closed by' if how else 'OPEN', how[0] if how else '',
                  'models tested', len(cache), '%.0f s' % (time.time() - t0), flush=True)
    print('DONE leaves', len(leaves), 'open', nopen, '%.0f s' % (time.time() - t0), flush=True)


if __name__ == '__main__':
    main()
