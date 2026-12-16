"""R3P (12-11): check written production certificates with the Python mirror of the checker.
  l9_verify.py A:B [A2:B2 ...]   model id ranges; the pair order is read from the module file (its literal M), the model
                                 data from models.json (ids < 3026), unm_models.json (3026-3178), t653_models.json (3179+).
Writes wd/l9/prod/verify.jsonl: {id, ok, nodes} or {id, ok: false, leaf: ...} (the first failing kid on a top-down walk)."""
import sys, os, json, re, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import l9_mirror as X
import l9_cert as CE
WD = '/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/R3P/wd/l9/prod'
MODS = '/Users/janis.klaise/git/collatz/erdos64/lean/Erdos64/Planar/L9/P'


def load_models():
    ms = {m['id']: m for m in json.load(open(os.path.join(WD, 'models.json')))}
    um = json.load(open(os.path.join(WD, 'unm_models.json')))
    for m in um['new']:
        ms[m['id']] = m
    for m in json.load(open(os.path.join(WD, 't653_models.json'))):
        ms[m['id']] = m
    return ms


def first_bad(m, pre, k, s, c):
    """The first failing node on a top-down walk (path of option indices), or None."""
    if c[0] != 'node':
        return None if CE.chkLC(m, pre, k, s, c) else ([], c[0])
    if not k < len(m.order):
        return ([], 'node past end')
    opts = CE.optsOf(m, pre, s, k)
    if len(opts) != len(c[1]):
        return ([], 'arity')
    p = m.order[k]
    for t, (o, kid) in enumerate(zip(opts, c[1])):
        if o is None:
            if kid[0] == 'fm':
                u, v = kid[2]
                ok = kid[1] == 0 and u in m.faces[p[0]] and v in m.faces[p[1]] and CE.pfind(s.par, u) == CE.pfind(s.par, v)
                if not ok:
                    return ([t], 'fm none')
                continue
            s2 = CE.PS(s.par, s.msk, s.fl, s.relN | {p}, s.relE, s.ch)
        else:
            s1 = CE.chordPre(m, s, p, o)
            if kid[0] == 'fm':
                if not CE.chordFail(m, s1, p, o, kid[1], kid[2]):
                    return ([t], 'fm %d' % kid[1])
                continue
            s2 = CE.umerge(CE.umerge(s1, o[0][0], o[1][0]), o[0][1], o[1][1])
        r = first_bad(m, pre, k + 1, s2, kid)
        if r is not None:
            return ([t] + r[0], r[1])
    return None


def main():
    ms = load_models()
    ids = []
    for a in sys.argv[1:]:
        lo, hi = [int(x) for x in a.split(':')]
        ids += list(range(lo, hi))
    t0 = time.time()
    nbad = 0
    with open(os.path.join(WD, 'verify.jsonl'), 'a') as fo:
        for n, mid in enumerate(ids):
            fn = os.path.join(MODS, 'M%05d.lean' % mid)
            if not os.path.exists(fn) or mid not in ms:
                continue
            src = open(fn).read()
            mo = re.search(r'\n  order := (\[[^\n]*\])\n', src)
            d = dict(ms[mid]['d'])
            d['order'] = [list(p) for p in json.loads(mo.group(1).replace('(', '[').replace(')', ']'))]
            m = X.M(d)
            pre, why = X.lmPrep(m)
            c = CE.gen(m, pre, pre['st'], 0) if pre is not None else None
            if c is None:
                fo.write(json.dumps(dict(id=mid, ok=False, why='no certificate now')) + '\n')
                nbad += 1
                continue
            c = CE.tuple_of(c)
            bad = first_bad(m, pre, 0, CE.to_ps(m, pre), c)
            if bad is None:
                fo.write(json.dumps(dict(id=mid, ok=True, nodes=CE.count(c))) + '\n')
            else:
                nbad += 1
                fo.write(json.dumps(dict(id=mid, ok=False, path=bad[0], kind=bad[1])) + '\n')
                print('BAD', mid, bad, flush=True)
            fo.flush()
            if n % 200 == 0:
                print(n, 'of', len(ids), 'bad', nbad, '%.0f s' % (time.time() - t0), flush=True)
    print('DONE checked', len(ids), 'bad', nbad, '%.0f s' % (time.time() - t0), flush=True)


if __name__ == '__main__':
    main()
