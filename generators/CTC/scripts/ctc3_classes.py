"""CTC3 (2026-12-01): the classes of the shortened cover of a pair, as the per-class covS split checks them.
For every class c = (o, w, x) of ctcSCls (w = False: placement a = x < m1; w = True: wrap r = x < m2) it finds what the
kernel finds for ctcSC: exempt (ctcSEx), or the smallest widening d < Dmax - (m1 + m2) such that every step
t <= 4 c has a run with cOK at (o, ctcSK, ctcSA). cOK is mirrored in Python on the run text (xOK3: no h233, no face 0
in h22 / h231 / h232 / h234). Per class: d, the steps' run keys, their leaves (the cOK traversal of that class).
Run texts are read from CTC/<src>/CtcZ_k1_k2*.lean (src = prod or hard), Dmax from CTC/<src>/status_*.json.
Usage: ctc3_classes.py [--src prod|hard] [--json OUT] k1,k2 [k1,k2 ...]"""
import sys, json, glob, re

CTC = '/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/CTC/'
_A = list(sys.argv)
sys.argv = ['x']
exec(open(CTC + 'scripts/ctc_pairgen.py').read().rsplit("if __name__ == '__main__':", 1)[0])
sys.argv = _A
LEAFC = re.compile(LEAFRE)
HEADRE = re.compile(r'⟨(\d+), (\d+), (\d+), \[')
H22 = re.compile(r'XCert\.h22 \d+ \[([0-9, ]*)\]')
H23 = re.compile(r'XCert\.h23([12]) (\d+) (\d+) ')
H234 = re.compile(r'XCert\.h234 \d+ (\d+) \d+ (\d+) \d+ (\d+)')


def runs_from(src, k1, k2):
    parts = sorted(glob.glob(CTC + '%s/CtcZ_%d_%d_p*.lean' % (src, k1, k2)))
    files = parts if parts else [CTC + '%s/CtcZ_%d_%d.lean' % (src, k1, k2)]
    out = []
    for f in files:
        for line in open(f):
            if line.startswith('  ⟨'):
                t = line.rstrip('\n')[2:]
                if t.endswith(',') or t.endswith(']'):
                    t = t[:-1]
                assert t.startswith('⟨') and t.endswith('⟩'), (f, t[:40], t[-40:])
                out.append(t)
    return out


def c_ok(t):
    """Python mirror of cOK (CtcCert.lean) on a run text: xOK3 on every XCert leaf."""
    if 'XCert.h233' in t or 'XCert.node' in t:
        return False
    for m in H22.finditer(t):
        if any(int(x) == 0 for x in m.group(1).replace(' ', '').split(',') if x != ''):
            return False
    for m in H23.finditer(t):
        if int(m.group(2)) == 0 or int(m.group(3)) == 0:
            return False
    for m in H234.finditer(t):
        if 0 in (int(m.group(1)), int(m.group(2)), int(m.group(3))):
            return False
    n_h = len(re.findall(r'XCert\.h2', t))
    n_seen = len(H22.findall(t)) + len(H23.findall(t)) + len(H234.findall(t))
    assert n_h == n_seen, ('unparsed h2 leaf', n_h, n_seen)
    return True


def classes(k1, k2, texts, dmax):
    m1, m2 = len(em.T[k1]['path']), len(em.T[k2]['path'])
    c = ctcC(k1) + ctcC(k2)
    runs = {}
    for idx, t in enumerate(texts):
        m = HEADRE.match(t)
        key = (int(m.group(1)), int(m.group(2)), int(m.group(3)))
        assert key not in runs, key
        runs[key] = (idx, len(LEAFC.findall(t)), c_ok(t))
    out = []
    for o in range(4):
        for w, xs in ((False, range(m1)), (True, range(m2))):
            for x in xs:
                if (not w and rig(k1, k2, o, x)) or (w and x == 0):
                    out.append({'o': o, 'w': w, 'x': x, 'ex': True})
                    continue
                found = None
                for d in range(dmax - (m1 + m2)):
                    keys = []
                    for t in range(4 * c + 1):
                        if w:
                            K, ap = E2(m1, m2, x) + d + 3 + x + t, E2(m1, m2, x) + d + 3 + t
                        else:
                            K, ap = E1(m1, m2, x) + d + 3 + t, x
                        r = runs.get((o, K, ap))
                        if r is None or not r[2]:
                            break
                        keys.append((o, K, ap))
                    else:
                        found = (d, keys)
                        break
                assert found is not None, ('no widening', k1, k2, o, w, x)
                d, keys = found
                out.append({'o': o, 'w': w, 'x': x, 'ex': False, 'd': d, 'keys': keys,
                            'leaves': sum(runs[k][1] for k in keys),
                            'maxrun': max(runs[k][1] for k in keys),
                            'last': max(runs[k][0] for k in keys)})
    return out, {'m1': m1, 'm2': m2, 'c': c, 'runs': len(texts), 'nok': sum(1 for v in runs.values() if v[2])}


def main():
    args = sys.argv[1:]
    src, jout = 'prod', None
    while args and args[0].startswith('--'):
        if args[0] == '--src':
            src, args = args[1], args[2:]
        elif args[0] == '--json':
            jout, args = args[1], args[2:]
        else:
            raise SystemExit('unknown option ' + args[0])
    st = {}
    for f in glob.glob(CTC + src + '/status_*.json'):
        st.update(json.load(open(f)))
    res = {}
    for pr in args:
        k1, k2 = map(int, pr.split(','))
        rec = st['%d,%d' % (k1, k2)]
        texts = runs_from(src, k1, k2)
        assert len(texts) == rec['runs'], (pr, len(texts), rec['runs'])
        cl, info = classes(k1, k2, texts, rec['dmax'])
        nonex = [x for x in cl if not x['ex']]
        big = max(nonex, key=lambda x: x['leaves'])
        res[pr] = {'dmax': rec['dmax'], **info, 'classes': cl}
        print('%s m1=%d m2=%d c=%d dmax=%d runs=%d cOK-runs=%d classes=%d exempt=%d  S leaves (sum over classes)=%d  '
              'largest class (o=%d,w=%s,x=%d,d=%d) %d leaves (largest run %d)  deltas=%s' % (
                  pr, info['m1'], info['m2'], info['c'], rec['dmax'], info['runs'], info['nok'], len(cl),
                  len(cl) - len(nonex), sum(x['leaves'] for x in nonex), big['o'], big['w'], big['x'], big['d'],
                  big['leaves'], big['maxrun'], sorted(set(x['d'] for x in nonex))), flush=True)
    if jout:
        json.dump(res, open(jout, 'w'))


if __name__ == '__main__':
    main()
