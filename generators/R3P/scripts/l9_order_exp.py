"""R3P (12-11): does a different static pair order give smaller certificates? For sampled production models, generate
the certificate (l9_cert.gen, L11 + T6) with the production order and with other orders of the same UNC pairs.
  l9_order_exp.py MODELS.json N SEED TLIM
Orders: A = production (S17B priority: forced, cyclic distance, size product); B = fail-first (forced, number of
chord options, distance); C = B with size product before distance; D = number of options only (ties: production)."""
import sys, os, json, random, signal
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import l9_cert as CE
import l9_mirror as X

K = 17


class TO(Exception):
    pass


def _alarm(sig, frm):
    raise TO()


def cert_nodes(d, order, tlim):
    d2 = dict(d)
    d2['order'] = [list(p) for p in order]
    m = X.M(d2)
    pre, why = X.lmPrep(m)
    if pre is None:
        return 'prep'
    signal.signal(signal.SIGALRM, _alarm)
    signal.alarm(tlim)
    try:
        c = CE.gen(m, pre, pre['st'], 0)
    except TO:
        return 'timeout'
    finally:
        signal.alarm(0)
    if c is None:
        return 'none'
    return CE.count(CE.tuple_of(c))


def main():
    ms = json.load(open(sys.argv[1]))
    n, seed, tlim = int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
    rnd = random.Random(seed)
    ids = rnd.sample(range(len(ms)), n)
    tot = {}
    for mid in ids:
        d = ms[mid]['d']
        m = X.M(d)
        pre, why = X.lmPrep(m)
        A = [tuple(p) for p in d['order']]
        rank = {p: k for k, p in enumerate(A)}
        fset = set(tuple(p) for p in d['forced_chords'])
        nopt = {p: len(X.chordsOf(pre, p[0], p[1])) for p in A}
        pos = [None if q is None else q for q in d['fpos_face']]

        def dist(p):
            a, b = pos[p[0]], pos[p[1]]
            if a is None or b is None:
                return 9
            return min((a - b) % K, (b - a) % K)
        size = [len(f) for f in d['faces']]
        orders = {
            'A': A,
            'B': sorted(A, key=lambda p: (p not in fset, nopt[p], dist(p), rank[p])),
            'C': sorted(A, key=lambda p: (p not in fset, nopt[p], size[p[0]] * size[p[1]], rank[p])),
            'D': sorted(A, key=lambda p: (p not in fset, nopt[p], rank[p])),
        }
        row = {k: cert_nodes(d, o, tlim) for k, o in orders.items()}
        print(mid, row, flush=True)
        for k, v in row.items():
            if isinstance(v, int):
                tot.setdefault(k, [0, 0])
                tot[k][0] += v
                tot[k][1] += 1
    print('TOTAL', tot, flush=True)


if __name__ == '__main__':
    main()
