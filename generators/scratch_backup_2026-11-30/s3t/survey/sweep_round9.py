"""Round 9 certified-leaf sweep on the six pairs.

Leaves: M2, T3 and L13 (base leaves, Python ports of chkM2, chkT3, chkL13) and the T4 leaf. The T4 leaf
follows the semantics of t4Check (TreeT4.lean) exactly: the labels of the path are (a + i) mod L, the
fold of the witness faces is consistent, the labels of the type vertices are distinct, every vertex is
labelled, every cluster-1 face is matched, and one matched cluster-2 face has a label set different from
every cluster-1 face. A cluster face may serve two internal faces (t4Check allows it).
No T1 and no PAR leaf. A run is closed_base when its tree closes with base leaves only. A run is
closed_T4 when every complete survivor has a T4 witness. Otherwise it is open.
The anchor is restricted to the f-labels of the cluster faces when the path starts on a face. This is
exact: that path label is read from a cluster face cycle, so it is an f-label of that cycle.
"""
import sys, json, collections, time
SURVEY = '/private/tmp/claude-501/-Users-janis-klaise-git-collatz/39a370fc-91a0-42cb-9c28-f0b2dc2d6cbf/scratchpad/s3t/survey'
S3T = '/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/S3T'
sys.path.insert(0, S3T)
sys.path.insert(0, SURVEY)
import probe_par_t1 as pp
import s3t_gen as g

T = pp.T
KEYS = sorted(T)
TYPES = [T[k] for k in KEYS] + [g.mirror(T[k]) for k in KEYS]
OUT = SURVEY + '/sweep_round9.json'
PAIRS = [(1, 1), (1, 21), (11, 3), (21, 21), (6, 12), (21, 30)]
ORIENTS = ['nn', 'nm', 'mn', 'mm']


def collect_base(P, st, depth, stats, out):
    """Collect every complete survivor. Return True when the subtree closes with base leaves only."""
    stats['nodes'] += 1
    if depth >= len(P.order):
        out.append(st)
        return False
    s, v = P.order[depth]
    closed = True
    for lab in g.cands(P, st, s, depth):
        st2 = [((s, v), lab)] + st
        leaf = None
        if g.find_m2(P, st2) is not None:
            leaf = 'm2'
        if leaf is None and g.find_t3(P, st2) is not None:
            leaf = 't3'
        if leaf is None and g.find_l13(P, st2) is not None:
            leaf = 'l13'
        if leaf is not None:
            stats[leaf] += 1
            continue
        if not collect_base(P, st2, depth + 1, stats, out):
            closed = False
    return closed


def _bt(faces, cfg, phi, used_labels, matched, k, n1, c1_sets, cfgset, nverts):
    if k == len(faces):
        if len(phi) != nverts:
            return None
        used = {ci for (_, ci, _) in matched}
        if not all(j in used for j in range(n1)):
            return None
        if any(ci >= n1 and cfgset[ci] not in c1_sets for ci in used):
            return list(matched)
        return None
    F = faces[k]
    l = len(F)
    for ci in range(len(cfg)):
        if len(cfg[ci]) != l:
            continue
        cyc = cfg[ci]
        for r in range(l):
            newphi = {}
            ok = True
            for i, v in enumerate(F):
                x = cyc[(r + i) % l]
                if v in phi:
                    if phi[v] != x:
                        ok = False
                        break
                elif v in newphi:
                    if newphi[v] != x:
                        ok = False
                        break
                else:
                    newphi[v] = x
            if not ok:
                continue
            vals = list(newphi.values())
            if len(set(vals)) != len(vals):
                continue
            if any(x in used_labels for x in vals):
                continue
            phi2 = dict(phi)
            phi2.update(newphi)
            res = _bt(faces, cfg, phi2, used_labels | set(vals), matched + [(k, ci, r)],
                      k + 1, n1, c1_sets, cfgset, nverts)
            if res is not None:
                return res
    return None


def t4_witness(P, st):
    """A T4 witness (type index, anchor, matched faces) for a complete state, or None."""
    L = P.L
    n1, n2 = len(P.faces1), len(P.faces2)
    cfg = []
    for i in range(1, n1 + n2 + 1):
        lab = g.lab_face(P, st, i)
        if any(x is None for x in lab):
            return None
        cfg.append(tuple(lab))
    cfgset = [frozenset(c) for c in cfg]
    c1_sets = set(cfgset[:n1])
    f_labels_used = sorted({x for c in cfg for x in c if x < L})
    cfg_label_set = set(x for c in cfg for x in c)
    for ti, Ty in enumerate(TYPES):
        m = len(Ty['path'])
        if m > L or m == 0:
            continue
        faces = Ty['faces']
        if len(faces) < n1 + 1:
            continue
        path0_on_face = any(Ty['path'][0] in F for F in faces)
        anchors = f_labels_used if path0_on_face else range(L)
        for a in anchors:
            phi0 = {Ty['path'][i]: (a + i) % L for i in range(m)}
            if len(set(phi0.values())) != m:
                continue
            if any(((a + i) % L) not in cfg_label_set for i in range(m)):
                continue
            res = _bt(faces, cfg, phi0, set(phi0.values()), [], 0, n1, c1_sets, cfgset, Ty['n'])
            if res is not None:
                return (ti, a, res)
    return None


def probe_run(k1, k2, o1, o2, K, a):
    t1o = g.mirror(T[k1]) if o1 == 'm' else T[k1]
    t2o = g.mirror(T[k2]) if o2 == 'm' else T[k2]
    P = g.LPair(t1o, t2o, K, a)
    st = g.init_state(P)
    stats = collections.Counter()
    survivors = []
    if collect_base(P, st, 0, stats, survivors):
        return 'closed_base', None
    wits = []
    unrefuted = None
    for s in survivors:
        w = t4_witness(P, s)
        if w is None:
            if unrefuted is None:
                unrefuted = s
        else:
            wits.append({'K': K, 'a': a, 'state': [[list(e[0]), e[1]] for e in s],
                         'type_index': w[0], 'anchor': w[1],
                         'img': [[ci, r] for (k, ci, r) in sorted(w[2], key=lambda z: z[0])]})
    if unrefuted is None:
        return 'closed_T4', {'survivors': len(survivors), 'witnesses': wits}
    return 'open', {'K': K, 'a': a, 'survivors': len(survivors), 'refuted': len(wits),
                    'example_state': [[list(e[0]), e[1]] for e in unrefuted]}


def sweep_pair(k1, k2, o1, o2):
    n1, m1 = T[k1]['n'], len(T[k1]['path'])
    n2, m2 = T[k2]['n'], len(T[k2]['path'])
    lo, hi = max(m1, m2), 3 * (n1 + n2)
    res = collections.Counter()
    open_runs, witnesses = [], []
    for K in range(lo, hi + 1):
        alist = sorted({x % K for x in range(-(m2 - 1), m1)})
        for a in alist:
            status, info = probe_run(k1, k2, o1, o2, K, a)
            res['runs'] += 1
            res[status] += 1
            if status == 'closed_T4':
                res['survivors_T4'] += info['survivors']
                witnesses.extend(info['witnesses'])
            elif status == 'open':
                res['survivors_open'] += info['survivors']
                info['K'], info['a'] = K, a
                open_runs.append(info)
    return dict(res), open_runs, witnesses


if __name__ == '__main__':
    out = {}
    for (k1, k2) in PAIRS:
        for oo in ORIENTS:
            key = '%d,%d,%s' % (k1, k2, oo)
            t0 = time.time()
            counts, open_runs, witnesses = sweep_pair(k1, k2, oo[0], oo[1])
            out[key] = {'pair': [k1, k2, oo], 'counts': counts, 'open_runs': open_runs,
                        'witnesses': witnesses, 'secs': round(time.time() - t0, 1)}
            print(key, counts, 'secs', out[key]['secs'], flush=True)
            json.dump(out, open(OUT, 'w'), default=str)
    print('DONE', flush=True)
