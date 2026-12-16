"""Track S3T generator: decision trees with M2 leaves, in the exact semantics of TreeCore.lean.

For one pair of oriented types, one face length L and one placement a, the search branches on each
non-path vertex (cluster 1 first, then cluster 2, in BFS order). The candidate labels and the
leaf witnesses follow TreeCore.lean: `cands` (canonical order, newest state entry first), `edgeAt`
(positions p and (p+1) mod n) and `chkM2` (three pairwise distinct faces, one edge). A node that
no M2 leaf refutes is expanded. A node with no candidate refuted at the end is a survivor.

Usage: s3t_gen.py K1 O1 K2 O2 L [A ...]   (O = n or m, A = placements; default all placements)
Output: JSON statistics on stdout; with --lean FILE, a Lean certificate file for the placements.
"""
import sys, json, time, collections, itertools
sys.path.insert(0, '/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/S3T')
from s3t_types import read_types, mirror
from s3t_search import bfs_order


class LPair:
    def __init__(self, t1, t2, L, a):
        self.L = L
        self.a = a
        self.n1, self.n2 = t1['n'], t2['n']
        self.faces1 = [list(F) for F in t1['faces']]
        self.faces2 = [list(F) for F in t2['faces']]
        self.path1 = list(t1['path'])
        self.path2 = list(t2['path'])
        self.faces = [(0, list(range(L)))] + [(1, F) for F in self.faces1] + [(2, F) for F in self.faces2]
        self.order = [(1, v) for v in bfs_order(t1)] + [(2, v) for v in bfs_order(t2)]


def init_state(P):
    """State list in the order of TreeCore.initState: path1 entries first, then path2 entries.
    Lean's cons puts the newest decision first, and the initial entries stay in this order."""
    st = []
    for i, v in enumerate(P.path1):
        st.append(((1, v), i))
    for i, v in enumerate(P.path2):
        st.append(((2, v), (P.a + i) % P.L))
    return st


def lab_of_vert(st, s, v):
    if s == 0:
        return v
    for key, lab in st:
        if key == (s, v):
            return lab
    return None


def lab_face(P, st, i):
    s, cyc = P.faces[i]
    return [lab_of_vert(st, s, v) for v in cyc]


def edge_at_L(l, p):
    n = len(l)
    if p >= n:
        return None
    a, b = l[p], l[(p + 1) % n]
    if a is None or b is None:
        return None
    return (a, b)


def distinct(P, i, j):
    """distinctChk of TreeCore.lean."""
    if i == j:
        return False
    si, Fi = P.faces[i]
    sj, Fj = P.faces[j]
    return (i == 0 and sj != 0) or (j == 0 and si != 0) or (si != 0 and si == sj) or \
        (len(Fi) != len(Fj))


def find_m2(P, st):
    """A witness (i, p, j, q, k, r) for chkM2, or None."""
    groups = collections.defaultdict(list)
    for i in range(len(P.faces)):
        l = lab_face(P, st, i)
        for p in range(len(l)):
            e = edge_at_L(l, p)
            if e is not None:
                groups[frozenset(e)].append((i, p))
    for key in sorted(groups, key=lambda k: sorted(k)):
        lst = groups[key]
        if len(lst) < 3:
            continue
        for (i, p), (j, q), (k, r) in itertools.combinations(lst, 3):
            if distinct(P, i, j) and distinct(P, i, k) and distinct(P, j, k):
                return (i, p, j, q, k, r)
    return None


def cands(P, st, s, depth):
    """cands of TreeCore.lean, in the same order."""
    used = {lab for key, lab in st if key[0] == s}
    out = [j for j in range(P.L) if j not in used]
    for key, lab in st:
        if key[0] != s and lab >= P.L and lab not in used:
            out.append(lab)
    out.append(P.L + depth)
    return out


def gen(P, st, depth, stats):
    """Returns ('node', children) or None (survivor). Children: ('m2', witness) or ('node', ...)."""
    stats['nodes'] += 1
    if depth >= len(P.order):
        return None
    s, v = P.order[depth]
    kids = []
    for lab in cands(P, st, s, depth):
        st2 = [((s, v), lab)] + st
        w = find_m2(P, st2)
        if w is not None:
            kids.append(('m2', w))
            stats['m2'] += 1
        else:
            sub = gen(P, st2, depth + 1, stats)
            if sub is None:
                stats['survivor'] += 1
                return None
            kids.append(sub)
    return ('node', kids)


TOOLS = {'M2'}


def run_one(k1, o1, k2, o2, L, a, T):
    t1 = mirror(T[k1]) if o1 == 'm' else T[k1]
    t2 = mirror(T[k2]) if o2 == 'm' else T[k2]
    P = LPair(t1, t2, L, a)
    st = init_state(P)
    stats = collections.Counter({'nodes': 0, 'm2': 0, 'survivor': 0})
    t0 = time.time()
    if TOOLS == {'M2'}:
        tree = gen(P, st, 0, stats)
    else:
        tree = gen2(P, st, 0, stats, TOOLS)
    stats['time'] = round(time.time() - t0, 4)
    return P, tree, stats



def find_t3(P, st):
    """A witness (x, y1, i1, p1, y2, i2, p2, y3, i3, p3, y4, i4, p4) for a vertex x with four
    distinct union neighbours y1..y4, each read on a union edge at the positions (ik, pk) of
    TreeCore.lean (edgeHas)."""
    nb = collections.defaultdict(list)     # x -> list of (y, (i, p))
    for i in range(len(P.faces)):
        l = lab_face(P, st, i)
        for p in range(len(l)):
            e = edge_at_L(l, p)
            if e is None:
                continue
            a, b = e
            if a == b:
                continue
            nb[a].append((b, (i, p)))
            nb[b].append((a, (i, p)))
    for x in sorted(nb):
        seen = {}
        for y, pos in nb[x]:
            if y not in seen:
                seen[y] = pos
        if len(seen) >= 4:
            items = list(seen.items())[:4]
            out = [x]
            for y, (i, p) in items:
                out += [y, i, p]
            return tuple(out)
    return None


def find_l13(P, st):
    """A witness (i, px, py, j, qx, qy) for Lemma 1.3: two distinct faces containing labels x
    and y at positions, not consecutive in both faces."""
    nf = len(P.faces)
    labs = [lab_face(P, st, i) for i in range(nf)]
    for i in range(nf):
        for j in range(i + 1, nf):
            if not distinct(P, i, j):
                continue
            pos_i = {lab: p for p, lab in enumerate(labs[i]) if lab is not None}
            pos_j = {lab: p for p, lab in enumerate(labs[j]) if lab is not None}
            common = sorted(set(pos_i) & set(pos_j))
            for x, y in itertools.combinations(common, 2):
                ni, nj = len(labs[i]), len(labs[j])
                def adj(p, q, n):
                    return q == (p + 1) % n or p == (q + 1) % n
                if not (adj(pos_i[x], pos_i[y], ni) and adj(pos_j[x], pos_j[y], nj)):
                    return (i, pos_i[x], pos_i[y], j, pos_j[x], pos_j[y])
    return None


def gen2(P, st, depth, stats, tools):
    """Like gen, with a tool set. Leaves are ('m2', w) or ('t3', w) or ('l13', w)."""
    stats['nodes'] += 1
    if depth >= len(P.order):
        return None
    s, v = P.order[depth]
    kids = []
    for lab in cands(P, st, s, depth):
        st2 = [((s, v), lab)] + st
        leaf = None
        if 'M2' in tools:
            w = find_m2(P, st2)
            if w is not None:
                leaf = ('m2', w)
        if leaf is None and 'T3' in tools:
            w = find_t3(P, st2)
            if w is not None:
                leaf = ('t3', w)
        if leaf is None and 'L13' in tools:
            w = find_l13(P, st2)
            if w is not None:
                leaf = ('l13', w)
        if leaf is not None:
            kids.append(leaf)
            stats[leaf[0]] += 1
        else:
            sub = gen2(P, st2, depth + 1, stats, tools)
            if sub is None:
                stats['survivor'] += 1
                return None
            kids.append(sub)
            stats['identified' if lab < P.L or lab < P.L + depth else 'fresh'] += 1
    return ('node', kids)

def cert_text(c):
    if c[0] == 'm2':
        i, p, j, q, k, r = c[1]
        return 'Cert.m2 %d %d %d %d %d %d' % (i, p, j, q, k, r)
    if c[0] == 't3':
        return 'Cert.t3 ' + ' '.join(str(v) for v in c[1])
    if c[0] == 'l13':
        return 'Cert.l13 ' + ' '.join(str(v) for v in c[1])
    return 'Cert.node [' + ', '.join(cert_text(x) for x in c[1]) + ']'


# ---- Round 9: T4 leaves for the TCert trees (TreeT4Cert.lean). Appended. The functions above are unchanged.

def t4_types9():
    """The 72 oriented types in the order of orientedTypes: the types by key, then their mirrors."""
    T = read_types()
    keys = sorted(T)
    return [T[k] for k in keys] + [mirror(T[k]) for k in keys]


def _t4_bt9(faces, cfg, phi, used_labels, matched, k, n1, c1_sets, cfgset, nverts):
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
            res = _t4_bt9(faces, cfg, phi2, used_labels | set(vals), matched + [(k, ci, r)],
                          k + 1, n1, c1_sets, cfgset, nverts)
            if res is not None:
                return res
    return None


def t4_witness9(P, st, types=None):
    """A T4 witness (type index, anchor, matched faces) with the semantics of t4Check (TreeT4.lean),
    or None. The anchor is restricted to the f-labels of the cluster faces when the path starts on a face.
    That restriction is exact, because the path label is then read from a cluster face cycle."""
    if types is None:
        types = t4_types9()
    L = P.L
    n1, n2 = len(P.faces1), len(P.faces2)
    cfg = []
    for i in range(1, n1 + n2 + 1):
        lab = lab_face(P, st, i)
        if any(x is None for x in lab):
            return None
        cfg.append(tuple(lab))
    cfgset = [frozenset(c) for c in cfg]
    c1_sets = set(cfgset[:n1])
    f_labels_used = sorted({x for c in cfg for x in c if x < L})
    cfg_label_set = set(x for c in cfg for x in c)
    for ti, Ty in enumerate(types):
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
            res = _t4_bt9(faces, cfg, phi0, set(phi0.values()), [], 0, n1, c1_sets, cfgset, Ty['n'])
            if res is not None:
                return (ti, a, res)
    return None


def gen_tcert9(P, st, depth, stats, types=None):
    """A TCert tree of base leaves (M2, T3, L13) and t4 leaves for the subtree at (st, depth), or None.
    A complete child that no base leaf closes is a t4 leaf, when a T4 witness exists."""
    if types is None:
        types = t4_types9()
    s, v = P.order[depth]
    kids = []
    for lab in cands(P, st, s, depth):
        st2 = [((s, v), lab)] + st
        leaf = None
        w = find_m2(P, st2)
        if w is not None:
            leaf = ('m2', w)
        if leaf is None:
            w = find_t3(P, st2)
            if w is not None:
                leaf = ('t3', w)
        if leaf is None:
            w = find_l13(P, st2)
            if w is not None:
                leaf = ('l13', w)
        if leaf is None and depth + 1 == len(P.order):
            w = t4_witness9(P, st2, types)
            if w is None:
                return None
            leaf = ('t4', w)
        if leaf is not None:
            kids.append(leaf)
            stats[leaf[0]] += 1
        else:
            sub = gen_tcert9(P, st2, depth + 1, stats, types)
            if sub is None:
                return None
            kids.append(sub)
    return ('node', kids)


def tcert_text9(c):
    """Lean text of a TCert tree (TreeT4Cert.lean)."""
    if c[0] == 'm2':
        return 'TCert.leaf (Cert.m2 %d %d %d %d %d %d)' % tuple(c[1])
    if c[0] == 't3':
        return 'TCert.leaf (Cert.t3 ' + ' '.join(str(x) for x in c[1]) + ')'
    if c[0] == 'l13':
        return 'TCert.leaf (Cert.l13 ' + ' '.join(str(x) for x in c[1]) + ')'
    if c[0] == 't4':
        ti, a, matched = c[1]
        img = ', '.join('(%d, %d)' % (ci, r) for (k, ci, r) in sorted(matched, key=lambda z: z[0]))
        return 'TCert.t4 { t := %d, a := %d, img := [%s] }' % (ti, a, img)
    return 'TCert.node [' + ', '.join(tcert_text9(x) for x in c[1]) + ']'


def t4tree_run9(k1, o1, k2, o2, L, a):
    """The TCert tree of one run, or None when some complete survivor has no T4 witness."""
    T = read_types()
    types = t4_types9()
    t1 = mirror(T[k1]) if o1 == 'm' else T[k1]
    t2 = mirror(T[k2]) if o2 == 'm' else T[k2]
    P = LPair(t1, t2, L, a)
    st = init_state(P)
    stats = collections.Counter()
    return gen_tcert9(P, st, 0, stats, types), stats


if __name__ == '__main__':
    T = read_types()
    args = sys.argv[1:]
    if args and args[0] == '--t4tree':
        # Round 9: print the TCert text of one run, or 'open'. Usage: --t4tree k1 o1 k2 o2 L a
        tree, _stats = t4tree_run9(int(args[1]), args[2], int(args[3]), args[4], int(args[5]), int(args[6]))
        print('open' if tree is None else tcert_text9(tree))
        raise SystemExit(0)
    if args and args[0] == '--all':
        L = int(args[1])
        closed = []
        t0 = time.time()
        for k1 in sorted(T):
            for k2 in sorted(T):
                for o1 in 'nm':
                    for o2 in 'nm':
                        t1 = mirror(T[k1]) if o1 == 'm' else T[k1]
                        m1 = len(T[k1]['path'])
                        m2 = len(T[k2]['path'])
                        alist = sorted({a % L for a in range(-(m2 - 1), m1)})
                        ok = True
                        tot = collections.Counter()
                        for a in alist:
                            P, tree, st = run_one(k1, o1, k2, o2, L, a, T)
                            tot.update(st)
                            if tree is None:
                                ok = False
                                break
                        if ok:
                            closed.append((k1, o1, k2, o2))
        print(json.dumps({'L': L, 'closed_oriented_groups': len(closed),
                          'groups_total': 36 * 36 * 4, 'elapsed': round(time.time() - t0, 1)}))
        json.dump(closed, open('/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/S3T/m2_closed_L%d.json' % L, 'w'))
    elif args and args[0] != '--lean':
        k1, o1, k2, o2, L = int(args[0]), args[1], int(args[2]), args[3], int(args[4])
        m2 = None
        alist = [int(x) for x in args[5:]] if len(args) > 5 else None
        if alist is None:
            m1 = len(T[k1]['path']); m2 = len(T[k2]['path'])
            alist = sorted({a % L for a in range(-(m2 - 1), m1)})
        for a in alist:
            P, tree, st = run_one(k1, o1, k2, o2, L, a, T)
            print(json.dumps({'a': a, 'stats': st, 'closed': tree is not None}))


def lean_list(xs):
    return '[' + ', '.join(str(x) for x in xs) + ']'


def lean_list_list(xss):
    return '[' + ', '.join(lean_list(x) for x in xss) + ']'


def lean_pair_file(k1, o1, k2, o2, L, alist, T, modname, namestem, doc):
    """Writes a Lean module with the pair data, one certificate per placement, and a decide check."""
    t1 = mirror(T[k1]) if o1 == 'm' else T[k1]
    t2 = mirror(T[k2]) if o2 == 'm' else T[k2]
    base = LPair(t1, t2, L, 0)
    order = ', '.join('(%d, %d)' % sv for sv in base.order)
    lines = []
    lines.append('/-')
    lines.append('Erdős Problem 64 for cubic planar graphs: a generated certificate (Track S3T).')
    lines.append('')
    lines.append(doc)
    lines.append('')
    lines.append('Generated by fullproof/lean/S3T/s3t_gen.py. Do not edit by hand.')
    lines.append('-/')
    lines.append('module')
    lines.append('')
    lines.append('public import Erdos64.Planar.HK.S3.TreeSound')
    lines.append('')
    lines.append('@[expose] public section')
    lines.append('')
    lines.append('namespace Erdos64.Planar.HK.S3.Tree.Cert.%s' % namestem)
    lines.append('')
    lines.append('open Erdos64.Planar.HK.S3.Tree')
    lines.append('open Erdos64.Planar.HK.S3 (hk%02d hk%02d)' % (k1, k2))
    lines.append('')
    def_name1 = ('hk%02d' % k1) if o1 == 'n' else ('(hk%02d).mirror' % k1)
    def_name2 = ('hk%02d' % k2) if o2 == 'n' else ('(hk%02d).mirror' % k2)
    lines.append('/-- The decisions of the pair, in the order of the tree. -/')
    lines.append('def order : List (ℕ × ℕ) := [%s]' % order)
    lines.append('')
    lines.append('/-- The pair data at placement `a`: cluster 1 has the type %s, cluster 2 the type %s. -/'
                 % (def_name1, def_name2))
    lines.append('def pairAt (a : ℕ) : Pair := pairOf %s %s %d a order' % (def_name1, def_name2, L))
    lines.append('')
    certs = []
    for a in alist:
        P, tree, st = run_one(k1, o1, k2, o2, L, a, T)
        if tree is None:
            raise SystemExit('placement %d is not closed by M2 alone' % a)
        txt = cert_text(tree)
        lines.append('/-- Certificate at placement `a = %d`. -/' % a)
        lines.append('def cert%d : Cert := %s' % (a, txt))
        lines.append('')
        certs.append(a)
    lines.append('/-- The check of each placement, by the kernel (`decide`). -/')
    for a in certs:
        lines.append('theorem check%d : chkTop (pairAt %d) cert%d = true := by decide' % (a, a, a))
    lines.append('')
    lines.append('end Erdos64.Planar.HK.S3.Tree.Cert.%s' % namestem)
    lines.append('')
    lines.append('end')
    return '\n'.join(lines) + '\n'


if __name__ == '__main__' and len(sys.argv) > 1 and sys.argv[1] == '--lean':
    T = read_types()
    if len(sys.argv) > 9:
        TOOLS = set(sys.argv[9].split(','))
    k1, o1, k2, o2, L = int(sys.argv[2]), sys.argv[3], int(sys.argv[4]), sys.argv[5], int(sys.argv[6])
    namestem = sys.argv[7]
    out = sys.argv[8]
    m1 = len(T[k1]['path']); m2 = len(T[k2]['path'])
    alist = sorted({a % L for a in range(-(m2 - 1), m1)})
    doc = ('Pair: key %d (%s) with orientation %s against key %d (%s) with orientation %s, face length %d.'
           ' Placements: %s.') % (k1, T[k1]['name'], o1, k2, T[k2]['name'], o2, L, alist)
    open(out, 'w', encoding='utf-8').write(lean_pair_file(k1, o1, k2, o2, L, alist, T, '', namestem, doc))
    print('wrote', out, 'placements', alist)


def write_final(name, k1, o1, k2, o2, L, alist, out_path):
    """Writes the final theorem file for one pair. The theorem assumes that the placement is one
    of the P-overlapping placements `alist`. Each of these has its own certificate."""
    def tname(k, o):
        return ('hk%02d' % k) if o == 'n' else ('(hk%02d).mirror' % k)
    t1, t2 = tname(k1, o1), tname(k2, o2)
    opens = ', '.join('hk%02d' % k for k in sorted({k1, k2}))
    lines = []
    lines.append('/-')
    lines.append('Erdős Problem 64 for cubic planar graphs: the tree certificate for keys %d (%s) and %d (%s)'
                 % (k1, o1, k2, o2))
    lines.append('on a face of length %d (Track S3T).' % L)
    lines.append('-/')
    lines.append('module')
    lines.append('')
    lines.append('public import Erdos64.Planar.HK.S3.TreeReal')
    lines.append('public import Erdos64.Planar.HK.S3.Cert.Pair%s' % name)
    lines.append('')
    lines.append('/-!')
    lines.append('# No overlapping pair of these clusters for this placement set')
    lines.append('')
    lines.append('Let `c1` have type `%s` and `c2` have type `%s` on a face `f` of length %d. ' % (t1, t2, L))
    lines.append('If the placement `a` of `c2` is one of %s, then `False`. The proof is the' % alist)
    lines.append('certificate of `Cert.Pair%s`, checked by the kernel, and `chkTop_sound`.' % name)
    lines.append('-/')
    lines.append('')
    lines.append('@[expose] public section')
    lines.append('')
    lines.append('namespace Erdos64.Planar.HK.S3.Tree')
    lines.append('')
    lines.append('open SimpleGraph Finset Erdos64.Planar Erdos64.Planar.HK.S3')
    lines.append('')
    lines.append('theorem no_pair_%s {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}' % name)
    lines.append('    [DecidableRel G.Adj] (H : HK.HKData G) {f : H.ρ.Face} (c1 c2 : Cluster H f)')
    lines.append('    (h1 : c1.T = %s) (h2 : c2.T = %s) (hL : H.ρ.faceLen f = %d) (a : ℕ) (ha : a < %d)'
                 % (t1, t2, L, L))
    lines.append('    (hov : a ∈ %s)' % alist)
    lines.append('    (hd : c2.d₀ = H.ρ.fdart c1.d₀ a) : False := by')
    lines.append('  have hm1 : c1.T.path.length ≤ %d := by rw [h1]; decide' % L)
    lines.append('  have hm2 : c2.T.path.length ≤ %d := by rw [h2]; decide' % L)
    lines.append('  interval_cases a')
    for a in range(L):
        if a in alist:
            lines.append('  · exact chkTop_sound (realOf H c1 c2 %d %d Cert.Pair%s.order hL hd hm1 hm2 (by norm_num))'
                         % (L, a, name))
            lines.append('      Cert.Pair%s.cert%d (by rw [h1, h2]; exact Cert.Pair%s.check%d)' % (name, a, name, a))
        else:
            lines.append('  · exact absurd hov (by decide)')
    lines.append('')
    lines.append('end Erdos64.Planar.HK.S3.Tree')
    lines.append('')
    open(out_path, 'w', encoding='utf-8').write('\n'.join(lines))
    return out_path


def write_max_root(k1, o1, k2, o2, L, a, ms, e, namestem, out_path, doc):
    """Writes a certificate module for the root maximality check of one placement, and the matching
    final theorem file (`no_pair_<namestem>`), which needs the hypothesis `c1 ∈ PiF`."""
    T = read_types()
    t1 = mirror(T[k1]) if o1 == 'm' else T[k1]
    t2 = mirror(T[k2]) if o2 == 'm' else T[k2]
    base = LPair(t1, t2, L, a)
    order = ', '.join('(%d, %d)' % sv for sv in base.order)
    def tname(k, o):
        return ('hk%02d' % k) if o == 'n' else ('(hk%02d).mirror' % k)
    lines = ['/-', 'Erdős Problem 64 for cubic planar graphs: a generated maximality certificate (Track S3T).',
             '', doc, '', 'Generated by fullproof/lean/S3T/s3t_gen.py. Do not edit by hand.', '-/',
             'module', '', 'public import Erdos64.Planar.HK.S3.TreeReal', '',
             '@[expose] public section', '',
             'namespace Erdos64.Planar.HK.S3.Tree.Cert.%s' % namestem, '',
             'open Erdos64.Planar.HK.S3.Tree',
             'open Erdos64.Planar.HK.S3 (hk%02d hk%02d)' % (k1, k2), '',
             'def order : List (ℕ × ℕ) := [%s]' % order, '',
             'def pairAt (a : ℕ) : Pair := pairOf %s %s %d a order' % (tname(k1, o1), tname(k2, o2), L), '',
             'def maxCert : List (ℕ × ℕ × ℕ × ℕ) := [%s]' % ', '.join('(%d, %d, %d, %d)' % t for t in ms), '',
             'def eCert : ℕ := %d' % e, '',
             'theorem checkMax : chkMaxRoot (pairAt %d) (initState (pairAt %d)) maxCert eCert = true := by decide'
             % (a, a), '',
             'end Erdos64.Planar.HK.S3.Tree.Cert.%s' % namestem, '', 'end', '']
    open(out_path, 'w', encoding='utf-8').write('\n'.join(lines))
    return out_path
