"""CTC run splitting: write the Lean modules of a pair whose runs may be too large for one decide +kernel.
Runs with at most T leaves go into normal groups (as ctc_pairgen.py). A run with more than T leaves is split: its tree
is parsed, every node above T leaves is split into slices of children (consecutive small children with at most T leaves
in total, or one big child, split again), each small slice is a chkKidsC fact proved by decide +kernel (piece modules),
and the nodes are assembled with CtcSplit.lean (assembly module). The trees are read from CTC/prod (not regenerated), or from CTC/$CTC_SRC (CTC3 2026-12-01, e.g. CTC_SRC=hard).
Usage: ctc_splitgen.py OUTDIR T PSIZE PBYTES k1,k2 [k1,k2 ...]"""
import sys, json, glob, os, re
CTC = '/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/CTC/'
_A = list(sys.argv)
sys.argv = ['x']
exec(open(CTC + 'scripts/ctc_pairgen.py').read().rsplit("if __name__ == '__main__':", 1)[0])
exec(open(CTC + 'scripts/ctc_resplit.py').read().split("def main():")[0].split("sys.argv = _A")[1])
sys.argv = _A
LEAFC = re.compile(LEAFRE)
ASM_MAX = 400000      # one assembly module per big run when all assembly text would exceed this many bytes


# ---------- parsing ----------
class Node:
    __slots__ = ('kind', 'i', 'kids', 'leaves', 'text')

    def __init__(self, kind, i, kids, text):
        self.kind, self.i, self.kids, self.text = kind, i, kids, text
        self.leaves = sum(k.leaves for k in kids) if kids is not None else len(LEAFC.findall(text))


def parse_tree(s, pos=0):
    """Parse one CCert term starting at s[pos]; return (Node, end position)."""
    if s.startswith('CCert.node [', pos) or s.startswith('CCert.nodeR ', pos):
        if s.startswith('CCert.node [', pos):
            kind, i, p = 'node', None, pos + len('CCert.node [')
        else:
            m = re.match(r'CCert\.nodeR (\d+) \[', s[pos:])
            kind, i, p = 'nodeR', int(m.group(1)), pos + m.end()
        kids = []
        if s[p] == ']':
            return Node(kind, i, kids, s[pos:p + 1]), p + 1
        while True:
            k, p = parse_tree(s, p)
            kids.append(k)
            if s[p] == ']':
                p += 1
                break
            assert s.startswith(', ', p), s[p:p + 20]
            p += 2
        return Node(kind, i, kids, s[pos:p]), p
    if s.startswith('CCert.x (', pos):
        depth, p = 0, pos + len('CCert.x ')
        while True:
            c = s[p]
            if c == '(':
                depth += 1
            elif c == ')':
                depth -= 1
                if depth == 0:
                    p += 1
                    break
            p += 1
        return Node('leaf', None, None, s[pos:p]), p
    if s.startswith('CCert.dl ', pos):
        m = re.match(r'CCert\.dl( \d+){7}', s[pos:])
        return Node('leaf', None, None, s[pos:pos + m.end()]), pos + m.end()
    raise ValueError('bad term at %d: %s' % (pos, s[pos:pos + 40]))


def parse_run(t):
    m = re.match(r'⟨(\d+), (\d+), (\d+), \[([^\]]*)\], \[([^\]]*)\], ', t)
    o, K, a = int(m.group(1)), int(m.group(2)), int(m.group(3))
    order = [tuple(map(int, x)) for x in re.findall(r'\((\d+), (\d+)\)', m.group(4))]
    nc = [((int(x[0]), int(x[1])), (int(x[2]), int(x[3])))
          for x in re.findall(r'\(\((\d+), (\d+)\), \((\d+), (\d+)\)\)', m.group(5))]
    tree, end = parse_tree(t, m.end())
    assert t[end:] == '⟩', t[end:end + 20]
    return o, K, a, m.group(4), m.group(5), order, nc, tree


# ---------- candidates (mirror of ctcCandsN / ctcCandsR) ----------
def cands_at(P, st, depth, node, ncset):
    s, v = P.order[depth]
    cl = g.cands(P, st, s, depth)
    if node.kind == 'node':
        if (s, v) in ncset and P.L >= 4:
            cl = [l for l in cl if l >= P.L]
        return (s, v), cl
    si, F = P.faces[node.i]
    labs = [lab_of(st, si, u) for u in F]
    L = P.L
    def adj(l):
        return any(m is not None and m < L and (l == (m + 1) % L or m == (l + 1) % L) for m in labs)
    return (s, v), [l for l in cl if l >= L or adj(l)]


def st_text(path, pname):
    return ''.join('((%d, %d), %d) :: ' % (sv[0], sv[1], l) for sv, l in path) + 'initState ' + pname


def lst(xs):
    return '[' + ', '.join(str(x) for x in xs) + ']'


# ---------- splitting ----------
class Splitter:
    def __init__(self, base, T, P, ncset, pname, ncname):
        self.base, self.T, self.P, self.ncset, self.pname, self.ncname = base, T, P, ncset, pname, ncname
        self.pieces = []     # (leaves, text) small slices: def + decide theorem
        self.asm = []        # assembly declarations, in dependency order
        self.count = 0

    def fresh(self, tag):
        self.count += 1
        return '%s_%s%04d' % (self.base, tag, self.count)

    def split(self, node, depth, path):
        """node has more than T leaves; returns the def name of the node, with a theorem name_ok."""
        P = self.P
        st = [((sv), l) for sv, l in reversed(path)] + g.init_state(P)
        sv, cl = cands_at(P, st, depth, node, self.ncset)
        assert len(cl) == len(node.kids), (depth, len(cl), len(node.kids))
        ST = st_text(list(reversed(path)), self.pname)
        slices = []          # (labels, name, is_small)
        cur_l, cur_k, cur_n = [], [], 0
        def flush():
            if cur_k:
                nm = self.fresh('s')
                body = ('def %s : List CCert := [%s]\n\n' % (nm, ', '.join(k.text for k in cur_k)) +
                        'theorem %s_ok : chkKidsC %s %s %d (%s) (%d, %d) %s %s = true := by decide +kernel\n' % (
                            nm, self.pname, self.ncname, depth, ST, sv[0], sv[1], lst(cur_l), nm))
                self.pieces.append((cur_n, body))
                slices.append((list(cur_l), nm))
        for l, k in zip(cl, node.kids):
            if k.leaves > self.T:
                flush()
                cur_l, cur_k, cur_n = [], [], 0
                kname = self.split(k, depth + 1, path + [(sv, l)])
                nm = self.fresh('s')
                self.asm.append('def %s : List CCert := [%s]\n\ntheorem %s_ok : chkKidsC %s %s %d (%s) (%d, %d) [%d] %s = '
                                'true :=\n  ctc_kids_single %d rfl %s_ok\n' % (
                                    nm, kname, nm, self.pname, self.ncname, depth, ST, sv[0], sv[1], l, nm,
                                    depth + 1, kname))
                slices.append(([l], nm))
            else:
                if cur_k and cur_n + k.leaves > self.T:
                    flush()
                    cur_l, cur_k, cur_n = [], [], 0
                cur_l.append(l)
                cur_k.append(k)
                cur_n += k.leaves
        flush()
        # node def and theorem
        name = self.fresh('n')
        def nest(xs):
            return xs[0] if len(xs) == 1 else '%s ++ (%s)' % (xs[0], nest(xs[1:]))
        chs = nest([nm for _, nm in slices])
        lss = nest([lst(ls) for ls, _ in slices])
        def chain(i):
            ls, nm = slices[i]
            if i == len(slices) - 1:
                return '%s_ok' % nm
            return '(ctc_kids_append %s %s %s_ok %s)' % (lst(ls), nm, nm, chain(i + 1))
        if node.kind == 'node':
            head = 'CCert.node (%s)' % chs
            fact = 'ctc_node_split (sv := (%d, %d)) (ls := %s) (ch := %s)\n    (by decide +kernel) %s' % (
                sv[0], sv[1], lss, chs, chain(0))
        else:
            head = 'CCert.nodeR %d (%s)' % (node.i, chs)
            fact = 'ctc_nodeR_split (sv := (%d, %d)) (i := %d) (ls := %s) (ch := %s)\n    (by decide +kernel) %s' % (
                sv[0], sv[1], node.i, lss, chs, chain(0))
        self.asm.append('def %s : CCert := %s\n\ntheorem %s_ok : chkC %s %s %d (%s) %s = true :=\n  %s\n' % (
            name, head, name, self.pname, self.ncname, depth, ST, name, fact))
        return name


HEADS = '''/-
Erdős Problem 64 for cubic planar graphs: the pair (%d,%d)%s (Track CTC, CCert runs with run splitting, generated by
`CTC/scripts/ctc_splitgen.py`).
-/
module

%s

@[expose] public section

namespace Erdos64.Planar.HK.S3.Tree

open SimpleGraph Finset Erdos64.Planar Erdos64.Planar.HK.S3

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
'''
TAIL = '\nend Erdos64.Planar.HK.S3.Tree\n'


def pack(items, psize, pbytes):
    parts, cur, cl, cb = [], [], 0, 0
    for n, t in items:
        if cur and (cl + n > psize or cb + len(t) > pbytes):
            parts.append(cur)
            cur, cl, cb = [], 0, 0
        cur.append((n, t))
        cl += n
        cb += len(t)
    if cur:
        parts.append(cur)
    return parts


def write_split_pair(k1, k2, texts, dmax, outdir, T, psize, pbytes):
    nm = 'ctcZ_%d_%d' % (k1, k2)
    small, big = [], []
    for t in texts:
        n = len(LEAFC.findall(t))
        (small if n <= T else big).append((n, t))
    imp_split = 'public import Erdos64.Planar.HK.S3.CtcSplit'
    mods = []
    # normal groups and parts
    groups, cur, curl = [], [], 0
    for n, t in small:
        if cur and (curl + n > GSIZE or len(cur) >= GRUNS[0]):
            groups.append((cur, curl))
            cur, curl = [], 0
        cur.append(t)
        curl += n
    if cur:
        groups.append((cur, curl))
    gtexts = []
    for gi, (gg, gl) in enumerate(groups, 1):
        gtexts.append((gl, 'set_option maxRecDepth 8000 in\ndef %s_g%03d : List CRun := [\n  %s]\n\n' % (
            nm, gi, ',\n  '.join(gg)) + 'theorem %s_g%03d_ok : (%s_g%03d).all (ctcRunChk %d %d) = true := by decide +kernel\n'
            % (nm, gi, nm, gi, k1, k2)))
    for pi, part in enumerate(pack(gtexts, psize, pbytes), 1):
        mname = 'CtcZ_%d_%d_p%02d' % (k1, k2, pi)
        body = HEADS % (k1, k2, ', part %d' % pi, imp_split) + '\n'.join(t for _, t in part) + TAIL
        open('%s/%s.lean' % (outdir, mname), 'w').write(body)
        mods.append(mname)
    # big runs
    header, pieces, asm, rnames = [], [], [], []
    stats = {'big_runs': len(big), 'pieces': 0, 'piece_leaves': 0, 'split_nodes': 0, 'max_piece': 0}
    for ri, (n, t) in enumerate(big, 1):
        o, K, a, ordtxt, nctxt, order, nc, tree = parse_run(t)
        rb = '%s_r%03d' % (nm, ri)
        header.append('def %s_order : List (ℕ × ℕ) := [%s]\n\ndef %s_nc : List ((ℕ × ℕ) × (ℕ × ℕ)) := [%s]\n\n'
                      'def %s_P : Pair := pairOf (tdxT1 %d %d) (tdxT2 %d %d) %d %d %s_order\n' % (
                          rb, ordtxt, rb, nctxt, rb, k1, o, k2, o, K, a, rb))
        P = em.mkP(k1, k2, OO[o], K, a)
        P.order = order
        sp = Splitter(rb, T, P, set(sv for sv, _ in nc), rb + '_P', rb + '_nc')
        root = sp.split(tree, 0, [])
        assert sum(x[0] for x in sp.pieces) == n, (ri, sum(x[0] for x in sp.pieces), n)
        stats['pieces'] += len(sp.pieces)
        stats['piece_leaves'] += n
        stats['split_nodes'] += sum(1 for d in sp.asm if d.startswith('def %s_n' % rb))
        stats['max_piece'] = max(stats['max_piece'], max(x[0] for x in sp.pieces))
        pieces += [(pn, pt, ri) for pn, pt in sp.pieces]
        runasm = sp.asm + ['def %s : CRun := ⟨%d, %d, %d, %s_order, %s_nc, %s⟩\n\ntheorem %s_ok : ctcRunChk %d %d %s = true := by\n'
                   '  show chkTopC %s_P %s_nc %s = true\n  exact ctc_top_split (by decide +kernel) %s_ok\n' % (
                       rb, o, K, a, rb, rb, root, rb, k1, k2, rb, rb, rb, root, root)]
        asm.append((ri, runasm))
        rnames.append(rb)
    if big:
        hname = 'CtcZ_%d_%d_h' % (k1, k2)
        open('%s/%s.lean' % (outdir, hname), 'w').write(HEADS % (k1, k2, ', run headers', imp_split) +
                                                        '\n'.join(header) + TAIL)
        mods.append(hname)
        qmods = []
        qof = {}           # run index -> set of piece modules holding its pieces
        packed, cur, cl, cb = [], [], 0, 0
        for pn, pt, ri in pieces:
            if cur and (cl + pn > psize or cb + len(pt) > pbytes):
                packed.append(cur)
                cur, cl, cb = [], 0, 0
            cur.append((pn, pt, ri))
            cl += pn
            cb += len(pt)
        if cur:
            packed.append(cur)
        for qi, part in enumerate(packed, 1):
            mname = 'CtcZ_%d_%d_q%02d' % (k1, k2, qi)
            open('%s/%s.lean' % (outdir, mname), 'w').write(
                HEADS % (k1, k2, ', pieces %d' % qi, 'public import Erdos64.Planar.HK.S3.' + hname) +
                '\n'.join(t for _, t, _ in part) + TAIL)
            mods.append(mname)
            qmods.append(mname)
            for _, _, ri in part:
                qof.setdefault(ri, set()).add(mname)
        total_asm = sum(len(d) for _, ra in asm for d in ra)
        stats['asm_bytes'] = total_asm
        if total_asm <= ASM_MAX:
            xname = 'CtcZ_%d_%d_x' % (k1, k2)
            open('%s/%s.lean' % (outdir, xname), 'w').write(
                HEADS % (k1, k2, ', assembly of the split runs',
                         '\n'.join('public import Erdos64.Planar.HK.S3.' + q for q in [hname] + qmods)) +
                '\n'.join(d for _, ra in asm for d in ra) + TAIL)
            mods.append(xname)
            stats['asm_modules'] = 1
        else:
            # pack whole runs into assembly modules of at most ASM_MAX bytes
            packs, cur, cb = [], [], 0
            for ri, ra in asm:
                rb_ = sum(len(d) for d in ra)
                if cur and cb + rb_ > ASM_MAX:
                    packs.append(cur)
                    cur, cb = [], 0
                cur.append((ri, ra))
                cb += rb_
            if cur:
                packs.append(cur)
            for xi, pk in enumerate(packs, 1):
                xname = 'CtcZ_%d_%d_x%02d' % (k1, k2, xi)
                imps = [hname] + sorted(set(q for ri, _ in pk for q in qof.get(ri, ())))
                open('%s/%s.lean' % (outdir, xname), 'w').write(
                    HEADS % (k1, k2, ', assembly of split runs %d to %d' % (pk[0][0], pk[-1][0]),
                             '\n'.join('public import Erdos64.Planar.HK.S3.' + q for q in imps)) +
                    '\n'.join(d for _, ra in pk for d in ra) + TAIL)
                mods.append(xname)
            stats['asm_modules'] = len(packs)
            stats['asm_max_bytes'] = max(sum(len(d) for _, ra in pk for d in ra) for pk in packs)
    # final module
    final_imports = ['public import Erdos64.Planar.HK.S3.%s' % m for m in mods if re.search(r'_p\d+$|_x\d*$', m)]
    if not final_imports:
        final_imports = [imp_split]
    gl = ['%s_g%03d' % (nm, gi) for gi in range(1, len(groups) + 1)]
    parts_list = gl + (['[%s]' % ', '.join(rnames)] if rnames else [])
    body = HEADS % (k1, k2, ' for every face length', '\n'.join(final_imports))
    body += '\ndef %s : List CRun := %s\n\n' % (nm, ' ++ '.join(parts_list))
    body += ('theorem %s_ok : (%s).all (ctcRunChk %d %d) = true := by\n  simp only [%s, List.all_append, List.all_cons, '
             'List.all_nil, %s, Bool.and_self, Bool.and_true, Bool.true_and]\n\n') % (
        nm, nm, k1, k2, nm, ', '.join([x + '_ok' for x in gl + rnames]))
    body += 'theorem %s_covD : ctcCoverD %d %d %d %s = true := by decide +kernel\n\n' % (nm, k1, k2, dmax, nm)
    body += 'theorem %s_covS : ctcCoverS %d %d %d %s = true := by decide +kernel\n\n' % (nm, k1, k2, dmax, nm)
    body += 'theorem %s_dat : ctcPairData %d %d = true := by decide +kernel\n\n' % (nm, k1, k2)
    body += ('/-- **The pair (%d,%d)** for every face length. -/\n'
             'theorem ctc_pairZ_%d_%d (H : HK.HKData G) (Lmin : ℕ) : TdxPairOK H Lmin %d %d :=\n'
             '  ctc_pairOK_of_runs H Lmin %d %d %d %s %s_ok %s_covD %s_covS %s_dat (by decide) (by decide)\n\n') % (
        k1, k2, k1, k2, k1, k2, k1, k2, dmax, nm, nm, nm, nm, nm)
    body += '#print axioms ctc_pairZ_%d_%d\n' % (k1, k2) + TAIL
    fname = 'CtcZ_%d_%d' % (k1, k2)
    open('%s/%s.lean' % (outdir, fname), 'w').write(body)
    mods.append(fname)
    stats['small_runs'] = len(small)
    stats['groups'] = len(groups)
    return mods, stats


def main():
    outdir, T, psize, pbytes = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
    if os.environ.get('CTC_GSIZE'):
        globals()['GSIZE'] = int(os.environ['CTC_GSIZE'])
    if os.environ.get('CTC_GRUNS'):
        GRUNS[0] = int(os.environ['CTC_GRUNS'])
    os.makedirs(outdir, exist_ok=True)
    st = {}
    for f in glob.glob(CTC + SRC + '/status_*.json'):
        st.update(json.load(open(f)))
    rp = outdir + '/split.json'
    res = json.load(open(rp)) if os.path.exists(rp) else {}
    for pr in sys.argv[5:]:
        k1, k2 = map(int, pr.split(','))
        rec = st['%d,%d' % (k1, k2)]
        texts = runs_of(k1, k2)
        assert len(texts) == rec['runs']
        mods, stats = write_split_pair(k1, k2, texts, rec['dmax'], outdir, T, psize, pbytes)
        res[pr] = {'modules': mods, 'leaves': rec['leaves'], 'runs': rec['runs'], 'dmax': rec['dmax'], **stats}
        print(json.dumps({'pair': pr, **res[pr]}), flush=True)
    json.dump(res, open(rp, 'w'), indent=1)


if __name__ == '__main__':
    main()
