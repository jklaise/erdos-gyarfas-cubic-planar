"""RP27 gap-walk leaves (Plan A, design of 12-10 23:3x): for every OPEN state of a class-run pickle (rp27_cgen.py), a
gap-walk certificate (v0, v1, i0, p0, rest) and a check that mirrors the Lean Boolean `RP27.gwChk` exactly.
The walk v0, v1, ..., vm: v0 and vm are f-labels (< L), not equal and not consecutive on f; edge t (v_t, v_t+1) is read
on the pair face i_t at position p_t; at each interior vertex v_t: parDist(i_t-1, i_t, k_t), face i_t complete without
the label v_t-1, face i_t-1 complete without the label v_t+1; face 0 has no label v1. Soundness: the faces across the
edges from the faces i_t are one face Y (three faces at a cubic vertex), Y != f, and Y has v0 and vm (Lemma 1.3).
Usage: rp27_gw.py RUNS.pkl K1 K2 N OUT.pkl"""
import sys, os, json, pickle
R3G = '/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/R3P/scripts/r3p_gen.py'
_ARGV_GW = list(sys.argv)
sys.argv = ['x']
exec(open(R3G).read().rsplit("if __name__ == '__main__':", 1)[0])
sys.argv = _ARGV_GW


def lab_of_vert(st, s, v):
    if s == 0:
        return v
    for key, lab in st:
        if key == (s, v):
            return lab
    return None


def face_entry(P, i):
    return P.faces[i] if 0 <= i < len(P.faces) else None


def lab_face(st, fc):
    s, cyc = fc
    return [lab_of_vert(st, s, v) for v in cyc]


def edge_at(P, st, i, p):
    fc = face_entry(P, i)
    if fc is None:
        return None
    l = lab_face(st, fc)
    n = len(l)
    if p >= n:
        return None
    q = (p + 1) % n
    if l[p] is None or l[q] is None:
        return None
    return (l[p], l[q])


def edge_has(P, st, x, y, i, p):
    e = edge_at(P, st, i, p)
    return e is not None and (e == (x, y) or e == (y, x))


def distinct_chk(P, i, j):
    fi, fj = face_entry(P, i), face_entry(P, j)
    if fi is None or fj is None:
        return False
    (si, Fi), (sj, Fj) = fi, fj
    return i != j and ((i == 0 and sj != 0) or (j == 0 and si != 0) or (si != 0 and si == sj) or len(Fi) != len(Fj))


def dl_dist(P, st, i, j, k):
    if i == 0 or j == 0:
        return False
    fi, fj = face_entry(P, i), face_entry(P, j)
    if fi is None or fj is None:
        return False
    lj = lab_face(st, fj)
    if not all(o is not None for o in lj):
        return False
    li = lab_face(st, fi)
    if k >= len(li) or li[k] is None:
        return False
    return li[k] not in lj


def par_dist(P, st, i, j, k):
    return distinct_chk(P, i, j) or dl_dist(P, st, i, j, k) or dl_dist(P, st, j, i, k)


def no_lab(P, st, j, z):
    fj = face_entry(P, j)
    if fj is None:
        return False
    l = lab_face(st, fj)
    return all(o is not None for o in l) and z not in l


def pos_adj(n, p, q):
    return q == (p + 1) % n or p == (q + 1) % n


def gw_go(P, st, v0, w, u, i, rest):
    if not rest:
        return v0 < P.L and u < P.L and v0 != u and not pos_adj(P.L, v0, u)
    v, j, p, k = rest[0]
    return (edge_has(P, st, u, v, j, p) and par_dist(P, st, i, j, k) and no_lab(P, st, j, w)
            and no_lab(P, st, i, v) and gw_go(P, st, v0, u, v, j, rest[1:]))


def gw_chk(P, st, v0, v1, i0, p0, rest):
    return edge_has(P, st, v0, v1, i0, p0) and no_lab(P, st, 0, v1) and gw_go(P, st, v0, v0, v1, i0, rest)


def find_walk(P, st, maxlen=12):
    occ = {}
    for i, fc in enumerate(P.faces):
        l = lab_face(st, fc)
        n = len(l)
        for p in range(n):
            x, y = l[p], l[(p + 1) % n]
            if x is None or y is None:
                continue
            occ.setdefault(frozenset((x, y)), []).append((i, p))
    nbrs = {}
    for e in occ:
        x, y = tuple(e)
        nbrs.setdefault(x, set()).add(y)
        nbrs.setdefault(y, set()).add(x)

    def dfs(v0, w, u, i, seen, rest):
        if len(rest) > maxlen:
            return None
        for v in sorted(nbrs.get(u, ())):
            if v == w or v in seen:
                continue
            for (j, p) in occ[frozenset((u, v))]:
                if not (no_lab(P, st, j, w) and no_lab(P, st, i, v)):
                    continue
                k = next((k for k in range(130) if par_dist(P, st, i, j, k)), None)
                if k is None:
                    continue
                step = (v, j, p, k)
                if v < P.L:
                    if v0 != v and not pos_adj(P.L, v0, v):
                        return rest + [step]
                    continue
                r = dfs(v0, u, v, j, seen | {v}, rest + [step])
                if r is not None:
                    return r
        return None

    best = None
    for v0 in range(P.L):
        for v1 in sorted(nbrs.get(v0, ())):
            if v1 < P.L or not no_lab(P, st, 0, v1):
                continue
            for (i0, p0) in occ[frozenset((v0, v1))]:
                if i0 == 0:
                    continue
                r = dfs(v0, v0, v1, i0, {v0, v1}, [])
                if r is not None and (best is None or len(r) < len(best[4])):
                    best = (v0, v1, i0, p0, r)
    return best


def main():
    pkl, k1, k2, n, out = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), sys.argv[5]
    set_mode('D')
    runs = pickle.load(open(pkl, 'rb'))
    certs, summ = {}, []
    for r in runs:
        if not r['opens']:
            continue
        P = em.mkP(k1, k2, OO[r['o']], n, r['a'])
        cl = []
        for st in r['opens']:
            c = find_walk(P, st)
            ok = c is not None and gw_chk(P, st, *c)
            cl.append(c)
            path = None if c is None else [c[0], c[1]] + [s[0] for s in c[4]]
            faces = None if c is None else [c[2]] + [s[1] for s in c[4]]
            summ.append({'o': r['o'], 'a': r['a'], 'ok': ok, 'walk': path, 'faces': faces,
                         'cert': None if c is None else [c[0], c[1], c[2], c[3], [list(s) for s in c[4]]]})
        certs[(r['o'], r['a'])] = cl
    pickle.dump(certs, open(out, 'wb'))
    for s in summ:
        print(json.dumps(s))
    print(json.dumps({'states': len(summ), 'ok': sum(1 for s in summ if s['ok'])}))


main()
