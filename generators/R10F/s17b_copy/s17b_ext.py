"""S17B: own extension table for MAX (spec section 4, MAX; L3).

For every ordered pair of types (X, X_b), every offset of X's chain inside X_b's chain and both directions:
  (0) X embeds in X_b as a labelled plane structure (chain onto consecutive chain faces, tops onto tops, injective);
      X_b has at least one face outside the image, and every such NEW face is a chain face of X_b (a new top is
      never forced, so such pairs are rejected);
  (i) cubic completion: the new chain faces are added one at a time, each next to the current union's path end
      (left side outward first, then right side outward); the forced arc of the current union at that end (walk
      from the path end along the union's outer boundary, through union-degree-3 vertices, stop at the first
      union-degree-2 vertex) must be EXACTLY the set of vertices that X_b's new face shares with the union, and it
      must be a contiguous path of the new face;
  (ii) every two faces of X_b that share no edge in X_b are certainly non-adjacent: both faces of X (injectivity of
      c), or pair rule (|A| + |B| - 2 in U7), or K3 (one is a chain 3-face of X_b, i.e. an f-neighbour 3-face, and
      the other is not at chain position +-1 from it);
  [CODE item, derived: X_b's path must be a simple path on f: len(chain of X_b) + 1 <= 17, i.e. <= 16.]
Output: list of accepted extensions with the new faces' positions relative to X's own chain (type order of X):
  t < 0 = beyond P[0] (t = -1 next to P[0]), t >= L = beyond P[-1].
"""
import sys
import os
import json
import itertools

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import s17b_common as C

U7 = C.U7


def cyc_alignments(src, dst):
    """All bijections src[i] -> dst[(r + s*i) % k] (lists of pairs)."""
    k = len(src)
    out = []
    for r in range(k):
        for s in (1, -1):
            out.append([(src[i], dst[(r + s * i) % k]) for i in range(k)])
    return out


def embeddings(X, Xb):
    """Yield (offset, mirror, vmap, fmap) for embeddings of type X into type Xb."""
    L = len(X.chain)
    Lb = len(Xb.chain)
    for off in range(0, Lb - L + 1):
        for mirror in (False, True):
            vmap = {}
            ok = True
            for i in range(L + 1):
                j = off + i if not mirror else off + L - i
                vmap[X.P[i]] = Xb.P[j]
            fmap = {}
            for j, nm in enumerate(X.chain):
                jb = off + j if not mirror else off + L - 1 - j
                fmap[nm] = Xb.chain[jb]
            # extend vertex map over chain faces (alignment consistent with fixed path vertices)
            for nm in X.chain:
                tgt = fmap[nm]
                if X.size[nm] != Xb.size[tgt]:
                    ok = False
                    break
                found = None
                for al in cyc_alignments(X.faces[nm], Xb.faces[tgt]):
                    if all(vmap.get(a, b) == b for a, b in al):
                        found = al
                        break
                if found is None:
                    ok = False
                    break
                for a, b in found:
                    vmap[a] = b
            if not ok:
                continue
            # tops: try all assignments of X's tops to unused Xb tops
            tops = X.tops
            cand_tops = [t for t in Xb.tops]

            def top_rec(i, vm, fm):
                if i == len(tops):
                    yield dict(vm), dict(fm)
                    return
                nm = tops[i]
                for t in cand_tops:
                    if t in fm.values() or Xb.size[t] != X.size[nm]:
                        continue
                    for al in cyc_alignments(X.faces[nm], Xb.faces[t]):
                        if all(vm.get(a, b) == b for a, b in al):
                            vm2 = dict(vm)
                            for a, b in al:
                                vm2[a] = b
                            fm2 = dict(fm)
                            fm2[nm] = t
                            yield from top_rec(i + 1, vm2, fm2)

            for vm, fm in top_rec(0, vmap, fmap):
                if len(set(vm.values())) != len(vm):
                    continue
                # every face of X maps with its exact cycle (alignment already guarantees it)
                yield off, mirror, vm, fm


def union_struct(Xb, faces):
    edges = {}
    for nm in faces:
        cy = Xb.faces[nm]
        for i in range(len(cy)):
            e = C.ek(cy[i], cy[(i + 1) % len(cy)])
            edges.setdefault(e, []).append(nm)
    deg = {}
    for e in edges:
        for v in e:
            deg[v] = deg.get(v, 0) + 1
    return edges, deg


def forced_arc(Xb, U, end_vertex, pedges):
    """Walk from end_vertex along the boundary of the union U (set of Xb face names), away from f."""
    edges, deg = union_struct(Xb, U)
    bnd = [e for e, fl in edges.items() if len(fl) == 1 and e not in pedges]
    bnd_at = {}
    for e in bnd:
        for v in e:
            bnd_at.setdefault(v, []).append(e)
    start = bnd_at.get(end_vertex, [])
    if len(start) != 1:
        return None
    arc = [end_vertex]
    e = start[0]
    u = [w for w in e if w != end_vertex][0]
    seen = {end_vertex}
    while True:
        if u in seen:
            return None
        arc.append(u)
        seen.add(u)
        if deg[u] == 2:
            return arc
        if deg[u] != 3:
            return None
        nxt = [f for f in bnd_at.get(u, []) if f != e]
        if len(nxt) != 1:
            return None
        e = nxt[0]
        u = [w for w in e if w != u][0]


K3T = [False]


def k3t_allowed(X):
    """K3t (option): for each 3-face TOP Y of X whose every edge lies on another face of X or on one of X's two
    forced arcs, the set of faces Y can be adjacent to: those faces of X, plus 'END_L' / 'END_R' (the end flanks)."""
    out = {}
    arcedges = {}
    for side in ('L', 'R'):
        vs = X.arcs[side]['verts']
        for i in range(len(vs) - 1):
            arcedges[C.ek(vs[i], vs[i + 1])] = 'END_' + side
    for Y in X.tops:
        if X.size[Y] != 3:
            continue
        cy = X.faces[Y]
        allowed = set()
        ok = True
        for i in range(3):
            e = C.ek(cy[i], cy[(i + 1) % 3])
            others = [f for f in X.edge_faces.get(e, []) if f != Y]
            if others:
                allowed.update(others)
            elif e in arcedges:
                allowed.add(arcedges[e])
            else:
                ok = False
        if ok:
            out[Y] = allowed
    return out


def check_extension(X, Xb, off, mirror, vm, fm, first='L'):
    L = len(X.chain)
    Lb = len(Xb.chain)
    if Lb > 16:
        return False, 'chain > 16'
    image = set(fm.values())
    new = [nm for nm in Xb.faces if nm not in image]
    if not new:
        return False, 'no new face'
    if any(nm not in Xb.chain for nm in new):
        return False, 'new top'
    # chain indices of the image in Xb
    lo, hi = off, off + L - 1
    pedges = set(C.ek(Xb.P[i], Xb.P[i + 1]) for i in range(Lb))
    U = set(image)
    left = [('L', t) for t in range(lo - 1, -1, -1)]
    right = [('R', t) for t in range(hi + 1, Lb)]
    order = left + right if first == 'L' else right + left
    curlo, curhi = lo, hi
    for side, t in order:
        nm = Xb.chain[t]
        if side == 'L':
            endv = Xb.P[curlo]
        else:
            endv = Xb.P[curhi + 1]
        arc = forced_arc(Xb, U, endv, pedges)
        if arc is None:
            return False, 'irregular boundary at %s' % nm
        Uverts = set(v for f in U for v in Xb.faces[f])
        shared = [v for v in Xb.faces[nm] if v in Uverts]
        if set(shared) != set(arc):
            return False, 'face %s shares %s, forced arc %s' % (nm, sorted(shared), arc)
        # contiguity of the arc in the new face
        cy = Xb.faces[nm]
        k = len(cy)
        pos = [cy.index(v) for v in arc]
        if not all((pos[i + 1] - pos[i]) % k in (1, k - 1) for i in range(len(pos) - 1)):
            return False, 'arc not contiguous in %s' % nm
        U.add(nm)
        if side == 'L':
            curlo = t
        else:
            curhi = t
    # (ii) certain non-adjacency of every non-adjacent pair of Xb faces
    cidx = {nm: i for i, nm in enumerate(Xb.chain)}
    for a, b in itertools.combinations(list(Xb.faces), 2):
        if b in Xb.adj[a]:
            continue
        if a in image and b in image:
            continue
        sa, sb = Xb.size[a], Xb.size[b]
        if sa + sb - 2 in U7:
            continue
        k3 = False
        for p, q in ((a, b), (b, a)):
            if Xb.size[p] == 3 and p in cidx:
                if not (q in cidx and abs(cidx[q] - cidx[p]) == 1):
                    k3 = True
        if not k3 and K3T[0]:
            inv = {v: k for k, v in fm.items()}
            kt = k3t_allowed(X)
            for p, q in ((a, b), (b, a)):
                if p in inv and inv[p] in kt:
                    allowed = set()
                    for nm in kt[inv[p]]:
                        if nm.startswith('END_'):
                            t = -1 if nm == 'END_L' else L
                            tb = (t + off) if not mirror else (off + L - 1 - t)
                            if 0 <= tb < Lb:
                                allowed.add(Xb.chain[tb])
                        else:
                            allowed.add(fm[nm])
                    if q not in allowed:
                        k3 = True
        if k3:
            continue
        return False, 'uncertain pair %s-%s' % (a, b)
    # relative positions of the new faces in X's own chain coordinates
    newpos = []
    for nm in new:
        tb = cidx[nm]
        t = (tb - off) if not mirror else (off + L - 1 - tb)
        newpos.append((t, Xb.size[nm], nm))
    newpos.sort()
    return True, newpos


def build_table():
    acc = []
    rej = {}
    for kx in range(1, 37):
        X = C.geo(kx)
        for kb in range(1, 37):
            Xb = C.geo(kb)
            seen = set()
            for off, mirror, vm, fm in embeddings(X, Xb):
                ok, info = check_extension(X, Xb, off, mirror, vm, fm, 'L')
                if not ok:
                    ok2, info2 = check_extension(X, Xb, off, mirror, vm, fm, 'R')
                    if ok2:
                        ok, info = ok2, info2
                if ok:
                    key = (kx, kb, tuple((t, s) for t, s, _ in info))
                    if key in seen:
                        continue
                    seen.add(key)
                    acc.append(dict(X=kx, Xb=kb, off=off, mirror=mirror,
                                    new=[[t, s, nm] for t, s, nm in info]))
                else:
                    r = info.split(' ')[0] if not info.startswith('face') else 'arc mismatch'
                    rej[r] = rej.get(r, 0) + 1
    return acc, rej


if __name__ == '__main__':
    if len(sys.argv) > 1 and sys.argv[1] == 'k3t':
        K3T[0] = True
    acc, rej = build_table()
    print('accepted extensions:', len(acc))
    print('rejections by reason:', rej)
    for a in acc:
        print(a['X'], C.SPECS[a['X']]['text'], '->', a['Xb'], C.SPECS[a['Xb']]['text'], 'off', a['off'],
              'mirror', a['mirror'], 'new', [(t, s) for t, s, _ in a['new']])
    with open(os.path.join(C.HERE, 's17b_ext_table%s.json' % ('_k3t' if K3T[0] else '')), 'w') as fh:
        json.dump(acc, fh, indent=1)
