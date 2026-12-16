"""R10D: local structure of an oriented cluster type placed on a receiver face G.

For an oriented type d (from types_parse), the cluster lies on G along its path p0..pk. The outside of the
cluster (other than G) is split by the outer vertices that have an outside edge (vertices on exactly one
cluster face) into segments. Segment 0 (starting at pk) is the flank Xk; the last segment (ending at p0) is
the flank X0; segments in between are W1, W2, ... Consecutive segments share the outside edge at the
vertex between them.

Outputs per oriented type:
  * faces with neighbours: for each cluster face, the list of its neighbours in cyclic order (cluster face
    index, 'G', or a segment name), one per edge of the face (edge i joins faces[m][i] and faces[m][i+1]);
  * vertex faces: for each cluster vertex, the faces at it (cluster indices and outside names);
  * fview(end): the sizes of the cluster faces that the flank at that end touches, in order from G,
    and the name of the outside face that the flank meets next.
"""
import sys
sys.path.insert(0, "/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/R10D")
from types_parse import oriented_types


def cyc_edges(F):
    return [(F[i], F[(i + 1) % len(F)]) for i in range(len(F))]


def build(d):
    faces = d['faces']
    path = d['path']
    outer = d['outer']
    k = len(path) - 1
    # edge -> faces
    e2f = {}
    for m, F in enumerate(faces):
        for (a, b) in cyc_edges(F):
            e2f.setdefault(frozenset((a, b)), []).append(m)
    cnt = {}
    for m, F in enumerate(faces):
        for v in F:
            cnt[v] = cnt.get(v, 0) + 1
    # segments of the outer path, walked from pk (outer[0]) to p0 (outer[-1])
    M = len(outer) - 1
    seg_of_edge = {}
    seg = 0
    boundary_vertices = []
    for j in range(M):
        a, b = outer[j], outer[j + 1]
        seg_of_edge[frozenset((a, b))] = seg
        if j + 1 < M and cnt[b] == 1:
            boundary_vertices.append(b)
            seg += 1
    nseg = seg + 1
    names = {}
    for s in range(nseg):
        if s == 0:
            names[s] = 'Xk'
        elif s == nseg - 1:
            names[s] = 'X0'
        else:
            names[s] = 'W%d' % s
    if nseg == 1:
        raise ValueError('no outside edge on the outer path: ' + d['key'])
    # path edges
    path_edges = set(frozenset((path[i], path[i + 1])) for i in range(k))
    # neighbours of cluster faces
    nbrs = {}
    for m, F in enumerate(faces):
        lst = []
        for (a, b) in cyc_edges(F):
            e = frozenset((a, b))
            fs = e2f[e]
            if len(fs) == 2:
                lst.append(fs[0] if fs[1] == m else fs[1])
            elif e in path_edges:
                lst.append('G')
            else:
                lst.append(names[seg_of_edge[e]])
        nbrs[m] = lst
    # faces at each vertex
    vfaces = {}
    for v in range(d['n']):
        fs = [m for m, F in enumerate(faces) if v in F]
        vfaces[v] = list(fs)
    for i, v in enumerate(path):
        vfaces[v].append('G')
        if i == 0:
            vfaces[v].append('X0')
        if i == k:
            vfaces[v].append('Xk')
    for j in range(1, M):
        v = outer[j]
        segs = set()
        segs.add(seg_of_edge[frozenset((outer[j - 1], v))])
        segs.add(seg_of_edge[frozenset((v, outer[j + 1]))])
        for s in sorted(segs):
            vfaces[v].append(names[s])
    for v in range(d['n']):
        assert len(vfaces[v]) == 3, (d['key'], v, vfaces[v])
    # outside face -> its known vertices (cluster vertices on its segment, incl. the boundary vertices)
    overts = {names[s]: set() for s in range(nseg)}
    for e, s in seg_of_edge.items():
        overts[names[s]] |= set(e)
    overts['G'] = set(path)
    # adjacency between outside faces
    oadj = set()
    oadj.add(frozenset(('G', 'X0')))
    oadj.add(frozenset(('G', 'Xk')))
    for s in range(nseg - 1):
        oadj.add(frozenset((names[s], names[s + 1])))
    return dict(d=d, k=k, nbrs=nbrs, vfaces=vfaces, nseg=nseg, segnames=[names[s] for s in range(nseg)],
                seg_of_edge=seg_of_edge, overts=overts, oadj=oadj, cnt=cnt, e2f=e2f,
                boundary_vertices=boundary_vertices)


def fview(L, end):
    """end = 0: flank X0 at p0; end = 1: flank Xk at pk. Returns (sizes of the cluster faces touched, next face)."""
    d = L['d']
    outer = d['outer']
    faces = d['faces']
    M = len(outer) - 1
    seq = []
    if end == 1:
        j = 0
        while True:
            e = frozenset((outer[j], outer[j + 1]))
            m = L['e2f'][e][0]
            seq.append(m)
            j += 1
            if j == M or L['cnt'][outer[j]] == 1:
                break
        nxt = L['segnames'][1] if L['nseg'] > 1 else None
    else:
        j = M
        while True:
            e = frozenset((outer[j], outer[j - 1]))
            m = L['e2f'][e][0]
            seq.append(m)
            j -= 1
            if j == 0 or L['cnt'][outer[j]] == 1:
                break
        nxt = L['segnames'][-2]
    return [len(faces[m]) for m in seq], seq, nxt


def all_fviews():
    out = []
    for d in oriented_types():
        L = build(d)
        for end in (0, 1):
            sizes, seq, nxt = fview(L, end)
            out.append(dict(key=d['key'], name=d['name'], end=end, p=len(d['path']), sizes=sizes, nxt=nxt,
                            nseg=L['nseg']))
    return out


if __name__ == '__main__':
    for r in all_fviews():
        if r['key'].endswith('m'):
            continue
        print(r['key'], r['name'], 'end', 'p0' if r['end'] == 0 else 'pk', 'fview', r['sizes'], 'next', r['nxt'],
              'nseg', r['nseg'])
