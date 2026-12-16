"""RP27: Python mirrors of Lean leaf checks, used to validate generator witnesses before they are written.

Mirrors (read from the Lean sources, 2026-12-03):
* `faceList`, `lkp`, `labOfVert`, `labFace` (HK/S3/TreeCore.lean);
* `edgeAtL`, `edgeAt`, `edgeHas`, `faceEntry` (HK/S3/TreeCore.lean);
* `faceLenP`, `faceDone`, `labEdges`, `notSub`, `sharesEdge` (HK/S3/LeafFaces.lean);
* `h22Chk` (HK/S3/LeafItems.lean).
`FL` is the Lean `faceList P` as a Python list of (side, cycle) pairs (face 0 is (0, range L)); `st` is the generator
state, a list of ((side, vertex), label) with the newest decision first (the Lean `State`)."""


def lc_lkp(st, key):
    for k, x in st:
        if k == key:
            return x
    return None


def lc_labFace(st, fc):
    s, cyc = fc
    return [v if s == 0 else lc_lkp(st, (s, v)) for v in cyc]


def lc_faceLenP(FL, i):
    return len(FL[i][1]) if 0 <= i < len(FL) else 0


def lc_edgeAt(FL, st, i, p):
    if not (0 <= i < len(FL)):
        return None
    lab = lc_labFace(st, FL[i])
    n = len(lab)
    if p >= n:
        return None
    x, y = lab[p], lab[(p + 1) % n]
    if x is None or y is None:
        return None
    return (x, y)


def lc_edgeHas(FL, st, x, y, i, p):
    e = lc_edgeAt(FL, st, i, p)
    return e is not None and ((e[0] == x and e[1] == y) or (e[0] == y and e[1] == x))


def lc_labEdges(FL, st, i):
    out = []
    for p in range(lc_faceLenP(FL, i)):
        e = lc_edgeAt(FL, st, i, p)
        if e is not None:
            out.append(e)
    return out


def lc_notSub(FL, st, i, j):
    nj = lc_faceLenP(FL, j)
    return any(not any(lc_edgeHas(FL, st, e[0], e[1], j, q) for q in range(nj)) for e in lc_labEdges(FL, st, i))


def lc_sharesEdge(FL, st, i, j):
    nj = lc_faceLenP(FL, j)
    return any(any(lc_edgeHas(FL, st, e[0], e[1], j, q) for q in range(nj)) for e in lc_labEdges(FL, st, i))


def lc_faceDone(FL, st, i):
    if not (0 <= i < len(FL)):
        return False
    return all(o is not None for o in lc_labFace(st, FL[i]))


def lc_h22Chk(FL, st, m, idx):
    """The Lean `h22Chk P st m idx`."""
    if not (2 <= m <= 7) or not idx:
        return False
    if sum(lc_faceLenP(FL, i) for i in idx) != 2 * (len(idx) - 1) + 2 ** m:
        return False
    if not all(lc_faceDone(FL, st, i) for i in idx):
        return False
    n = len(idx)
    for a in range(n):
        for b in range(n):
            if a < b and not lc_notSub(FL, st, idx[a], idx[b]):
                return False
    for t in range(1, n):
        if len([s for s in range(t) if lc_sharesEdge(FL, st, idx[t], idx[s])]) != 1:
            return False
    return True


def lc_faceList(P):
    """The Lean `faceList P` (face 0 = (0, range L), then side-1 faces, then side-2 faces)."""
    fl = [(s, list(F)) for (s, F) in P.faces]
    assert fl[0] == (0, list(range(P.L))), 'face 0 is not f'
    sides = [s for s, _ in fl[1:]]
    assert all(s in (1, 2) for s in sides) and sides == sorted(sides), 'faces1 then faces2'
    return fl
