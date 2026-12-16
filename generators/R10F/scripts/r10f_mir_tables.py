"""R10F run 113 (2026-12-11): the mirror relabellings of the palindromic keys of symCls, for the Lean lemma
`rel_iso_fs` (cluster_rel without new vertices or faces).

For each key k in MIRKEYS, T = tdxKeyT k false (plain type), Tm = T.mirror (faces reversed, path reversed). Find
sinv : labels of T -> labels of Tm, pinv : faces of T -> faces of Tm, rr : rotation per face of T, with
  (1) sinv[T.path[i]] = Tm.path[i] for all i (Tm.path = T.path reversed);
  (2) for each face m of T: len(T.faces[m]) = len(Tm.faces[pinv[m]]) and for all i,
      Tm.faces[pinv[m]][(i + rr[m]) % len] = sinv[T.faces[m][i]];
  (3) sinv injective, pinv a bijection.
Search: backtracking over the face matches. Type data is parsed from HK/S3/TypeData.lean.
Output: JSON with the tables, and the Lean table text (stdout).
"""
import json
import re
import sys

TD = "/Users/janis.klaise/git/collatz/erdos64/lean/Erdos64/Planar/HK/S3/TypeData.lean"
OUT = "/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/R10F/wd10/r10f_mir_tables.json"
MIRKEYS = [1, 3, 4, 5, 7, 16, 25, 26, 32]


def parse_types():
    src = open(TD).read()
    types = {}
    for m in re.finditer(r"def hk(\d\d) : ClusterType where\n((?:  [^\n]*\n)+)", src):
        k = int(m.group(1))
        body = m.group(2)
        n = int(re.search(r"  n := (\d+)", body).group(1))
        fs = re.search(r"  faces := (.*?)\n  path := ", body, re.S).group(1)
        faces = json.loads(" ".join(fs.split()))
        ps = re.search(r"  path := (.*?)\n  outer := ", body, re.S).group(1)
        path = json.loads(" ".join(ps.split()))
        types[k] = dict(n=n, faces=faces, path=path)
    return types


def solve(T):
    n = T["n"]
    faces = T["faces"]
    path = T["path"]
    mfaces = [list(reversed(F)) for F in faces]
    mpath = list(reversed(path))
    sinv0 = [None] * n
    for i, l in enumerate(path):
        sinv0[l] = mpath[i]
    nf = len(faces)
    sols = []

    def rec(m, sinv, used, pinv, rr):
        if m == nf:
            if all(x is not None for x in sinv) and len(set(sinv)) == n:
                sols.append((list(sinv), list(pinv), list(rr)))
            return
        F = faces[m]
        L = len(F)
        for mm in range(nf):
            if mm in used or len(mfaces[mm]) != L:
                continue
            G = mfaces[mm]
            for r in range(L):
                s2 = list(sinv)
                ok = True
                for i in range(L):
                    want = G[(i + r) % L]
                    lab = F[i]
                    if s2[lab] is None:
                        if want in [x for x in s2 if x is not None]:
                            ok = False
                            break
                        s2[lab] = want
                    elif s2[lab] != want:
                        ok = False
                        break
                if ok:
                    rec(m + 1, s2, used | {mm}, pinv + [mm], rr + [r])

    rec(0, sinv0, frozenset(), [], [])
    return sols


def main():
    types = parse_types()
    res = {}
    for k in MIRKEYS:
        T = types[k]
        sols = solve(T)
        if not sols:
            print("NO SOLUTION for key", k)
            sys.exit(1)
        sinv, pinv, rr = sols[0]
        res[k] = dict(sinv=sinv, pinv=pinv, rr=rr, nsol=len(sols), n=T["n"], faces=T["faces"], path=T["path"])
        print("key", k, "n", T["n"], "sols", len(sols), "sinv", sinv, "pinv", pinv, "rr", rr)
    json.dump(res, open(OUT, "w"), indent=1)
    print("written", OUT)


if __name__ == "__main__":
    main()
