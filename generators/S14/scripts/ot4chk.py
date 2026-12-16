"""OT4 type check (Python mirror of ot4ChkB): for each key and path edge k whose two ends lie on a 5-face r,
is there a vertex t of r (not p_k, p_k+1) such that any two type faces other than r through t are equal?"""
import re, sys
src = open("/Users/janis.klaise/git/collatz/erdos64/lean/Erdos64/Planar/HK/S3/TypeData.lean").read()
types = {}
for m in re.finditer(r"def hk(\d\d) : ClusterType where(.*?)topSizes", src, re.S):
    key = int(m.group(1)); body = m.group(2)
    faces = eval(re.search(r"faces := (\[.*?\]\])", body, re.S).group(1).replace("\n", " "))
    path = eval(re.search(r"path := (\[.*?\])", body).group(1))
    types[key] = (faces, path)
assert len(types) == 36, len(types)
def chk(faces, path, k):
    pk, pk1 = path[k], path[k + 1]
    ok = True
    for r, F in enumerate(faces):
        if len(F) == 5 and pk in F and pk1 in F:
            good = [t for t in F if t not in (pk, pk1) and sum(1 for m, G in enumerate(faces) if m != r and t in G) <= 1]
            if not good:
                ok = False
    return ok
for key in sorted(types):
    faces, path = types[key]
    for k in range(len(path) - 1):
        rows5 = [r for r, F in enumerate(faces) if len(F) == 5 and path[k] in F and path[k + 1] in F]
        if rows5:
            print(key, k, "5-face", rows5, "chk", chk(faces, path, k))
