"""M3: relabellings used in Lean (type vertex -> setup label), with face map tau and shift sh such that
lab[tau m][(i + sh m) % len] = sigma(F_m[i]). Setups: 666 (Conf, dart D), 669 (Conf9, dart E = fdart D 2),
S2C (Pent, dart D). Prints Lean vector literals."""
import re
src = open("/Users/janis.klaise/git/collatz/erdos64/lean/Erdos64/Planar/HK/S3/TypeData.lean").read()
def typ(k):
    body = re.search(r'def hk%02d : ClusterType where(.*?)\n\n' % k, src, re.S).group(1)
    faces = [[int(x) for x in f.split(",")] for f in re.findall(r'\[([\d, ]+)\]', re.search(r'faces := \[(.*?)\]\n  path', body, re.S).group(1))]
    path = [int(x) for x in re.search(r'path := \[(.*?)\]', body).group(1).split(",")]
    return faces, path
v666 = [[0,1,2],[1,0,3,6,7,4],[2,1,4,8,9,5],[0,2,5,10,11,3]]
v669 = [[0,1,2],[1,0,3,6,7,4],[2,1,4,8,9,5],[0,2,5,10,11,12,13,14,3]]
v25 = [[0,1,2,3,4]] + [[(k+1)%5, k, 5+k, 10+2*k, 11+2*k, 5+(k+1)%5] for k in range(5)]
cases = {22: (v666, [6,3,11,0,1,4,7,10,5,2,8,9], (6,3,11)),
         36: (v669, [8,4,7,1,2,5,9,6,3,0,10,11,12,13,14], (8,4,7)),
         25: (v25, [10,5,19,0,1,6,11,18,9,4,2,3,8,15,14,7,13,12,16,17], (10,5,19))}
for k, (vl, sig, pathlab) in cases.items():
    faces, path = typ(k)
    assert sorted(sig) == list(range(len(sig))), (k, "sigma not a bijection")
    assert tuple(sig[p] for p in path) == pathlab, (k, "path labels")
    tau, sh = [], []
    for m, F in enumerate(faces):
        found = None
        for t, L in enumerate(vl):
            if len(L) != len(F): continue
            for s in range(len(L)):
                if all(L[(i + s) % len(L)] == sig[F[i]] for i in range(len(F))):
                    assert found is None, "ambiguous"
                    found = (t, s)
        assert found, (k, m, F)
        tau.append(found[0]); sh.append(found[1])
    print("type %d: sig ![%s] tau ![%s] sh ![%s]" % (k, ", ".join(map(str, sig)), ", ".join(map(str, tau)), ", ".join(map(str, sh))))
