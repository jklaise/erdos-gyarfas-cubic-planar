"""R10F Step 10 (run 87): 2^m-cycles from face sets for the windows of keys 16 (S53935) and 6 (S6365) at |f| = 17.

Same model as run 85 (r10f_k10sets.py): window = f and its consecutive neighbours x0, rows..., xk; K = f with every
window face, consecutive faces, and the two flanks of every 3-row (they share its apex edge); a 3-row is adjacent to
nothing else; other pairs: SAFE non-adjacent by the pair rule, else POCKET. A 3-row T is a hole iff f and both
flanks of T are in S and T is not. Length = sum |S| - 2 #(K-pairs in S). Generic flank = not in S.
Prints, per key: kill sets with both flanks generic; the flank sizes (3..40) that die for a generic other flank.
Usage: /usr/sbin/taskpolicy -c utility /usr/bin/python3 -I -B r10f_keysets.py
"""
import itertools

POW2 = {4, 8, 16, 32, 64, 128}


def model(rows):
    order = ["x0"] + ["r%d" % i for i in range(len(rows))] + ["xk"]
    K = set(frozenset(("f", n)) for n in order)
    K |= set(frozenset(p) for p in zip(order, order[1:]))
    tri = {}
    for i, s in enumerate(rows):
        if s == 3:
            t = order[i + 1]
            K.add(frozenset((order[i], order[i + 2])))
            tri[t] = (order[i], order[i + 2])
    return ["f"] + order, K, tri


def kills(rows, x0, xk):
    names, K, tri = model(rows)
    sizes = {"f": 17, "x0": x0, "xk": xk}
    sizes.update({"r%d" % i: s for i, s in enumerate(rows)})
    names = [n for n in names if sizes[n] is not None]
    out = []
    for k in range(1, len(names) + 1):
        for S in itertools.combinations(names, k):
            Ss = set(S)
            seen = {S[0]}
            st = [S[0]]
            while st:
                u = st.pop()
                for v in S:
                    if v not in seen and frozenset((u, v)) in K:
                        seen.add(v)
                        st.append(v)
            if len(seen) != len(S):
                continue
            if any("f" in Ss and a in Ss and b in Ss and t not in Ss for t, (a, b) in tri.items()):
                continue
            npairs = 0
            pockets = []
            for a, b in itertools.combinations(S, 2):
                if frozenset((a, b)) in K:
                    npairs += 1
                elif a in tri or b in tri:
                    continue
                elif (sizes[a] + sizes[b] - 2) in POW2:
                    continue
                else:
                    pockets.append(a + "-" + b)
            L = sum(sizes[n] for n in S) - 2 * npairs
            if L in POW2:
                out.append(("POCKET" if pockets else "SAFE", "{" + ",".join(S) + "}", L, pockets))
    return out


def main():
    for name, rows in (("key 16 S53935", [5, 3, 9, 3, 5]), ("key 6 S6365", [6, 3, 6, 5]),
                       ("key 10 S63653 (control, run 85)", [6, 3, 6, 5, 3])):
        print(name, "rows", rows)
        print("  both flanks generic:", kills(rows, None, None))
        for side in ("x0", "xk"):
            res = {"SAFE": [], "POCKET": [], "NONE": []}
            for s in range(3, 41):
                ks = kills(rows, s, None) if side == "x0" else kills(rows, None, s)
                c = "SAFE" if any(k[0] == "SAFE" for k in ks) else ("POCKET" if ks else "NONE")
                res[c].append(s)
            print("  %s (other flank generic): %s" % (side, res))


if __name__ == "__main__":
    main()
