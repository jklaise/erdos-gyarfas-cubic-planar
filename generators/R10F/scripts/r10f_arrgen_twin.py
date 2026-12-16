"""R10F pilot (c) (run 100): Python twin of the Lean generator R10FArrGen (same algorithm, same data), to check the
counts against S17B's nsol and to count the work (templates, DFS nodes, constraint checks) before the kernel run.

Class codes as in R10FArrGen.lean: 0 S3a, 1 S3b, 2 S3c, 3 S35a, 4 S35b, 5 S5, 6 S35C, 7 S353, 8 S636, 9 S6365,
10 S3563, 11 S63653, 12 S36, 13 S53935, 14 T66566, 15 S365, 16 S36633, 17 S39335, 18 S539335C, 19 S5C39335C,
20 S636633, 21 T653, 22 T6656. Gap values: 6, 7, 9, 10, and 0 for B; 1 = not yet assigned.
Usage: /usr/sbin/taskpolicy -c utility /usr/bin/python3 -I -B r10f_arrgen_twin.py
"""
CHAIN = {0: [3], 1: [3], 2: [3], 3: [3, 5], 4: [3, 5], 5: [5], 6: [3, 5], 7: [3, 5, 3], 8: [6, 3, 6], 9: [6, 3, 6, 5],
         10: [3, 5, 6, 3], 11: [6, 3, 6, 5, 3], 12: [3, 6], 13: [5, 3, 9, 3, 5], 14: [6, 5, 6], 15: [3, 6, 5],
         16: [3, 6, 6, 3], 17: [3, 9, 3, 5], 18: [5, 3, 9, 3, 5], 19: [5, 3, 9, 3, 5], 20: [6, 3, 6, 6, 3],
         21: [6, 6, 5, 3], 22: [6, 6]}
ARCL = {7: [8], 10: [8], 6: [8, 8], 3: [8], 4: [8], 12: [9], 15: [9], 16: [9], 17: [12], 19: [8, 12]}
ARCR = {7: [8], 10: [9], 6: [8], 16: [9], 18: [8, 12], 19: [8, 12], 11: [8], 20: [9], 21: [8]}
CE = {0: 3, 1: 3, 2: 3, 7: 5, 6: 3, 19: 9}
FLANK = {0: 1, 1: 2, 2: 3, 3: 4, 4: 5}
U7 = {4, 8, 16, 32, 64, 128}
VALS = [6, 7, 9, 10, 0]
WORK = {"nodes": 0, "checks": 0, "templates": 0}


def pos(c):
    return {"pair": c[1:3], "rb": c[1:4], "tri": c[1:3], "arc": c[1:2], "fl1": c[1:3], "fl2": c[1:2]}[c[0]]


def ok(w, c):
    k = c[0]
    if k == "pair":
        x, y = w[c[1]], w[c[2]]
        return not (x and y) or (x + y - 2) not in U7
    if k == "rb":
        return not (w[c[2]] == 6 and w[c[1]] == 3 and w[c[3]] == 3)
    if k == "tri":
        x, y = w[c[1]], w[c[2]]
        return not (x and y) or (x + y + c[3] - 6) not in U7
    if k == "arc":
        x = w[c[1]]
        return not x or (x + c[2] - 6) not in U7
    if k == "fl1":
        x, y, kk = w[c[1]], w[c[2]], c[3]
        if kk == 1:
            return (x == 9 and y == 0) or (x == 0 and y == 9)
        if kk == 2:
            return (x == 10 and y == 0) or (x == 0 and y == 10)
        return (x == 10 and y == 10) or (x == 0 and y == 0)
    if k == "fl2":
        x = w[c[1]]
        return x == 9 if c[2] == 4 else (x == 10 or x == 0)
    raise ValueError(k)


def ready(w, c):
    return all(w[p] != 1 for p in pos(c))


def build(order, orient, gl):
    w = [1] * 17
    gp = []
    cons = []
    p = 0
    for c, o, g in zip(order, orient, gl):
        ch = CHAIN[c]
        L = len(ch)
        for j in range(L):
            w[(p + j) if o else (p + L - 1 - j)] = ch[j]
        before, after = (p + 16) % 17, (p + L) % 17
        e0, eL = (before, after) if o else (after, before)
        k = FLANK.get(c, 0)
        if 1 <= k <= 3:
            cons.append(("fl1", before, after, k))
        if k in (4, 5):
            cons.append(("fl2", e0, k))
        cons += [("arc", e0, s) for s in ARCL.get(c, [])] + [("arc", eL, s) for s in ARCR.get(c, [])]
        if CE.get(c, 0):
            cons += [("pair", e0, eL), ("tri", e0, eL, CE[c])]
        gp += [(p + L + j) % 17 for j in range(g)]
        p += L + g
    glob = []
    for i in range(17):
        a, b = (i + 16) % 17, (i + 1) % 17
        glob += [("pair", i, b), ("rb", a, i, b)]
        if w[i] == 3:
            glob += [("pair", a, b), ("tri", a, b, 3)]
    return w, gp, glob + cons


def dfs(cons, gaps, w):
    WORK["nodes"] += 1
    if not gaps:
        return 1
    g, gs = gaps[0], gaps[1:]
    tot = 0
    rel = [c for c in cons if g in pos(c)]
    for v in VALS:
        w2 = list(w)
        w2[g] = v
        WORK["checks"] += len(rel)
        if all(not ready(w2, c) or ok(w2, c) for c in rel):
            tot += dfs(cons, gs, w2)
    return tot


def dperms(l):
    if not l:
        return [[]]
    out = []
    for x in sorted(set(l)):
        rest = list(l)
        rest.remove(x)
        out += [[x] + q for q in dperms(rest)]
    return out


def orients(n):
    if n == 0:
        return [[]]
    return [[o] + r for r in orients(n - 1) for o in (True, False)]


def comps(t, k):
    if k == 0:
        return [[]] if t == 0 else []
    return [[f] + r for f in range(1, t + 1) for r in comps(t - f, k - 1)]


def arr_count(cls):
    first, rest = cls[0], cls[1:]
    G = 17 - sum(len(CHAIN[c]) for c in cls)
    tot = 0
    for perm in dperms(rest):
        for o in orients(len(cls)):
            for gl in comps(G, len(cls)):
                WORK["templates"] += 1
                w, gp, cons = build([first] + perm, o, gl)
                if all(not ready(w, c) or ok(w, c) for c in cons):
                    tot += dfs(cons, gp, w)
    return tot


def main():
    for name, cls, want in (("p93 {S3a, S3b x4, S35C, S636}", [6, 0, 1, 1, 1, 1, 8], 4352),
                            ("p1 {S35a, S636, S63653, T66566}", [3, 8, 11, 14], 8000)):
        for k in WORK:
            WORK[k] = 0
        n = arr_count(cls)
        print("%s: count %d (S17B nsol %d) %s | templates %d, DFS nodes %d, constraint checks %d"
              % (name, n, want, "OK" if n == want else "MISMATCH", WORK["templates"], WORK["nodes"], WORK["checks"]))


if __name__ == "__main__":
    main()
