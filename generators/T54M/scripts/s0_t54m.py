"""T54M Step 0: per key, the chf bound from L72's pieces at general n >= 11 (tabC = tabR without the R10 weights,
windows endX3/X5/W1/W2, lnkRow2, d5adj, OT4-C), versus t54max and the LP/IP room at n = 20..24.
Reads (read only): L72 gen_keys.py (mirror of L72Tab/L72Drive), R10D types_parse.py, S1315 LP model (copied here),
the Lean data files (keyIsPList, keyMList, t54max, path lengths)."""
import re
import sys
from fractions import Fraction as F

sys.path.insert(0, "/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/R10D")
sys.path.insert(0, "/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/L72/scripts")
sys.path.insert(0, "/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/ip")
import gen_keys as G  # noqa: E402
from types_parse import oriented_types  # noqa: E402
from lp_exact import simplex  # noqa: E402

L = "/Users/janis.klaise/git/collatz/erdos64/lean/Erdos64/Planar/"
split = open(L + "Top/BrgSplit.lean").read()
isP = [x == "true" for x in re.search(r"def keyIsPList : List Bool := \[(.*?)\]", split).group(1).split(", ")]
Mk = [int(x) for x in re.search(r"def keyMList : List ℕ := \[(.*?)\]", split).group(1).split(", ")]
b15 = open(L + "Top/Brg15.lean").read()
t54 = [F(s.replace(" ", "")) for s in
       re.search(r"def t54max \(k : ℕ\) : ℚ := \[(.*?)\]\.getD", b15).group(1).split(", ")]
td = open(L + "HK/S3/TypeData.lean").read()
P = [0] * 37
for m in re.finditer(r"def hk(\d\d) : ClusterType where.*?path := \[(.*?)\]", td, re.S):
    P[int(m.group(1))] = len(m.group(2).split(","))


def alpha(n):
    a = 1
    while a <= n:
        a *= 2
    return a


def rows(n, ks, leaf):
    A, b = [[F(P[k]) for k in ks]], [F(n)]
    if leaf == "A":
        A.append([F(1) if isP[k] else F(0) for k in ks]); b.append(F(1))
    else:
        A.append([F(-1) if isP[k] else F(0) for k in ks]); b.append(F(-2))
        A.append([F(Mk[k]) if isP[k] else F(0) for k in ks]); b.append(F(alpha(n) - n - 1))
    return A, b


def lp_val(n, ks, u, leaf):
    A, b = rows(n, ks, leaf)
    r = simplex([u[k] - F(P[k], 3) for k in ks], A, b)
    return None if r["status"] == "infeas" else (r["value"], r["y"])


def ip_table(n, ks, u, leaf, start=(0, 0, 0)):
    bM = alpha(n) - n - 1
    best = {start: F(0)}
    for k in ks:
        g = u[k] - F(P[k], 3)
        new = dict(best)
        frontier = dict(best)
        changed = True
        while changed:
            changed = False
            nxt = {}
            for (c, q, m), v in frontier.items():
                c2 = c + P[k]
                q2 = min(2, q + (1 if isP[k] else 0))
                m2 = m + (Mk[k] if isP[k] else 0)
                if c2 > n or (leaf == "A" and q2 > 1) or (leaf == "B" and m2 > bM):
                    continue
                s = (c2, q2, m2)
                if s not in new or new[s] < v + g:
                    new[s] = v + g
                    nxt[s] = v + g
                    changed = True
            frontier = nxt
        best = new
    return best


def ip_val(n, ks, u, leaf):
    best = ip_table(n, ks, u, leaf)
    vals = [v for (c, q, m), v in best.items() if leaf == "A" or q >= 2]
    return max(vals) if vals else None


def ip_key_max(n, ks, u, k, leaf):
    target = F(n) - 4 - F(n, 3)
    others = [j for j in ks if j != k]
    best = None
    t = 1
    bM = alpha(n) - n - 1
    while t * P[k] <= n:
        st = (t * P[k], min(2, t if isP[k] else 0), t * Mk[k] if isP[k] else 0)
        if (leaf == "A" and st[1] > 1) or (leaf == "B" and st[2] > bM):
            break
        tab = ip_table(n, others, u, leaf, start=st)
        vals = [v for (c, q, m), v in tab.items() if leaf == "A" or q >= 2]
        if vals:
            cand = (target - max(vals)) / t + F(P[k], 3)
            best = cand if best is None or cand < best else best
        t += 1
    return best


def tabC_worst(rs, sf, o4, w0, wk):
    p = len(rs) + 1
    worst = None
    for a in range(3, 12):
        for b in range(3, 12):
            if G.allowP(rs, w0, wk, a, b):
                v = G.tabR(rs, p, sf, o4, a, b) - G.wv(a) - G.wv(b)
                if worst is None or v > worst[0]:
                    worst = (v, a, b)
    return worst


def main():
    T = {d['key']: d for d in oriented_types()}
    ks = list(range(1, 37))
    worst = {}
    for k in ks:
        ws = []
        for m in (False, True):
            t = T['hk%02d' % k + ('m' if m else '')]
            rs, sf, o4, w0, wk = G.data(t, False)
            w = tabC_worst(rs, sf, o4, w0, wk)
            ws.append((w, rs, [int(x) for x in sf], [int(x) for x in o4], [int(x) for x in w0], [int(x) for x in wk]))
        worst[k] = ws
    print("key  p =P  M  t54max | tabC worst (plain @x0,xk ; mirror @x0,xk) | verdict")
    u = {}
    for k in ks:
        (wa, *_), (wb, *_) = worst[k]
        v = max(wa[0], wb[0])
        u[k] = max(v, t54[k])
        verdict = "OK" if v <= t54[k] else "OVER by %s" % (v - t54[k])
        print("%3d %2d  %s %2d %7s | %6s @%d,%d ; %6s @%d,%d | %s" % (
            k, P[k], "P" if isP[k] else "-", Mk[k], t54[k], wa[0], wa[1], wa[2], wb[0], wb[1], wb[2], verdict))
    print()
    for k in ks:
        print("key %2d data plain rs %s sf %s o4 %s w0 %s wk %s" % ((k,) + tuple(worst[k][0][1:])))
    print()
    over = [k for k in ks if u[k] > t54[k]]
    print("keys over t54max:", over)
    for n in (20, 21, 22, 23, 24):
        target = F(n) - 4 - F(n, 3)
        line = []
        for leaf in ("A", "B"):
            lv = lp_val(n, ks, u, leaf)
            iv = ip_val(n, ks, u, leaf)
            line.append("leaf %s: LP %s (slack %s) IP %s (slack %s)" % (
                leaf, lv and lv[0], lv and target - lv[0], iv, iv is not None and target - iv))
        print("n=%d u=max(t54,tabC) target %s: %s" % (n, target, " | ".join(line)))
    print()
    print("per-key IP room at n (others at t54max), for the over keys:")
    u0 = {k: t54[k] for k in ks}
    for n in (20, 21, 22, 23, 24):
        s = []
        for k in over:
            ia, ib = ip_key_max(n, ks, u0, k, "A"), ip_key_max(n, ks, u0, k, "B")
            room = min(x for x in (ia, ib) if x is not None)
            s.append("%d: need %s room %s %s" % (k, u[k], room, "ok" if u[k] <= room else "NO"))
        print("n=%d  %s" % (n, "; ".join(s)))


if __name__ == '__main__':
    main()
