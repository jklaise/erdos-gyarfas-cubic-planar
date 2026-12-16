"""RP27 Repl17 check (2), run 2, COMPUTED: the survivor block bound by T54M's Table 5.4 driver logic (tabW).

Read only: T54M/scripts/gen_t54m.py (tabW, allowW mirrors of T54MGen/T54MDrive), L72/scripts/gen_keys.py (data:
rows, free spokes sf, OT4 flags, end windows w0/wk per oriented type), R10D/types_parse.py.
The block (survivor map of (27,27) at 17, see repl17_blk.py) on f-positions 0..6: c1 = hk27 mirror (27t) on 0..4,
c2 = hk27 plain (27f) on 2..6. Block data: rows [3,6,6,6,6,3]; free spokes: a spoke is free if it is free for the
cluster that holds it (positions 0,1 c1; 5,6 c2; 2,3,4 both: free iff free for both); end windows: w0 of c1 (its
3-row end), wk of c2 (its 3-row end). The flags of c1, c2 are those of T54M's DatW data (Lean: link_attr_k and the end
windows, with the pairs of key 27).
Output: max tabW of hk27 both orientations (calibration, = uW 27), of the block, and of its parts (kept c1: positions
0..4 + rows 0..3; A: positions 5, 6 + row 5; the gap row 4 is a 6-face) over all allowed end lengths 3..11.
Usage: /usr/sbin/taskpolicy -c utility /usr/bin/python3 -I -B repl17_tab.py
"""
import sys
from fractions import Fraction as F

sys.dont_write_bytecode = True
sys.path.insert(0, "/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/T54M/scripts")
import gen_t54m as W  # noqa: E402
G = W.G
from types_parse import oriented_types  # noqa: E402


def parts(rs, p, sf, o4, wn, x0, xk, vs, rows):
    v = F(0)
    for i in range(p):
        if i not in vs:
            continue
        a, b = G.eSz(rs, p, xk, i), G.bSz(rs, p, x0, xk, i)
        v += (F(2, 3) if W.midW(wn, i) else G.ownBd(a, b)) + G.lkBd(W.gd(sf, i, False), b, a)
    for k in range(p - 1):
        if k not in rows:
            continue
        r = W.gd(rs, k, 0)
        q1, q2 = G.bSz(rs, p, x0, xk, k), G.eSz(rs, p, xk, k + 1)
        if r == 3:
            v += W.T3W(q1, q2) if W.triW(wn, k) else G.T3Bd(q1, q2)
        elif r == 5:
            v += G.d5Bd(q1, q2, W.gd(o4, k, False))
    return v


def worst(rs, sf, o4, wn, w0, wk, vs=None, rows=None):
    p = len(rs) + 1
    vs = set(range(p)) if vs is None else vs
    rows = set(range(p - 1)) if rows is None else rows
    best = None
    for a in range(9):
        for b in range(9):
            if W.allowW(rs, wn, w0, wk, a + 3, b + 3):
                v = parts(rs, p, sf, o4, wn, a + 3, b + 3, vs, rows)
                if best is None or v > best[0]:
                    best = (v, a + 3, b + 3)
    return best


def main():
    T = {d['key']: d for d in oriented_types()}
    dat = {}
    for k in ('hk27', 'hk27m'):
        rs, sf, o4, w0, wk = G.data(T[k])
        wn = W.wflags(rs)
        dat[k] = (rs, sf, o4, w0, wk, wn)
        full = worst(rs, sf, o4, wn, w0, wk)
        tw = W.tabW(rs, len(rs) + 1, sf, o4, wn, full[1], full[2])
        print('calibration %-5s rs %s sf %s w0 %s wk %s: max tabW %s at (x0, xk) = (%d, %d); tabW check %s; uW 27 = %s'
              % (k, rs, sf, w0, wk, full[0], full[1], full[2], tw, W.UW[27]))
    # c1 on 0..4 is the mirror (rows 3,6,6,6 in position order), c2 on 2..6 is plain (rows 6,6,6,3)
    rs1, sf1, o41, w01, wk1, _ = dat['hk27m']
    rs2, sf2, o42, w02, wk2, _ = dat['hk27']
    assert rs1 == [3, 6, 6, 6] and rs2 == [6, 6, 6, 3], (rs1, rs2)
    rsB = [3, 6, 6, 6, 6, 3]
    sfB = []
    for pos in range(7):
        fl = []
        if pos <= 4:
            fl.append(sf1[pos])
        if pos >= 2:
            fl.append(sf2[pos - 2])
        sfB.append(all(fl))
    o4B = [False] * 6
    wnB = W.wflags(rsB)
    w0B, wkB = w01, wk2
    print('block data: rs %s sf %s w0 (c1) %s wk (c2) %s wn %s' % (rsB, sfB, w0B, wkB, wnB))
    full = worst(rsB, sfB, o4B, wnB, w0B, wkB)
    pc = worst(rsB, sfB, o4B, wnB, w0B, wkB, vs={0, 1, 2, 3, 4}, rows={0, 1, 2, 3})
    pa = worst(rsB, sfB, o4B, wnB, w0B, wkB, vs={5, 6}, rows={5})
    pg = worst(rsB, sfB, o4B, wnB, w0B, wkB, vs=set(), rows={4})
    print('block max tabW %s at (x0, xk) = (%d, %d)' % full)
    print('parts: kept c1 (0..4, rows 0..3) %s at %s; A (5, 6, row 5) %s at %s; gap row 4 %s' %
          (pc[0], pc[1:], pa[0], pa[1:], pg[0]))
    # c1 alone with its k-end face = the gap 6-face (xk = 6), and c2 alone with its 0-end face = the 6-face U5
    c1 = worst(rs1, sf1, o41, W.wflags(rs1), w01, wk1)
    c1x = max(W.tabW(rs1, 5, sf1, o41, W.wflags(rs1), a, 6) for a in range(3, 12) if W.allowW(rs1, W.wflags(rs1), w01, wk1, a, 6))
    print('c1 (27t) alone: max %s; with xk = 6 (the gap 6-face): max %s' % (c1[0], c1x))
    print('sums: c1 11/3 + A %s = %s; design value 13/3 + 11/6 = %s' % (pa[0], F(11, 3) + pa[0], F(37, 6)))


if __name__ == '__main__':
    main()
