"""RP27 Repl17 run H81, COMPUTED: Table 5.4 bound of key 27 at |f| = 17 with the flags that do not need the pair (27,27).

Read only: T54M/scripts/gen_t54m.py (tabW, allowW = L72 AllowP + 3-5-3 windows), L72/scripts/gen_keys.py, R10D.
Flags per orientation (type order P[0] -> P[-1]):
  27f (rows 6,6,6,3): sf = BndP's [T,F,T,F,F] (lnk27_attrN with pairsB); w0 = [x0 != 3 (item23_three: row 0 is a 6-face
       next to the top 3-face), -, -, -, -]; wk = [-, -, xk != 6 (W1, p27_end_ne6), xk != 9 (W2 copy, pairsB), -].
  27t (rows 3,6,6,6): the mirror: sf [F,F,T,F,T]; w0 = [-, -, x0 != 6 (W1), x0 != 9 (W2), -]; wk = [xk != 3, -, -, -, -].
Also: T54M's full flags (with (27,27)) and BndP's flags (13/3) for comparison, and the survivor block with the reduced
flags of c1 (27t) and c2 (27f) (positions 0..4 and 2..6; the faces next to the inner ends are the 6-faces of the
other member, so no window is needed there).
Usage: /usr/sbin/taskpolicy -c utility /usr/bin/python3 -I -B repl17_tab2.py
"""
import sys
from fractions import Fraction as F

sys.dont_write_bytecode = True
sys.path.insert(0, "/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/RP27/Repl17")
import repl17_tab as T  # noqa: E402
W, G = T.W, T.G
from types_parse import oriented_types  # noqa: E402

FL = {
    'red': {
        'hk27': ([True, False, True, False, False], [True, False, False, False, False],
                 [False, False, True, True, False]),
        'hk27m': ([False, False, True, False, True], [False, False, True, True, False],
                  [True, False, False, False, False]),
    },
    'bndP': {
        'hk27': ([True, False, True, False, False], [False] * 5, [False, False, True, False, False]),
        'hk27m': ([False, False, True, False, True], [False, False, True, False, False], [False] * 5),
    },
}


def main():
    Ty = {d['key']: d for d in oriented_types()}
    full = {}
    for k in ('hk27', 'hk27m'):
        rs, sf, o4, w0, wk = G.data(Ty[k])
        full[k] = (rs, sf, o4, w0, wk)
        wn = W.wflags(rs)
        b = T.worst(rs, sf, o4, wn, w0, wk)
        print('%-5s T54M full flags (needs (27,27)): sf %s w0 %s wk %s -> max %s at %s' % (k, sf, w0, wk, b[0], b[1:]))
        for nm in ('bndP', 'red'):
            sf2, w02, wk2 = FL[nm][k]
            b2 = T.worst(rs, sf2, o4, wn, w02, wk2)
            print('%-5s %-4s flags: sf %s w0 %s wk %s -> max %s at %s' % (k, nm, sf2, w02, wk2, b2[0], b2[1:]))
    # block with the reduced flags: c1 = hk27m on 0..4, c2 = hk27 on 2..6
    sf1, w01, wk1 = FL['red']['hk27m']
    sf2, w02, wk2 = FL['red']['hk27']
    rsB = [3, 6, 6, 6, 6, 3]
    sfB = []
    for pos in range(7):
        fl = []
        if pos <= 4:
            fl.append(sf1[pos])
        if pos >= 2:
            fl.append(sf2[pos - 2])
        sfB.append(any(fl))   # a spoke is free if one member that holds it proves it free (both are in Pi_f)
    o4B = [False] * 6
    wnB = W.wflags(rsB)
    b = T.worst(rsB, sfB, o4B, wnB, w01, wk2)
    pc = T.worst(rsB, sfB, o4B, wnB, w01, wk2, vs={0, 1, 2, 3, 4}, rows={0, 1, 2, 3})
    pa = T.worst(rsB, sfB, o4B, wnB, w01, wk2, vs={5, 6}, rows={5})
    print('block (reduced flags): sf %s w0 %s wk %s -> max %s at %s; kept c1 part %s, A part %s' %
          (sfB, w01, wk2, b[0], b[1:], pc[0], pa[0]))
    print('block with A at BndA 11/6 and c1 at 11/3: %s; IP threshold for new points 11/2, for new survivors 29/5' %
          (F(11, 3) + F(11, 6)))


if __name__ == '__main__':
    main()
