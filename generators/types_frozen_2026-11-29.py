"""B45 / types.py  --  Task 1: plane structures of the 36 HK section-3 types.

Each entry gives, for a type X:
  key    : 1..36 (order of the brief)
  text   : name as in the text (=S: 1-20, =C: 21-36)
  cls    : 'S' or 'C'
  P      : bold path, vertex labels from P[0] to P[-1];  |P| = len(P)
  faces  : F(X) = internal faces of H except the outer face O_X, as
           (name, size, cyclic vertex list)
  chain  : names of the faces meeting P, in P-edge order (chain[i] holds P[i]P[i+1])
  csizes : chain face sizes read from the name
  tops   : sizes of the non-chain faces read from the name (sorted)
  Q      : outer boundary of H from P[-1] back to P[0], both ends included;
           the boundary cycle of O_X is P followed by Q[1:-1]

Source of the embedding: the figures (scratchpad hk/fig, read as 2x crops).
The text fixes the sizes; the figures fix the adjacency.  Edges, sides,
degrees, Euler and vertex links are DERIVED and checked by validate().

Notes on figure readings (see the report for the list):
  * (3,6,6,3,6,6,3): the wall vertex 'w' between the two middle 6-faces
    (over P[5]) has H-degree 2 with an internal face on both sides; the
    figure is read literally, and the anomaly is reported.
  * (6^3 6) and (6^3 6)* carry a cap face (size 6 resp. 9) on top of the
    3-face between the two 6-faces; the cap meets the 3-face and both 6-faces.
  * (6^6 5^6 6) "6656 6" (|P|=3) and "66 56 6" (|P|=4) read from fig 10.
  * (3,9,3,5^3), (9,3,5^3), (5,9,3,5^3), (5,3,9,3,5^3), (9,5^3,3),
    (3,9,5^3,3), (5^3,3,9,5,9,3,5^3): the top 3-face meets the 5 (or 9)
    and also the neighbouring 9; read from fig 16-18.
"""

# ---------------------------------------------------------------------------
# Types.  Face tuples: (name, size, cyclic vertex list).
# ---------------------------------------------------------------------------
SPECS = [
    # ---------------- =S ----------------
    dict(key=1, text='(3)', cls='S', P=['a', 'b'],
         faces=[('T', 3, ['a', 'b', 'x'])],
         chain=['T'], csizes=[3], tops=[],
         Q=['b', 'x', 'a']),
    dict(key=2, text='(3,5)', cls='S', P=['p0', 'p1', 'p2'],
         faces=[('T', 3, ['p0', 'p1', 'x']),
                ('F', 5, ['p1', 'p2', 'tr', 'pk', 'x'])],
         chain=['T', 'F'], csizes=[3, 5], tops=[],
         Q=['p2', 'tr', 'pk', 'x', 'p0']),
    dict(key=3, text='(5)', cls='S', P=['p0', 'p1'],
         faces=[('F', 5, ['p0', 'p1', 'r', 'pk', 'l'])],
         chain=['F'], csizes=[5], tops=[],
         Q=['p1', 'r', 'pk', 'l', 'p0']),
    dict(key=4, text='(3,5,3)', cls='S', P=['p0', 'p1', 'p2', 'p3'],
         faces=[('T1', 3, ['p0', 'p1', 'a']),
                ('F', 5, ['p1', 'p2', 'b', 'pk', 'a']),
                ('T2', 3, ['p2', 'p3', 'b'])],
         chain=['T1', 'F', 'T2'], csizes=[3, 5, 3], tops=[],
         Q=['p3', 'b', 'pk', 'a', 'p0']),
    dict(key=5, text='(6,3,6)', cls='S', P=['p0', 'p1', 'p2', 'p3'],
         faces=[('A', 6, ['p0', 'p1', 'c', 't1', 't0', 'tl']),
                ('B', 3, ['p1', 'p2', 'c']),
                ('C', 6, ['p2', 'p3', 'tr', 't2', 't1', 'c'])],
         chain=['A', 'B', 'C'], csizes=[6, 3, 6], tops=[],
         Q=['p3', 'tr', 't2', 't1', 't0', 'tl', 'p0']),
    dict(key=6, text='(6,3,6,5)', cls='S', P=['q0', 'q1', 'q2', 'q3', 'q4'],
         faces=[('A', 6, ['q0', 'q1', 'c', 't1', 'u1', 'tl']),
                ('B', 3, ['q1', 'q2', 'c']),
                ('C', 6, ['q2', 'q3', 'tv', 't2', 't1', 'c']),
                ('D', 5, ['q3', 'q4', 'y', 'u5', 'tv'])],
         chain=['A', 'B', 'C', 'D'], csizes=[6, 3, 6, 5], tops=[],
         Q=['q4', 'y', 'u5', 'tv', 't2', 't1', 'u1', 'tl', 'q0']),
    dict(key=7, text='(3,6,6,3)', cls='S', P=['a0', 'a1', 'a2', 'a3', 'a4'],
         faces=[('T1', 3, ['a0', 'a1', 'u1']),
                ('A', 6, ['a1', 'a2', 'v2', 'w', 'x', 'u1']),
                ('B', 6, ['a2', 'a3', 'v3', 'y', 'z', 'v2']),
                ('T2', 3, ['a3', 'a4', 'v3'])],
         chain=['T1', 'A', 'B', 'T2'], csizes=[3, 6, 6, 3], tops=[],
         Q=['a4', 'v3', 'y', 'z', 'v2', 'w', 'x', 'u1', 'a0']),
    dict(key=8, text='(3,5,6,3)', cls='S', P=['b0', 'b1', 'b2', 'b3', 'b4'],
         faces=[('T1', 3, ['b0', 'b1', 's1']),
                ('F5', 5, ['b1', 'b2', 't2', 'pk', 's1']),
                ('F6', 6, ['b2', 'b3', 't3', 'q', 'r', 't2']),
                ('T2', 3, ['b3', 'b4', 't3'])],
         chain=['T1', 'F5', 'F6', 'T2'], csizes=[3, 5, 6, 3], tops=[],
         Q=['b4', 't3', 'q', 'r', 't2', 'pk', 's1', 'b0']),
    dict(key=9, text='(6,3,6,6,3)', cls='S', P=['c0', 'c1', 'c2', 'c3', 'c4', 'c5'],
         faces=[('L', 6, ['c0', 'c1', 'u', 'T', 't1', 't0']),
                ('TR3', 3, ['c1', 'c2', 'u']),
                ('M', 6, ['c2', 'c3', 'w', 't2', 'T', 'u']),
                ('R', 6, ['c3', 'c4', 'v', 't4', 't3', 'w']),
                ('T3', 3, ['c4', 'c5', 'v'])],
         chain=['L', 'TR3', 'M', 'R', 'T3'], csizes=[6, 3, 6, 6, 3], tops=[],
         Q=['c5', 'v', 't4', 't3', 'w', 't2', 'T', 't1', 't0', 'c0']),
    dict(key=10, text='(6,3,6,5,3)', cls='S', P=['d0', 'd1', 'd2', 'd3', 'd4', 'd5'],
         faces=[('L', 6, ['d0', 'd1', 'uu', 'TT', 's1', 's0']),
                ('TR3', 3, ['d1', 'd2', 'uu']),
                ('M', 6, ['d2', 'd3', 'x', 'y', 'TT', 'uu']),
                ('F5', 5, ['d3', 'd4', 'z', 'q', 'x']),
                ('T3', 3, ['d4', 'd5', 'z'])],
         chain=['L', 'TR3', 'M', 'F5', 'T3'], csizes=[6, 3, 6, 5, 3], tops=[],
         Q=['d5', 'z', 'q', 'x', 'y', 'TT', 's1', 's0', 'd0']),
    dict(key=11, text='(3,6)', cls='S', P=['e0', 'e1', 'e2'],
         faces=[('T', 3, ['e0', 'e1', 'a']),
                ('F', 6, ['e1', 'e2', 'b', 'c', 'd', 'a'])],
         chain=['T', 'F'], csizes=[3, 6], tops=[],
         Q=['e2', 'b', 'c', 'd', 'a', 'e0']),
    dict(key=12, text='(3,6,5)', cls='S', P=['f0', 'f1', 'f2', 'f3'],
         faces=[('T', 3, ['f0', 'f1', 'g']),
                ('F6', 6, ['f1', 'f2', 'h', 'i', 'j', 'g']),
                ('F5', 5, ['f2', 'f3', 'k', 'm', 'h'])],
         chain=['T', 'F6', 'F5'], csizes=[3, 6, 5], tops=[],
         Q=['f3', 'k', 'm', 'h', 'i', 'j', 'g', 'f0']),
    dict(key=13, text='(9,3,5,3)', cls='S', P=['m0', 'm1', 'm2', 'm3', 'm4'],
         faces=[('F9', 9, ['m0', 'm1', 't1', 'q', 'r', 's', 'p', 'o', 'n']),
                ('T3a', 3, ['m1', 'm2', 't1']),
                ('F5', 5, ['m2', 'm3', 't3', 'q', 't1']),
                ('T3b', 3, ['m3', 'm4', 't3'])],
         chain=['F9', 'T3a', 'F5', 'T3b'], csizes=[9, 3, 5, 3], tops=[],
         Q=['m4', 't3', 'q', 'r', 's', 'p', 'o', 'n', 'm0']),
    dict(key=14, text='(3,9,3,5,3)', cls='S', P=['g0', 'g1', 'g2', 'g3', 'g4', 'g5'],
         faces=[('T3L', 3, ['g0', 'g1', 'a']),
                ('F9', 9, ['g1', 'g2', 'b', 'c', 'd', 'e', 'f', 'h', 'a']),
                ('T3M', 3, ['g2', 'g3', 'b']),
                ('F5', 5, ['g3', 'g4', 'k', 'c', 'b']),
                ('T3R', 3, ['g4', 'g5', 'k'])],
         chain=['T3L', 'F9', 'T3M', 'F5', 'T3R'], csizes=[3, 9, 3, 5, 3], tops=[],
         Q=['g5', 'k', 'c', 'd', 'e', 'f', 'h', 'a', 'g0']),
    dict(key=15, text='(3,9,3,5)', cls='S', P=['n0', 'n1', 'n2', 'n3', 'n4'],
         faces=[('T3L', 3, ['n0', 'n1', 'a']),
                ('F9', 9, ['n1', 'n2', 'b', 'c', 'd', 'e', 'f', 'h', 'a']),
                ('T3M', 3, ['n2', 'n3', 'b']),
                ('F5', 5, ['n3', 'n4', 'k', 'c', 'b'])],
         chain=['T3L', 'F9', 'T3M', 'F5'], csizes=[3, 9, 3, 5], tops=[],
         Q=['n4', 'k', 'c', 'd', 'e', 'f', 'h', 'a', 'n0']),
    dict(key=16, text='(5,3,9,3,5)', cls='S', P=['h0', 'h1', 'h2', 'h3', 'h4', 'h5'],
         faces=[('F5a', 5, ['h0', 'h1', 'A', 'B', 'C']),
                ('T3a', 3, ['h1', 'h2', 'A']),
                ('F9', 9, ['h2', 'h3', 'D', 'E', 'F', 'G', 'H', 'B', 'A']),
                ('T3b', 3, ['h3', 'h4', 'D']),
                ('F5b', 5, ['h4', 'h5', 'K', 'E', 'D'])],
         chain=['F5a', 'T3a', 'F9', 'T3b', 'F5b'], csizes=[5, 3, 9, 3, 5], tops=[],
         Q=['h5', 'K', 'E', 'F', 'G', 'H', 'B', 'C', 'h0']),
    dict(key=17, text='(3,6,6,3,6,6,3)', cls='S',
         P=['m0', 'm1', 'm2', 'm3', 'm4', 'm5', 'm6', 'm7'],
         faces=[('T1', 3, ['m0', 'm1', 'p']),
                ('A', 6, ['m1', 'm2', 'q', 'r', 's', 'p']),
                ('B', 6, ['m2', 'm3', 't', 'u', 'v', 'q']),
                ('T2', 3, ['m3', 'm4', 't']),
                ('C', 6, ['m4', 'm5', 'w', 'x', 'u', 't']),
                ('D', 6, ['m5', 'm6', 'y', 'z', 'x', 'w']),
                ('T3', 3, ['m6', 'm7', 'y'])],
         chain=['T1', 'A', 'B', 'T2', 'C', 'D', 'T3'],
         csizes=[3, 6, 6, 3, 6, 6, 3], tops=[],
         Q=['m7', 'y', 'z', 'x', 'u', 'v', 'q', 'r', 's', 'p', 'm0']),
    dict(key=18, text='(3,6,5,6,3)', cls='S', P=['r0', 'r1', 'r2', 'r3', 'r4', 'r5'],
         faces=[('T1', 3, ['r0', 'r1', 'a']),
                ('A', 6, ['r1', 'r2', 'b', 'c', 'd', 'a']),
                ('F5', 5, ['r2', 'r3', 'e', 'f', 'b']),
                ('B', 6, ['r3', 'r4', 'g', 'h', 'i', 'e']),
                ('T2', 3, ['r4', 'r5', 'g'])],
         chain=['T1', 'A', 'F5', 'B', 'T2'], csizes=[3, 6, 5, 6, 3], tops=[],
         Q=['r5', 'g', 'h', 'i', 'e', 'f', 'b', 'c', 'd', 'a', 'r0']),
    dict(key=19, text='(9,3,6)', cls='S', P=['s0', 's1', 's2', 's3'],
         faces=[('F9', 9, ['s0', 's1', 't1', 'q', 'p', 'o', 'n', 'm', 'k']),
                ('T', 3, ['s1', 's2', 't1']),
                ('F6', 6, ['s2', 's3', 'w', 'x', 'q', 't1'])],
         chain=['F9', 'T', 'F6'], csizes=[9, 3, 6], tops=[],
         Q=['s3', 'w', 'x', 'q', 'p', 'o', 'n', 'm', 'k', 's0']),
    dict(key=20, text='(3,9,3,6)', cls='S', P=['u0', 'u1', 'u2', 'u3', 'u4'],
         faces=[('T3L', 3, ['u0', 'u1', 'a']),
                ('F9', 9, ['u1', 'u2', 'b', 'c', 'd', 'e', 'f', 'g', 'a']),
                ('T3M', 3, ['u2', 'u3', 'b']),
                ('F6', 6, ['u3', 'u4', 'h', 'i', 'c', 'b'])],
         chain=['T3L', 'F9', 'T3M', 'F6'], csizes=[3, 9, 3, 6], tops=[],
         Q=['u4', 'h', 'i', 'c', 'd', 'e', 'f', 'g', 'a', 'u0']),
    # ---------------- =C ----------------
    dict(key=21, text='(3,5^3)', cls='C', P=['p0', 'p1', 'p2'],
         faces=[('T', 3, ['p0', 'p1', 't']),
                ('F5', 5, ['p1', 'p2', 'a', 'b', 't']),
                ('TT', 3, ['b', 'c', 'a'])],
         chain=['T', 'F5'], csizes=[3, 5], tops=[3],
         Q=['p2', 'a', 'c', 'b', 't', 'p0']),
    dict(key=22, text='(6^3 6)', cls='C', P=['A0', 'A1', 'A2'],
         faces=[('LF', 6, ['A0', 'A1', 'T0', 'T1', 'L163', 'LM']),
                ('RF', 6, ['A1', 'A2', 'RM', 'R163', 'T2', 'T0']),
                ('TRI', 3, ['T1', 'T2', 'T0']),
                ('TOP', 6, ['TL6', 'TR6', 'R163', 'T2', 'T1', 'L163'])],
         chain=['LF', 'RF'], csizes=[6, 6], tops=[3, 6],
         Q=['A2', 'RM', 'R163', 'TR6', 'TL6', 'L163', 'LM', 'A0']),
    dict(key=23, text='(6^3 6,5)', cls='C', P=['B0', 'B1', 'B2', 'B3'],
         faces=[('LF', 6, ['B0', 'B1', 'T0', 'T1', 'L163', 'LM']),
                ('RF', 6, ['B1', 'B2', 'RM', 'R163', 'T2', 'T0']),
                ('TRI', 3, ['T1', 'T2', 'T0']),
                ('TOP', 6, ['TL', 'TR', 'R163', 'T2', 'T1', 'L163']),
                ('F5', 5, ['B2', 'B3', 'Y5m', 'Y5', 'RM'])],
         chain=['LF', 'RF', 'F5'], csizes=[6, 6, 5], tops=[3, 6],
         Q=['B3', 'Y5m', 'Y5', 'RM', 'R163', 'TR', 'TL', 'L163', 'LM', 'B0']),
    dict(key=24, text='(6^3 6,5,3)', cls='C', P=['C0', 'C1', 'C2', 'C3', 'C4'],
         faces=[('LF', 6, ['C0', 'C1', 'T0', 'T1', 'L163', 'LM']),
                ('RF', 6, ['C1', 'C2', 'RM', 'R163', 'T2', 'T0']),
                ('TRI', 3, ['T1', 'T2', 'T0']),
                ('TOP', 6, ['TL', 'TR', 'R163', 'T2', 'T1', 'L163']),
                ('F5', 5, ['C2', 'C3', 'Y', 'Z', 'RM']),
                ('T3', 3, ['C3', 'C4', 'Y'])],
         chain=['LF', 'RF', 'F5', 'T3'], csizes=[6, 6, 5, 3], tops=[3, 6],
         Q=['C4', 'Y', 'Z', 'RM', 'R163', 'TR', 'TL', 'L163', 'LM', 'C0']),
    dict(key=25, text='(6^6 5^6 6) "6656 6"', cls='C', P=['L0', 'L1', 'L2'],
         faces=[('BL', 6, ['L0', 'L1', 'M', 'K', 'J', 'N']),
                ('BR', 6, ['L1', 'L2', 'R1', 'R2', 'Kp', 'M']),
                ('M5', 5, ['K', 'G', 'Gp', 'Kp', 'M']),
                ('TM', 6, ['G', 'Gp', 'H1', 'h2', 'h1', 'H0']),
                ('LT', 6, ['TL', 'H0', 'G', 'K', 'J', 'T']),
                ('RT', 6, ['H1', 'TR', 'U', 'R2', 'Kp', 'Gp'])],
         chain=['BL', 'BR'], csizes=[6, 6], tops=[5, 6, 6, 6],
         Q=['L2', 'R1', 'R2', 'U', 'TR', 'H1', 'h2', 'h1', 'H0', 'TL', 'T', 'J', 'N', 'L0']),
    dict(key=26, text='(6^6 5^6 6) "66 56 6"', cls='C', P=['R0', 'R1', 'R2', 'R3'],
         faces=[('BL', 6, ['R0', 'R1', 'A', 'B', 'D', 'C']),
                ('M5', 5, ['R1', 'A', 'E', 'Fp', 'R2']),
                ('BR', 6, ['R2', 'R3', 'Q', 'R3p', 'H', 'Fp']),
                ('LT', 6, ['B', 'p1', 'p2', 'X', 'E', 'A']),
                ('RT', 6, ['X', 'p3', 'p4', 'H', 'Fp', 'E'])],
         chain=['BL', 'M5', 'BR'], csizes=[6, 5, 6], tops=[6, 6],
         Q=['R3', 'Q', 'R3p', 'H', 'p4', 'p3', 'X', 'p2', 'p1', 'B', 'D', 'C', 'R0']),
    dict(key=27, text='(6^3 6,6,3)', cls='C', P=['D0', 'D1', 'D2', 'D3', 'D4'],
         faces=[('LF', 6, ['D0', 'D1', 'T0', 'T1', 'L180', 'LM']),
                ('MID', 6, ['D1', 'D2', 'N303', 'R180', 'T2', 'T0']),
                ('RIGHT', 6, ['D2', 'D3', 'V303', 'W180', 'X180', 'N303']),
                ('TRI', 3, ['T1', 'T2', 'T0']),
                ('TOPC', 6, ['TL', 'TR', 'R180', 'T2', 'T1', 'L180']),
                ('T3R', 3, ['D3', 'D4', 'V303'])],
         chain=['LF', 'MID', 'RIGHT', 'T3R'], csizes=[6, 6, 6, 3], tops=[3, 6],
         Q=['D4', 'V303', 'W180', 'X180', 'N303', 'R180', 'TR', 'TL', 'L180', 'LM', 'D0']),
    dict(key=28, text='(9,3,5^3)', cls='C', P=['a0', 'a1', 'a2', 'a3'],
         faces=[('F9', 9, ['a0', 'a1', 'd', 'e', 'g', 'p', 'q', 'r', 's']),
                ('F3', 3, ['a1', 'a2', 'd']),
                ('F5', 5, ['a2', 'a3', 'f', 'e', 'd']),
                ('TT', 3, ['e', 'g', 'f'])],
         chain=['F9', 'F3', 'F5'], csizes=[9, 3, 5], tops=[3],
         Q=['a3', 'f', 'g', 'p', 'q', 'r', 's', 'a0']),
    dict(key=29, text='(3,9,3,5^3)', cls='C', P=['p0', 'p1', 'p2', 'p3', 'p4'],
         faces=[('T3L', 3, ['p0', 'p1', 'G']),
                ('F9', 9, ['p1', 'p2', 'A', 'B', 'C', 'D', 'E', 'F', 'G']),
                ('T3M', 3, ['p2', 'p3', 'A']),
                ('F5', 5, ['p3', 'p4', 'H', 'B', 'A']),
                ('TT', 3, ['B', 'C', 'H'])],
         chain=['T3L', 'F9', 'T3M', 'F5'], csizes=[3, 9, 3, 5], tops=[3],
         Q=['p4', 'H', 'C', 'D', 'E', 'F', 'G', 'p0']),
    dict(key=30, text='(5,9,3,5^3)', cls='C', P=['c0', 'c1', 'c2', 'c3', 'c4'],
         faces=[('F5L', 5, ['c0', 'c1', 'u', 'v', 'w']),
                ('F9', 9, ['c1', 'c2', 'A', 'B', 'C', 'D', 'E', 'u2', 'u']),
                ('T3M', 3, ['c2', 'c3', 'A']),
                ('F5R', 5, ['c3', 'c4', 'H', 'B', 'A']),
                ('TT', 3, ['B', 'C', 'H'])],
         chain=['F5L', 'F9', 'T3M', 'F5R'], csizes=[5, 9, 3, 5], tops=[3],
         Q=['c4', 'H', 'C', 'D', 'E', 'u2', 'u', 'v', 'w', 'c0']),
    dict(key=31, text='(5,3,9,3,5^3)', cls='C', P=['e0', 'e1', 'e2', 'e3', 'e4', 'e5'],
         faces=[('L5', 5, ['e0', 'e1', 'A', 'B', 'C']),
                ('T3a', 3, ['e1', 'e2', 'A']),
                ('F9', 9, ['e2', 'e3', 'D', 'E', 'F', 'G', 'H', 'B', 'A']),
                ('T3b', 3, ['e3', 'e4', 'D']),
                ('R5', 5, ['e4', 'e5', 'Q', 'E', 'D']),
                ('TT', 3, ['E', 'F', 'Q'])],
         chain=['L5', 'T3a', 'F9', 'T3b', 'R5'], csizes=[5, 3, 9, 3, 5], tops=[3],
         Q=['e5', 'Q', 'F', 'G', 'H', 'B', 'C', 'e0']),
    dict(key=32, text='(5^3,3,9,3,5^3)', cls='C', P=['f0', 'f1', 'f2', 'f3', 'f4', 'f5'],
         faces=[('L5', 5, ['f0', 'f1', 'A', 'B2', 'C2']),
                ('T3a', 3, ['f1', 'f2', 'A']),
                ('F9', 9, ['f2', 'f3', 'D', 'E', 'F', 'G', 'T', 'B2', 'A']),
                ('T3b', 3, ['f3', 'f4', 'D']),
                ('R5', 5, ['f4', 'f5', 'Q2', 'E', 'D']),
                ('TT', 3, ['E', 'F', 'Q2']),
                ('TL3', 3, ['C2', 'T', 'B2'])],
         chain=['L5', 'T3a', 'F9', 'T3b', 'R5'], csizes=[5, 3, 9, 3, 5], tops=[3, 3],
         Q=['f5', 'Q2', 'F', 'G', 'T', 'C2', 'f0']),
    dict(key=33, text='(9,5^3,3)', cls='C', P=['g0', 'g1', 'g2', 'g3'],
         faces=[('F9', 9, ['g0', 'g1', 'A3', 'B3', 't4', 't3', 't2', 't1', 'W3']),
                ('F5', 5, ['g1', 'g2', 'D3', 'C3', 'A3']),
                ('T3r', 3, ['g2', 'g3', 'D3']),
                ('TT', 3, ['A3', 'B3', 'C3'])],
         chain=['F9', 'F5', 'T3r'], csizes=[9, 5, 3], tops=[3],
         Q=['g3', 'D3', 'C3', 'B3', 't4', 't3', 't2', 't1', 'W3', 'g0']),
    dict(key=34, text='(3,9,5^3,3)', cls='C', P=['h0', 'h1', 'h2', 'h3', 'h4'],
         faces=[('L3', 3, ['h0', 'h1', 'a']),
                ('F9', 9, ['h1', 'h2', 'b', 'c', 'd1', 'd2', 'd3', 'e', 'a']),
                ('F5', 5, ['h2', 'h3', 'g', 'f', 'b']),
                ('TT', 3, ['c', 'f', 'b']),
                ('T3r', 3, ['h3', 'h4', 'g'])],
         chain=['L3', 'F9', 'F5', 'T3r'], csizes=[3, 9, 5, 3], tops=[3],
         Q=['h4', 'g', 'f', 'c', 'd1', 'd2', 'd3', 'e', 'a', 'h0']),
    dict(key=35, text='(5^3,3,9,5,9,3,5^3)', cls='C',
         P=['k0', 'k1', 'k2', 'k3', 'k4', 'k5', 'k6', 'k7'],
         faces=[('F5a', 5, ['k0', 'k1', 'Y1', 'Tb', 'Tc']),
                ('T3_2', 3, ['k1', 'k2', 'Y1']),
                ('F9a', 9, ['k2', 'k3', 'W1', 'W2', 'W3', 'X', 'Ta', 'Tb', 'Y1']),
                ('F5b', 5, ['k3', 'k4', 'V4', 'U4', 'W1']),
                ('F9b', 9, ['k4', 'k5', 'Z6', 'Y6', 'R6', 'A6', 'B6', 'C6', 'V4']),
                ('T3_6', 3, ['k5', 'k6', 'Z6']),
                ('F5c', 5, ['k6', 'k7', 'S6', 'Y6', 'Z6']),
                ('TL3', 3, ['Ta', 'Tb', 'Tc']),
                ('TR3', 3, ['Y6', 'R6', 'S6'])],
         chain=['F5a', 'T3_2', 'F9a', 'F5b', 'F9b', 'T3_6', 'F5c'],
         csizes=[5, 3, 9, 5, 9, 3, 5], tops=[3, 3],
         Q=['k7', 'S6', 'R6', 'A6', 'B6', 'C6', 'V4', 'U4', 'W1', 'W2', 'W3', 'X', 'Ta', 'Tc', 'k0']),
    dict(key=36, text='(6^3 6)*  [9-cap]', cls='C', P=['Z0', 'Z1', 'Z2'],
         faces=[('LF', 6, ['Z0', 'Z1', 'T0', 'T1', 'L90', 'LM']),
                ('RF', 6, ['Z1', 'Z2', 'RM', 'R90', 'T2', 'T0']),
                ('TRI', 3, ['T1', 'T2', 'T0']),
                ('C9', 9, ['L90', 'TL9', 'a', 'b', 'c', 'TR9', 'R90', 'T2', 'T1'])],
         chain=['LF', 'RF'], csizes=[6, 6], tops=[3, 9],
         Q=['Z2', 'RM', 'R90', 'TR9', 'c', 'b', 'a', 'TL9', 'L90', 'LM', 'Z0']),
]

# ---------------------------------------------------------------------------
# Text sets (section 4.1 items 1-16), appendix Omega and appendix |P|,
# keyed by the same 'key' as SPECS.  Mapping of text items to keys is
# explicit below (checked against the 36 names).
# ---------------------------------------------------------------------------
def _r(lo, hi, drop=()):
    return sorted(set(range(lo, hi + 1)) - set(drop))

TEXT_ITEM = {}
TEXT_OMEGA = {}
_TEXT_GROUPS = [
    (1, [0, 1], [1]),                       # (3)
    (2, [0, 3], [3]),                       # (5)
    (3, _r(0, 3), [2, 4]),                  # (3,5), (3,5,3)
    (4, _r(0, 4, [2]), [11, 5]),            # (3,6), (6,3,6)
    (5, _r(0, 4), [21]),                    # (3,5^3)
    (6, _r(0, 5, [2]), [8, 12]),            # (3,5,6,3), (3,6,5)
    (7, _r(0, 6, [2]), [6]),                # (6,3,6,5)
    (8, _r(0, 6), [7]),                     # (3,6,6,3)
    (9, [0, 6], [22, 23, 36]),              # (6^3 6), (6^3 6,5), (6^3 6)*
    (10, _r(0, 7, [2, 5]), [10, 15, 16, 19, 20, 30]),   # item 10/11
    (12, _r(0, 8, [5]), [13, 14, 28, 29, 31, 18, 24, 9, 33]),
    (13, _r(0, 9, [2]), [34, 32, 27]),
    (14, _r(0, 10), [17]),
    (15, _r(0, 14), [35]),
    (16, [0], [25, 26]),
]
for _item, _set, _keys in _TEXT_GROUPS:
    for _k in _keys:
        assert _k not in TEXT_ITEM, _k
        TEXT_ITEM[_k] = _item
        TEXT_OMEGA[_k] = list(_set)
assert sorted(TEXT_ITEM) == list(range(1, 37)), sorted(TEXT_ITEM)

APP_OMEGA = {
    1: [0, 1], 2: _r(0, 3), 3: [0, 3], 4: _r(0, 3), 5: _r(0, 4, [2]),
    6: _r(0, 7, [2]), 7: _r(0, 6, [2]), 8: _r(0, 5, [2]), 9: _r(0, 8, [5]),
    10: _r(0, 7, [2, 5]), 11: _r(0, 4, [2]), 12: _r(0, 5, [2]), 13: _r(0, 8, [5]),
    14: _r(0, 8, [5]), 15: _r(0, 7, [2, 5]), 16: _r(0, 7, [2, 5]), 17: _r(0, 10),
    18: _r(0, 8, [5]), 19: _r(0, 7, [2, 5]), 20: _r(0, 7, [2, 5]),
    21: _r(0, 4), 22: [0, 6], 23: [0, 6], 24: _r(0, 8, [5]), 25: [0], 26: [0],
    27: _r(0, 9, [5]), 28: _r(0, 8, [5]), 29: _r(0, 8, [5]), 30: _r(0, 7, [2, 5]),
    31: _r(0, 8, [5]), 32: _r(0, 9, [2]), 33: _r(0, 8, [5]), 34: _r(0, 9, [2]),
    35: _r(0, 14), 36: [0, 6],
}

APP_P = {1: 2, 2: 3, 3: 2, 4: 4, 5: 5, 6: 5, 7: 5, 8: 5, 9: 6, 10: 6, 11: 3,
         12: 4, 13: 5, 14: 6, 15: 5, 16: 6, 17: 8, 18: 6, 19: 4, 20: 5, 21: 3,
         22: 3, 23: 4, 24: 5, 25: 3, 26: 4, 27: 5, 28: 4, 29: 5, 30: 5, 31: 6,
         32: 6, 33: 4, 34: 5, 35: 4, 36: 3}


# ---------------------------------------------------------------------------
# Validation (Task 1 checks).  Everything except the face lists is derived.
# ---------------------------------------------------------------------------
from collections import Counter, defaultdict


def _ek(a, b):
    return frozenset((a, b))


def analyse(spec):
    """Return (failures, info) for one type spec."""
    fails = []
    P, faces, chain, Q = spec['P'], spec['faces'], spec['chain'], spec['Q']
    n = len(P)
    if len(set(P)) != n:
        fails.append('P repeats a vertex')
    if len(set(Q)) != len(Q):
        fails.append('Q repeats a vertex')
    fd = {}
    for nm, size, vs in faces:
        if nm in fd:
            fails.append('duplicate face name %s' % nm)
        fd[nm] = (size, vs)
        if len(vs) != size:
            fails.append('face %s: %d vertices but size %d' % (nm, len(vs), size))
        if len(set(vs)) != len(vs):
            fails.append('face %s repeats a vertex' % nm)
    if [fd[c][0] for c in chain] != spec['csizes']:
        fails.append('chain sizes %s != name %s' % ([fd[c][0] for c in chain], spec['csizes']))
    if sorted(fd[nm][0] for nm, _, _ in faces if nm not in chain) != sorted(spec['tops']):
        fails.append('top sizes != name')
    if len(chain) != n - 1:
        fails.append('len(chain) %d != |P|-1 = %d' % (len(chain), n - 1))
    if Q[0] != P[-1] or Q[-1] != P[0]:
        fails.append('Q does not run from P[-1] to P[0]')

    Pe = [_ek(P[i], P[i + 1]) for i in range(n - 1)]
    Qe = [_ek(Q[i], Q[i + 1]) for i in range(len(Q) - 1)]
    if len(set(Pe)) != len(Pe) or len(set(Qe)) != len(Qe):
        fails.append('repeated outer edge')
    if set(Pe) & set(Qe):
        fails.append('Q shares an edge with P')
    inc = defaultdict(list)
    for nm, size, vs in faces:
        for i in range(size):
            inc[_ek(vs[i], vs[(i + 1) % size])].append(nm)
    outer = set(Pe) | set(Qe)
    alle = set(inc) | outer
    # every edge lies on exactly two faces (internal faces + outer face O_X)
    for e in alle:
        tot = len(inc.get(e, [])) + (1 if e in outer else 0)
        if tot != 2:
            fails.append('edge %s lies on %d faces incl. outer' % (sorted(e), tot))
    # P-edges: the chain face is the unique internal face on each P-edge
    for i, e in enumerate(Pe):
        if inc.get(e, []) != [chain[i]]:
            fails.append('P-edge %d (%s,%s): internal faces %s, chain says %s'
                         % (i, P[i], P[i + 1], inc.get(e), chain[i]))
    # Q-edges: exactly one internal face each
    for e in Qe:
        if len(inc.get(e, [])) != 1:
            fails.append('Q-edge %s: internal faces %s' % (sorted(e), inc.get(e)))
    # faces meeting P: exactly the chain faces, one P-edge each
    Pset = set(Pe)
    meet = Counter()
    for nm, size, vs in faces:
        for i in range(size):
            if _ek(vs[i], vs[(i + 1) % size]) in Pset:
                meet[nm] += 1
    for nm, _, _ in faces:
        want = 1 if nm in chain else 0
        if meet[nm] != want:
            fails.append('face %s meets P in %d edges, want %d' % (nm, meet[nm], want))

    V = set(P) | set(Q)
    for nm, size, vs in faces:
        V.update(vs)
    E, F = len(alle), len(faces)
    chi = len(V) - E + F + 1
    if chi != 2:
        fails.append('Euler: V-E+F+1 = %d' % chi)

    nbr = defaultdict(set)
    for e in alle:
        a, b = tuple(e)
        nbr[a].add(b)
        nbr[b].add(a)
    bnd = set(P) | set(Q)
    corners = Counter(v for nm, size, vs in faces for v in vs)
    onb = defaultdict(list)
    for e in outer:
        a, b = tuple(e)
        onb[a].append(b)
        onb[b].append(a)
    Pend = {P[0], P[-1]}
    Pint = set(P[1:-1])
    qint_deg3 = []     # Q-interior vertices of H-degree 3 (brief said 2)
    for v in sorted(V):
        d = len(nbr[v])
        if v in Pend:
            if d != 2 or corners[v] != 1:
                fails.append('P-endpoint %s: deg %d, corners %d' % (v, d, corners[v]))
        elif v in Pint:
            if d != 3 or corners[v] != 2:
                fails.append('P-interior %s: deg %d, corners %d' % (v, d, corners[v]))
        elif v in bnd:
            if d not in (2, 3) or corners[v] != d - 1:
                fails.append('Q-vertex %s: deg %d, internal corners %d' % (v, d, corners[v]))
            if d == 3:
                qint_deg3.append(v)
        else:
            if d != 3 or corners[v] != 3:
                fails.append('interior vertex %s: deg %d, corners %d' % (v, d, corners[v]))
    # vertex links: the sectors at v (internal faces + outer face) form one cycle
    for v in sorted(V):
        pairs = []
        for nm, size, vs in faces:
            if v in vs:
                i = vs.index(v)
                pairs.append((vs[i - 1], vs[(i + 1) % size]))
        if v in bnd:
            a, b = onb[v]
            pairs.append((a, b))
        cnt2 = Counter()
        for a, b in pairs:
            cnt2[a] += 1
            cnt2[b] += 1
        if set(cnt2) != nbr[v] or any(c != 2 for c in cnt2.values()):
            fails.append('link of %s is not 2-regular' % v)
            continue
        adj = defaultdict(set)
        for a, b in pairs:
            adj[a].add(b)
            adj[b].add(a)
        start = next(iter(nbr[v]))
        seen, st = {start}, [start]
        while st:
            x = st.pop()
            for y in adj[x]:
                if y not in seen:
                    seen.add(y)
                    st.append(y)
        if seen != nbr[v]:
            fails.append('link of %s is disconnected' % v)
    info = dict(V=len(V), E=E, F=F, chi=chi, qint_deg3=qint_deg3,
                Pe=Pe, Qe=Qe, outer=outer, inc=dict(inc))
    return fails, info


# Alternative reading of (3,6,6,3,6,6,3) (test of the literal reading).  The wall
# between the two middle 6-faces is one edge m5-x (no degree-2 vertex); C and D each
# get one extra top-line vertex (cx on C, dz on D).  Adjacencies as the literal
# reading except that C and D share one edge instead of two.
VARIANT17 = dict(key=17, text='(3,6,6,3,6,6,3) flat-top variant', cls='S',
                 P=['m0', 'm1', 'm2', 'm3', 'm4', 'm5', 'm6', 'm7'],
                 faces=[('T1', 3, ['m0', 'm1', 'p']),
                        ('A', 6, ['m1', 'm2', 'q', 'r', 's', 'p']),
                        ('B', 6, ['m2', 'm3', 't', 'u', 'v', 'q']),
                        ('T2', 3, ['m3', 'm4', 't']),
                        ('C', 6, ['m4', 'm5', 'x', 'cx', 'u', 't']),
                        ('D', 6, ['m5', 'm6', 'y', 'z', 'dz', 'x']),
                        ('T3', 3, ['m6', 'm7', 'y'])],
                 chain=['T1', 'A', 'B', 'T2', 'C', 'D', 'T3'],
                 csizes=[3, 6, 6, 3, 6, 6, 3], tops=[],
                 Q=['m7', 'y', 'z', 'dz', 'x', 'cx', 'u', 'v', 'q', 'r', 's', 'p', 'm0'])


def check_all():
    out = {}
    for spec in SPECS:
        fails, info = analyse(spec)
        out[spec['key']] = (fails, info)
    return out


if __name__ == '__main__':
    res = check_all()
    bad = 0
    for spec in SPECS:
        fails, info = res[spec['key']]
        n_q3 = len(info['qint_deg3'])
        status = 'OK' if not fails else 'FAIL'
        if fails:
            bad += 1
        print('%2d %-22s |P|=%d  V=%d E=%d F=%d chi=%d  Q-int deg3=%d  %s'
              % (spec['key'], spec['text'], len(spec['P']), info['V'], info['E'],
                 info['F'], info['chi'], n_q3, status))
        for f in fails:
            print('     ', f)
    print('types checked:', len(SPECS), ' with failures:', bad)
