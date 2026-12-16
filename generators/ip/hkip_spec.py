"""Transcription of the integer programs of [HK] Section 4 (Omega, beta, M_X) and Section 5 (IPs of
(13), (17), (18), (20)-(58), (22)), with every printed value kept next to the value that the text,
the appendix and the consistency checks force.

Source: hk.txt (pdftotext copy of Heckman-Krakovski, EJC 20(2) (2013) #P7). Line numbers below refer
to /private/tmp/.../scratchpad/hk/hk.txt. Notation: an "(a,b,c)-face" is a 3-face whose three
neighbours have lengths a, b, c (Rules (1)-(15)). Type names: X^k_j is written as in the text, e.g.
"(6 3^6)" is the type (6,3,6) whose 3-face carries the superscript 6 (appendix: "(63 6)").

Conventions used by the IPs (all integer data, all Fractions):
  p   = |P(X)|, the number of vertices of the path P(X); used in (13): |f| = |V_s| + sum p*|S_X|.
  u   = the charge bound chf(X) used in (22) (upper bound of the charge sent to f by one cluster of type X).
  M   = max Omega_X (4.1), the coefficient of |S_X| in (15)-(18).
  g   = u - p/3 : the gain of one cluster of type X in total(f) = |f|/3 + sum g*x (from (8), (13), (22)).
The claim max total(f) <= |f| - 4 is equivalent to  max sum g*x <= 2|f|/3 - 4.
"""

from fractions import Fraction as F

# Variable table. Keys are ASCII names. "cls" = memberships in [HK] 3.1 (=S, =C, =F, =P, =9, ...).
# p_text: the |P(c)| that (13) prints (after correction); p_app: |P(c)| printed in the appendix.
# M_app / M_41: max Omega from the appendix / from 4.1. c17 / c18: the coefficient printed in (17) / (18).
# u_text: the coefficient printed in (22); u_chf: the charge of 5.4 (|f| >= 17); u_app: printed appendix chf.
# Splits: S(3) = S3a + S3b + S3c (20); S(3,5) = S35a + S35b (21). For those the u values are the split values.

VARS = [
    # key, text name, cls, p_text, p_app, M_app, M_41, c17, c18, u_chf, u_text, sigma, split
    ("S3a", "(3)^{3/2}", "S,F,P", 2, 2, 1, 1, 1, 1, F(3, 2), F(3, 2), False, "S3"),
    ("S3b", "(3)^{7/5}", "S,F,P", 2, 2, 1, 1, 1, 1, F(7, 5), F(7, 5), False, "S3"),
    ("S3c", "(3)^{4/3}", "S,F,P", 2, 2, 1, 1, 1, 1, F(4, 3), F(4, 3), False, "S3"),
    ("S35a", "(3,5)^{8/3}", "S,F,P", 3, 3, 3, 3, 3, 3, F(8, 3), F(8, 3), False, "S35"),
    ("S35b", "(3,5)^{7/3}", "S,F,P", 3, 3, 3, 3, 3, 3, F(7, 3), F(7, 3), False, "S35"),
    ("S5", "(5)", "S", 2, 2, 3, 3, None, None, F(1), F(1), False, None),
    ("S35C", "(3,5^3)", "C,3C,F,P", 3, 3, 4, 4, 4, 4, F(8, 3), F(8, 3), False, None),
    ("S353", "(3,5,3)", "S,F,P", 4, 4, 3, 3, 3, 3, F(8, 3), F(8, 3), False, None),
    ("S636", "(6,3,6)", "S,F,P", 4, 5, 4, 4, 4, 4, F(10, 3), F(10, 3), False, None),
    ("S6365", "(6,3,6,5)", "S,F,P", 5, 5, 7, 6, 7, 7, F(4), F(4), False, None),
    ("S36633", "(3,6,6,3)", "S,F,P", 5, 5, 6, 6, 6, 6, F(11, 3), F(11, 3), False, None),
    ("S3563", "(3,5,6,3)", "S,F,P", 5, 5, 5, 5, 5, 5, F(4), F(4), False, None),
    ("S636633", "(6,3,6,6,3)", "S,F,P", 6, 6, 8, 8, 8, 8, F(5), F(5), False, None),
    ("S63653", "(6,3,6,5,3)", "S,F,P", 6, 6, 7, 7, 7, 7, F(16, 3), F(16, 3), False, None),
    ("S36", "(3,6)", "S,F", 3, 3, 4, 4, None, 3, F(2), F(2), False, None),
    ("T6", "(6 3^6)", "C,6C", 3, 3, 6, 6, None, None, F(2), F(2), True, None),
    ("T65", "(6 3^6,5)", "C,6C", 4, 4, 6, 6, None, None, F(8, 3), F(8, 3), True, None),
    ("T653", "(6 3^6,5,3)", "C,6C,F,P", 5, 5, 8, 8, 8, 8, F(4), F(4), False, None),
    ("T6656", "(6 5^6 6) [text: (6656 6)]", "C,5C", 3, 3, 0, 0, None, None, F(7, 6), F(7, 6), False, None),
    ("T66566", "(6 6 5^6 6) [text: (66 56 6)]", "C,5C", 4, 4, 0, 0, None, None, F(2), F(2), False, None),
    ("S365", "(3,6,5)", "S,F", 4, 4, 5, 5, None, 4, F(8, 3), F(8, 3), False, None),
    ("T663", "(6 3^6,6,3)", "C,6C,F,P", 5, 5, 9, 9, 9, 9, F(11, 3), F(11, 3), False, None),
    ("S9353", "(9,3,5,3)", "S,9,F,P", 5, 5, 8, 8, 8, 8, F(11, 3), F(3), False, None),
    ("S393953", "(3,9,3,5,3)", "S,9,F,P", 6, 6, 8, 8, 8, 8, F(29, 6), F(29, 6), False, None),
    ("S39335", "(3,9,3,5)", "S,9,F,P", 5, 5, 7, 7, 7, 7, F(25, 6), F(25, 6), False, None),
    ("S53935", "(5,3,9,3,5)", "S,9,F,P", 6, 6, 7, 7, 7, 7, F(16, 3), F(16, 3), False, None),
    ("S9335C", "(9,3,5^3)", "C,9C,9,F,P", 4, 4, 8, 8, 8, 8, F(19, 6), F(19, 6), False, None),
    ("S39335C", "(3,9,3,5^3)", "C,9C,9,F,P", 5, 5, 8, 8, 8, 8, F(13, 3), F(13, 3), False, None),
    ("S5935C", "(5,9,3,5^3)", "C,9C,9,F,P", 5, 5, 7, 7, 7, 7, F(23, 6), F(23, 6), False, None),
    ("S539335C", "(5,3,9,3,5^3)", "C,9C,9,F,P", 6, 6, 8, 8, 8, 8, F(11, 2), F(11, 2), False, None),
    ("S5C39335C", "(5^3,3,9,3,5^3)", "C,9C,9,F,P", 6, 6, 9, 9, 9, 9, F(17, 3), F(17, 3), False, None),
    ("S95C3", "(9,5^3,3)", "C,9C,9,F,P", 4, 4, 8, 8, 8, 8, F(3), F(3), False, None),
    ("S395C3", "(3,9,5^3,3)", "C,9C,9,F,P", 5, 5, 9, 9, 9, 9, F(25, 6), F(25, 6), False, None),
    ("S3663663", "(3,6,6,3,6,6,3)", "S,F,P", 8, 8, 10, 10, 10, 10, F(20, 3), F(20, 3), False, None),
    ("T9", "(6 3^9)", "C,6*C", 3, 3, 6, 6, None, None, F(5, 3), F(5, 3), True, None),
    ("S36563", "(3,6,5,6,3)", "S,F,P", 6, 6, 8, 8, 8, 8, F(13, 3), F(13, 3), False, None),
    ("S936", "(9,3,6)", "S,9,F,P", 4, 4, 7, 7, 7, 7, F(8, 3), F(8, 3), False, None),
    ("S3936", "(3,9,3,6)", "S,9,F,P", 5, 5, 7, 7, 7, 7, F(23, 6), F(23, 6), False, None),
    ("SBIG", "(5^3,3,9,5,9,3,5^3)", "C,9C,9,F,P", 8, 4, 14, 14, 14, 14, F(20, 3), F(20, 3), False, None),
]

NAMES = [v[0] for v in VARS]
IDX = {k: i for i, k in enumerate(NAMES)}
N_TYPES = len(VARS)

# Membership in the sets of [HK] 3.1 (computed from the cls column; checked in check_tables.py):
#   =P = all \ {(5), (6 3^6), (6 3^6,5), (6 3^9), (6 5^6 6), (6 6 5^6 6), (3,6), (3,6,5)}
#   =F = all \ {(5), (6 3^6), (6 3^6,5), (6 3^9), (6 5^6 6), (6 6 5^6 6)}
NOT_P = {"S5", "T6", "T65", "T9", "T6656", "T66566", "S36", "S365"}
NOT_F = {"S5", "T6", "T65", "T9", "T6656", "T66566"}
SIGMA = {"T6", "T65", "T9"}          # the three counts in beta(|f|, |S 6 3^6|, |S 6 3^6,5|, |S 6 3^9|)

# Printed values in (17) and (18) (hk.txt 1864-1883) are the columns c17 and c18 of VARS.
# Printed (22) coefficient is column u_text; item S9353 is printed as "3" inline with a stray stacked
# "2 over 3" (hk.txt 1949-1951, columns 97-100). The coefficient required by 5.4(22) and the appendix is 11/3.

# ---------------------------------------------------------------------------------------------------
# Variant definitions. C = weakest consistent reading (sound for every consistent reading of the
# typos); P = literal printed reading where it is defined; T = strongest reading (appendix values).
# For (17)/(18): the coefficient is min over candidates in C, max in T; in P the printed value.
# For (22): C takes the largest candidate (sound upper bound); P the printed value (item S9353 = 3).


def m_coef(variant, key, which):
    """Coefficient of |S_key| in (17) (which=17) or (18) (which=18) under a variant."""
    v = VARS[IDX[key]]
    printed = v[7] if which == 17 else v[8]
    if printed is None:
        return None
    if variant == "P":
        return printed
    if key == "S6365":
        # printed 7 (both (17),(18)); 4.1(7) gives [0,6]\{2}, appendix [0,7]\{2}.
        return 6 if variant == "C" else 7
    if key == "S5935C":
        # 4.1 item 10 and appendix give M = 7; the proof of 4.3 (blueprint E3) uses the sub-cluster
        # of type (9,3,5^3) with M = 8. Smaller value (7) in C and P, larger (8) in T.
        return 8 if variant == "T" else 7
    if key == "S36":
        # printed 3 in (18); 4.1(4) and appendix give M = 4.
        return 3 if variant == "C" else 4
    if key == "S365":
        # printed 4 in (18); 4.1(6) and appendix give M = 5.
        return 4 if variant == "C" else 5
    return printed


def u_coef(variant, key):
    v = VARS[IDX[key]]
    if variant == "P":
        return v[10]
    if key == "S9353":
        return F(11, 3)          # 5.4(22) and the appendix: chf = 11/3 (printed "3" is an underestimate)
    return v[9]


def p_coef(key):
    return VARS[IDX[key]][3]     # corrected |P| from (13)  (SBIG: 8; S636: 4; S53935: 6)


def gain(variant, key):
    return u_coef(variant, key) - F(p_coef(key), 3)


def alpha(f):
    a = 1
    while a <= f:
        a *= 2
    return a                      # smallest power of 2 greater than f (2^(floor(log2 f)+1))


def beta_K(f):
    return (alpha(f) - f) // 6    # beta = min(sigma, K), K = floor((alpha(f)-f)/6)


# ---------------------------------------------------------------------------------------------------
# Case constraints (23)-(58). Each entry: (label, kind, data). Kinds used by the builder:
#   ("eq", {key: coef}, rhs), ("le", {...}, rhs), ("ge", {...}, rhs)  -- linear constraints on |S_X|.
# S3 = S3a+S3b+S3c, S35 = S35a+S35b are expanded by the builder.


def case_constraints(label):
    """Return the list of (name, kind, coef-dict, rhs) for a leaf label (see LEAVES)."""
    C = []
    # (23): |f| = 19 only.
    if label == "23":
        C.append(("(23)", "le", {"S35a": 1}, 1))
    # Case 1 (24): S3a = 0 and S35a = 0 (written as |S(3)^{3/2}| + |S(3,5)^{8/3}| = 0).
    if label in ("L1.1", "L1.2"):
        C.append(("(24)", "eq", {"S3a": 1, "S35a": 1}, 0))
    if label == "L1.1":
        C.append(("(25)", "le", {"S636": 1}, 1))
    if label == "L1.2":
        C.append(("(26)", "ge", {"S636": 1}, 2))
        C.append(("(27)", "eq", {"S3b": 1}, 0))
    # Case 2 (28): S3a + S35a >= 1.
    if label.startswith("L2"):
        C.append(("(28)", "ge", {"S3a": 1, "S35a": 1}, 1))
    if label in ("L2.1.1", "L2.1.2.1", "L2.1.2.2.a", "L2.1.2.2.b", "L2.1.2.2.c"):
        C.append(("(29)", "eq", {"S35a": 1}, 0))
    if label == "L2.1.1":
        C.append(("(31)", "ge", {"S3a": 1}, 3))
        C.append(("(31)", "le", {"S3a": 1}, 4))
        C.append(("(32)", "eq", {"S35C": 1}, 0))
        C.append(("(32)", "eq", {"S636": 1}, 0))
        C.append(("(32)", "eq", {"S6365": 1}, 0))
        C.append(("(33)", "eq", {"S3b": 1}, 0))
        C.append(("(34)", "eq", {"S39335C": 1}, 0))
        C.append(("(34)", "eq", {"S539335C": 1}, 0))
        C.append(("(34)", "eq", {"S5C39335C": 1}, 0))
    if label in ("L2.1.2.1", "L2.1.2.2.a", "L2.1.2.2.b", "L2.1.2.2.c"):
        C.append(("(35)", "ge", {"S3a": 1}, 1))
        C.append(("(35)", "le", {"S3a": 1}, 2))
    if label == "L2.1.2.1":
        C.append(("(36)", "eq", {"S39335C": 1}, 0))
        C.append(("(36)", "eq", {"S539335C": 1}, 0))
        C.append(("(36)", "eq", {"S5C39335C": 1}, 0))
        C.append(("(37)", "eq", {"S35C": 1, "S3563": 1, "S636": 1}, 0))
    if label in ("L2.1.2.2.a", "L2.1.2.2.b", "L2.1.2.2.c"):
        C.append(("(39)", "eq", {"S35C": 1, "S3563": 1, "S636": 1}, 1))
    if label == "L2.1.2.2.a":
        C.append(("(40)", "eq", {"S636": 1}, 1))
    if label == "L2.1.2.2.b":
        C.append(("(41)", "eq", {"S3563": 1}, 1))
    if label == "L2.1.2.2.c":
        C.append(("(43)", "eq", {"S35C": 1}, 1))
        C.append(("(44)", "le", {"S3b": 1, "S35a": 1, "S35b": 1}, 3))
    if label == "L2.1.2.2.b":
        C.append(("(42)", "le", {"S3b": 1, "S35a": 1, "S35b": 1}, 2))
    # Case 2.2 (45)-(48)
    if label == "L2.2.1":
        C.append(("(47)", "eq", {"S35a": 1}, 2))
        for k in ("S3a", "S3b", "S3c", "S636", "S39335C", "S539335C", "S5C39335C", "S3563", "S35C"):
            C.append(("(48)", "eq", {k: 1}, 0))
    if label in ("L2.2.2.1", "L2.2.2.2.a", "L2.2.2.2.b"):
        C.append(("(49)", "eq", {"S35a": 1}, 1))
    if label == "L2.2.2.1":
        C.append(("(50)", "ge", {"S3a": 1}, 1))
        C.append(("(51)", "ge", {"S3a": 1}, 1))
        C.append(("(51)", "le", {"S3a": 1}, 2))
        for k in ("S63653", "S3b", "S3c", "S636", "S39335C", "S539335C", "S5C39335C", "S3563", "S35C"):
            C.append(("(52)", "eq", {k: 1}, 0))
    if label in ("L2.2.2.2.a", "L2.2.2.2.b"):
        C.append(("(53)", "eq", {"S3a": 1}, 0))
    if label == "L2.2.2.2.a":
        C.append(("(54)", "eq", {"S5C39335C": 1}, 0))
        C.append(("(54)", "eq", {"S539335C": 1}, 0))
        C.append(("(54)", "le", {"S63653": 1, "S3563": 1, "S636": 1, "S35C": 1}, 1))
        C.append(("(55)", "le", {"S6365": 1, "S35a": 1, "S35b": 1}, 1))
        C.append(("(55)", "le", {"S63653": 1, "S35a": 1, "S35b": 1}, 1))
        C.append(("(56)", "eq", {"S35C": 1}, 0))
    if label == "L2.2.2.2.b":
        C.append(("(57)", "ge", {"S35C": 1}, 1))
        C.append(("(58)", "le", {"S35C": 1}, 1))
        C.append(("(58)", "le", {"S3a": 1, "S3b": 1, "S3c": 1}, 3))
    return C


# Leaves: label -> which M-constraint (17) or (18) is used.
LEAVES_17_18 = [
    ("L1.1", 18), ("L1.2", 18), ("L2.1.1", 18), ("L2.1.2.1", 18),
    ("L2.1.2.2.a", 18), ("L2.1.2.2.b", 18), ("L2.1.2.2.c", 18),
    ("L2.2.1", 17), ("L2.2.2.1", 17), ("L2.2.2.2.a", 17), ("L2.2.2.2.b", 17),
]
