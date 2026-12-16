"""R10F run 38: integer points of the Lean size-10 program (R10FIP10b rows) above the threshold chStar <= 0.

Data as r10f_cert10.py (keys of the T-list at 10, 37 = key 1 without a 10-flank). Rows as R10FIP10b / exc10_of':
cap (sum pv <= 10), ITEM1 (sum five <= 1), =P split (A: count <= 1 with p511' x11 + 3 x5 <= 3, p512' x12 + 2 x5 <= 2;
B: count >= 2 with the M-row sum M <= 5), K336 (t >= 2 -> s60 = 0), K3335 (t >= 3 -> s6 = 0 and x3 = 0), S3C5
(t >= 5 -> s3c = 0). Objective sum g, g = u - pv/3. chStar <= sum g - 8/3, so the threshold for chStar <= 0 is 8/3
(for Exc10 it was 3). Prints every integer point above 8/3, then the points left with the extra row x3 + x5 <= 1.
Usage: /usr/sbin/taskpolicy -c utility /usr/bin/python3 -I r10f_ip10z.py
"""
from fractions import Fraction as F

VARS = [1, 2, 3, 4, 5, 8, 11, 12, 21, 26, 37]
NAME = {1: "S3_c", 37: "S3_a", 2: "S35", 3: "S5", 4: "S353", 5: "S636", 8: "S3563", 11: "S36", 12: "S365",
        21: "S35C", 26: "T66566"}
# j: (pv, u, t3, s60, s6, five, n3, P, M, s3c)
D = {
    1: (2, F(4, 3), 1, 0, 0, 0, 0, 1, 1, 1),
    37: (2, F(6, 5), 1, 0, 0, 0, 0, 1, 1, 0),
    2: (3, F(7, 3), 1, 0, 0, 1, 1, 1, 3, 0),
    3: (2, F(1), 0, 0, 0, 1, 2, 0, 0, 0),
    4: (4, F(8, 3), 2, 0, 0, 1, 0, 1, 3, 0),
    5: (4, F(10, 3), 1, 0, 2, 0, 2, 1, 4, 0),
    8: (5, F(4), 2, 0, 1, 1, 0, 1, 5, 0),
    11: (3, F(2), 1, 0, 1, 0, 1, 0, 0, 0),
    12: (4, F(8, 3), 1, 0, 1, 1, 1, 0, 0, 0),
    21: (3, F(8, 3), 1, 0, 0, 1, 1, 1, 4, 0),
    26: (4, F(2), 0, 2, 2, 1, 2, 0, 0, 0),
}
THR = F(8, 3)


def feasible(x):
    s = lambda k: sum(D[j][k] * x[j] for j in VARS)  # noqa: E731
    pv, t3, s60, s6, five, P, M, s3c = s(0), s(2), s(3), s(4), s(5), s(7), s(8), s(9)
    if pv > 10 or five > 1:
        return False
    if P <= 1:
        if x[11] + 3 * x[5] > 3 or x[12] + 2 * x[5] > 2:
            return False
    else:
        if M > 5:
            return False
    if t3 >= 2 and s60 != 0:
        return False
    if t3 >= 3 and (s6 != 0 or x[3] != 0):
        return False
    if t3 >= 5 and s3c != 0:
        return False
    return True


def main():
    pts = []
    x = {j: 0 for j in VARS}

    def rec(i, used):
        if i == len(VARS):
            g = sum((D[j][1] - F(D[j][0], 3)) * x[j] for j in VARS)
            if g > THR and feasible(x):
                pts.append(({NAME[j]: x[j] for j in VARS if x[j]}, g))
            return
        j = VARS[i]
        for k in range(0, (10 - used) // D[j][0] + 1):
            x[j] = k
            rec(i + 1, used + k * D[j][0])
        x[j] = 0

    rec(0, 0)
    print("points above 8/3 (chStar > 0 possible):", len(pts))
    for p, g in sorted(pts, key=lambda t: -t[1]):
        print("   ", g, p, "chStar bound", g - THR)
    left = [(p, g) for p, g in pts if not (p.get("S5", 0) >= 1 and p.get("S636", 0) >= 1)]
    print("points left with x3 + x5 <= 1:", len(left), left)


if __name__ == "__main__":
    main()
