"""Exact (Fraction) simplex for  max c.x  s.t.  A x <= b,  x >= 0.

Returns either an optimal primal x with a dual y (y >= 0, A^T y >= c, b^T y = optimum; y_i = -r_{n+i}
from the final reduced costs), or an infeasibility certificate y (y >= 0, A^T y >= 0, b^T y < 0).
Bland's rule (no cycling). Pure Python 3.9 standard library only.
"""
from fractions import Fraction as F


def _pivot(T, basis, r, col, rhs_col):
    piv = T[r][col]
    if piv != 1:
        inv = 1 / piv
        T[r] = [x * inv for x in T[r]]
    prow = T[r]
    for i in range(len(T)):
        if i != r:
            a = T[i][col]
            if a != 0:
                Ti = T[i]
                T[i] = [x - a * y for x, y in zip(Ti, prow)]
    basis[r] = col


def _reduced(T, basis, cost, ncols):
    # reduced cost r_j = c_j - sum_i c_{basis_i} T[i][j]
    r = list(cost[:ncols])
    for i, bj in enumerate(basis):
        cb = cost[bj]
        if cb != 0:
            row = T[i]
            for j in range(ncols):
                if row[j] != 0:
                    r[j] -= cb * row[j]
    return r


def _run(T, basis, cost, ncols, allowed):
    """Maximize cost.x over the tableau (canonical form). allowed[j]: column may enter."""
    rhs = ncols
    while True:
        r = _reduced(T, basis, cost, ncols)
        enter = None
        for j in range(ncols):
            if allowed[j] and r[j] > 0:
                enter = j
                break
        if enter is None:
            return r
        # ratio test, Bland tie-break on smallest basis index
        best = None
        leave = None
        for i in range(len(T)):
            a = T[i][enter]
            if a > 0:
                ratio = T[i][rhs] / a
                if best is None or ratio < best or (ratio == best and basis[i] < basis[leave]):
                    best = ratio
                    leave = i
        if leave is None:
            raise ValueError("unbounded LP")
        _pivot(T, basis, leave, enter, rhs)


def simplex(c, A, b):
    """Solve max c.x, A x <= b, x >= 0 exactly.

    c: list of Fractions (length n); A: list of rows (length n each); b: list (length m).
    Returns dict:
      status 'opt': value, x, y   (y: dual, length m, y >= 0, A^T y >= c, b^T y == value)
      status 'infeas': y          (y >= 0, A^T y >= 0, b^T y < 0)
    """
    n = len(c)
    m = len(A)
    c = [F(x) for x in c]
    A = [[F(x) for x in row] for row in A]
    b = [F(x) for x in b]
    neg = [i for i in range(m) if b[i] < 0]
    na = len(neg)
    ncols = n + m + na
    rhs = ncols
    T = []
    basis = [0] * m
    art_of = {}
    k = 0
    for i in range(m):
        row = [F(0)] * (ncols + 1)
        if b[i] >= 0:
            for j in range(n):
                row[j] = A[i][j]
            row[n + i] = F(1)
            row[rhs] = b[i]
            basis[i] = n + i
        else:
            d = F(-1)
            for j in range(n):
                row[j] = d * A[i][j]
            row[n + i] = F(-1)                      # slack of the flipped row
            a_col = n + m + k
            row[a_col] = F(1)
            row[rhs] = -b[i]
            basis[i] = a_col
            art_of[a_col] = i
            k += 1
        T.append(row)
    allowed = [True] * ncols
    if na:
        cost1 = [F(0)] * (ncols)
        for a_col in art_of:
            cost1[a_col] = F(-1)
        _run(T, basis, cost1, ncols, allowed)
        val = sum(cost1[basis[i]] * T[i][rhs] for i in range(m))
        if val < 0:
            return _farkas(A, b)
        # drive artificial variables out of the basis (degenerate pivots)
        for i in range(m):
            if basis[i] in art_of:
                for j in range(n + m):
                    if T[i][j] != 0:
                        _pivot(T, basis, i, j, rhs)
                        break
        for a_col in art_of:
            allowed[a_col] = False
    cost2 = [F(0)] * ncols
    for j in range(n):
        cost2[j] = c[j]
    r = _run(T, basis, cost2, ncols, allowed)
    x = [F(0)] * n
    for i, bj in enumerate(basis):
        if bj < n:
            x[bj] = T[i][rhs]
    value = sum(c[j] * x[j] for j in range(n))
    y = [-r[n + i] for i in range(m)]
    return {"status": "opt", "value": value, "x": x, "y": y}


def _farkas(A, b):
    """Infeasible primal: find y >= 0 with A^T y >= 0, b^T y < 0 via the LP
    max (-b).y  s.t.  (-A^T) y <= 0,  sum_i y_i <= 1,  y >= 0  (value > 0 iff primal infeasible)."""
    m = len(A)
    n = len(A[0]) if m else 0
    rows = []
    rhs = []
    for j in range(n):
        rows.append([-A[i][j] for i in range(m)])
        rhs.append(F(0))
    rows.append([F(1)] * m)
    rhs.append(F(1))
    cc = [-x for x in b]
    res = simplex(cc, rows, rhs)
    # the primal of the Farkas LP is y itself: res["x"]
    assert res["status"] == "opt" and res["value"] > 0, "Farkas LP value must be positive"
    return {"status": "infeas", "y": res["x"]}
