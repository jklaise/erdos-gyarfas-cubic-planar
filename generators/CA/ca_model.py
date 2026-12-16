"""CA audit model: [HK] integer programs with named, toggleable rows and exact integer maxima.

Every row carries a name, so the audit can drop or weaken one constraint and re-solve.
Data come from ../ip/hkip_spec.py (variant C values, the weakest consistent reading) and
../ip/smalln_cf.py (sizes 9..15, witnessed/contact-free exclusion sets).

Conventions (as in ip/build_problems.py and IP17/ip17_model.py):
  x_X = |S_X| >= 0 integer.  (13): sum p_X x_X <= |f|.
  total(f) = |f|/3 + sum g_X x_X,  g_X = u_X - p_X/3.  Claim: total(f) <= |f| - 4.
  M-row (branch A): sum_{X in Pi} M_X x_X + w*sigma <= alpha - |f| - 1
  M-row (branch B): sum_{X in Pi} M_X x_X <= alpha - |f| - 1 - w*K,  K = (alpha - |f|)//6
  sigma = x_{T6} + x_{T65} + x_{T9}.  w = 1 is the printed form; w = 6 is the proof form (E-beta).
  Split (Lemma 5.7 hypothesis |Pi_X| >= 2 of 4.5(1)):
     'none' : M-row imposed on every point (the printed IPs, no split).
     'P2'/'P1': sum_{=P} x >= 2 with the M-row  /  sum_{=P} x <= 1 with no M-row.
     'F2'/'F1': the same with =F.
"""
import sys
from fractions import Fraction as F

IPDIR = "/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/ip"
if IPDIR not in sys.path:
    sys.path.insert(0, IPDIR)
import hkip_spec as S  # noqa: E402
from lp_exact import simplex  # noqa: E402
import smalln_cf as SN  # noqa: E402

SIGMA = ["T6", "T65", "T9"]
# T54 raised worst cases (variant CR; open item O-T4): items 2, 7, 9, 17, 35.
RAISED_U = {"S5": F(4, 3), "S365": F(3), "S6365": F(13, 3), "T65": F(3), "S36563": F(14, 3)}


def alpha(f):
    return S.alpha(f)


def K_of(f):
    return (alpha(f) - f) // 6


def expand(d):
    out = {}
    for k, c in d.items():
        if k == "S3":
            for kk in ("S3a", "S3b", "S3c"):
                out[kk] = out.get(kk, 0) + c
        elif k == "S35":
            for kk in ("S35a", "S35b"):
                out[kk] = out.get(kk, 0) + c
        else:
            out[k] = out.get(k, 0) + c
    return out


def to_row(d, rhs):
    """d: name -> coefficient (aggregates allowed).  Returns (dict idx -> F, F)."""
    return ({S.IDX[k]: F(c) for k, c in expand(d).items() if c != 0}, F(rhs))


def case_rows(label):
    """Named rows of the case constraints of [HK] 5.8 (hkip_spec.case_constraints)."""
    out = []
    for (name, kind, d, rhs) in S.case_constraints(label):
        if kind == "le":
            out.append((name, to_row(d, rhs)))
        elif kind == "ge":
            out.append((name, to_row({k: -c for k, c in d.items()}, -rhs)))
        elif kind == "eq":
            out.append((name, to_row(d, rhs)))
            out.append((name, to_row({k: -c for k, c in d.items()}, -rhs)))
        else:
            raise ValueError(kind)
    return out


def mrow(f, which, branch, w, variant="C"):
    """The M-row (17) (which=17, over =P) or (18) (which=18, over =F), branch A or B."""
    a = alpha(f)
    R = a - f - 1
    K = K_of(f)
    coefs = {}
    for k in S.NAMES:
        if which == 17 and k in S.NOT_P:
            continue
        if which == 18 and k in S.NOT_F:
            continue
        m = S.m_coef(variant, k, which)
        if m:
            coefs[k] = m
    rhs = F(R)
    if branch == "A":
        for k in SIGMA:
            coefs[k] = coefs.get(k, 0) + w
    elif branch == "B":
        rhs = F(R) - w * K
    else:
        raise ValueError(branch)
    return ("M%d%s(w%d)" % (which, branch, w), to_row(coefs, rhs))


def pi_rows(which, split):
    """Split rows: returns (kind, row) with kind 'P2' (>=2) or 'P1' (<=1)."""
    members = [k for k in S.NAMES if (k not in S.NOT_P if which == "P" else k not in S.NOT_F)]
    if split.endswith("2"):
        return [("%s>=2" % which, to_row({k: -1 for k in members}, -2))]
    return [("%s<=1" % which, to_row({k: 1 for k in members}, 1))]


def objective(raised=False):
    out = {}
    for k in S.NAMES:
        u = RAISED_U[k] if (raised and k in RAISED_U) else S.u_coef("C", k)
        out[S.IDX[k]] = F(u) - F(S.p_coef(k), 3)
    return out


def cx_drop(name, r):
    """Variant CX (T13): drop the printed claims that exclude the missing Table 5.4 item 1(b) type
    S(3)^{4/3}: the rows S3c = 0 in (48) and (52), and the bound S3a+S3b+S3c <= 3 in (58)."""
    coefs, _ = r
    if name in ("(48)", "(52)") and coefs in ({S.IDX["S3c"]: F(1)}, {S.IDX["S3c"]: F(-1)}):
        return True
    if name == "(58)" and S.IDX["S3a"] in coefs and S.IDX["S3c"] in coefs:
        return True
    return False


def build(f, leaf_rows=(), which=17, w=6, split="none", branch="A", raised=False, drop=(), cx=False):
    """Assemble one IP. leaf_rows: names of case rows to include (e.g. ['(23)']).
    drop: names of rows to omit (any row name, including '(13)', 'M...', case rows).
    cx: apply variant CX (cx_drop).  Returns dict with rows (list of (name,(coefs,rhs))), obj, target, f."""
    rows = [("(13)", to_row({k: S.p_coef(k) for k in S.NAMES}, f))]
    for (name, r) in case_rows_for(leaf_rows):
        if cx and cx_drop(name, r):
            continue
        rows.append((name, r))
    if split in ("P1", "P2"):
        tag = "P"
        if split == "P2":
            rows += pi_rows(tag, split)
            rows.append(mrow(f, which, branch, w))
        else:
            rows += pi_rows(tag, split)
    elif split in ("F1", "F2"):
        if split == "F2":
            rows += pi_rows("F", split)
            rows.append(mrow(f, which, branch, w))
        else:
            rows += pi_rows("F", split)
    else:  # 'none': M-row on every point (printed IPs)
        rows.append(mrow(f, which, branch, w))
    rows = [r for r in rows if r[0] not in drop]
    return {"rows": rows, "obj": objective(raised), "target": F(2 * f, 3) - 4, "f": f,
            "n": len(S.NAMES), "which": which, "w": w, "split": split, "branch": branch,
            "leaf_rows": list(leaf_rows), "raised": raised, "drop": list(drop)}


def case_rows_for(names):
    """Pick case rows by label group. names: iterable of labels '23' or leaf labels."""
    out = []
    for lab in names:
        out += case_rows(lab)
    return out


# ---------------------------------------------------------------- exact integer maximum
def _dense(model):
    n = model["n"]
    A, b, names = [], [], []
    for (name, (coefs, rhs)) in model["rows"]:
        v = [F(0)] * n
        for j, c in coefs.items():
            v[j] = F(c)
        A.append(v)
        b.append(F(rhs))
        names.append(name)
    return A, b, names


def int_max(model, node_limit=2000000):
    """Depth-first branch and bound on exact LP bounds. Returns dict with the integer optimum."""
    n = model["n"]
    A0, b0, _ = _dense(model)
    c = [F(0)] * n
    for j, g in model["obj"].items():
        c[j] = F(g)
    best, best_x, nodes, lp0 = None, None, 0, None
    stack = [[]]
    while stack:
        extra = stack.pop()
        nodes += 1
        if nodes > node_limit:
            raise RuntimeError("node limit")
        A = A0 + [e[0] for e in extra]
        b = b0 + [e[1] for e in extra]
        res = simplex(c, A, b)
        if res["status"] == "infeas":
            continue
        val = res["value"]
        if lp0 is None:
            lp0 = val
        if best is not None and val <= best:
            continue
        x = res["x"]
        frac = None
        for j in range(n):
            if x[j].denominator != 1:
                frac = j
                break
        if frac is None:
            best, best_x = val, [int(v) for v in x]
            continue
        t = x[frac].numerator // x[frac].denominator
        up = ([F(-1) if k == frac else F(0) for k in range(n)], F(-(t + 1)))
        dn = ([F(1) if k == frac else F(0) for k in range(n)], F(t))
        if x[frac] - t >= F(1, 2):
            stack.append(extra + [up])
            stack.append(extra + [dn])
        else:
            stack.append(extra + [dn])
            stack.append(extra + [up])
    out = {"lp_g": lp0, "best_g": best, "best_x": best_x, "nodes": nodes}
    if best_x is not None:
        # independent feasibility and objective check of the incumbent
        for (name, (coefs, rhs)) in model["rows"]:
            lhs = sum(F(cc) * best_x[j] for j, cc in coefs.items())
            assert lhs <= F(rhs), ("row violated", name)
        out["check_g"] = sum(model["obj"][j] * best_x[j] for j in range(n))
        assert out["check_g"] == best
    return out


def total_of(f, g):
    return None if g is None else F(f, 3) + g


def xdict(names, x):
    return {names[j]: x[j] for j in range(len(x)) if x[j]}


def var_names():
    return list(S.NAMES)


# ---------------------------------------------------------------- sizes 9..15 (smalln_cf)
def small_instance(n, branch, mode, drop_rows=()):
    """The smalln_cf IP (witnessed/contact-free exclusion sets; M-row over =P or =F, beta = 0).
    Returns (model dict like build(), names of variables)."""
    vars_ = SN.types_for(n)
    I = SN.instance(n, branch, vars_, mode)
    names = I["names"]
    rows = []
    rows.append(("(13)", ({i: F(v["p"]) for i, v in enumerate(vars_)}, F(n))))
    if branch == "A":
        rows.append(("Pi%s<=1" % mode, ({i: F(1) for i, v in enumerate(vars_) if v[("inF" if mode == "F" else "inP")]}, F(1))))
    else:
        rows.append(("Pi%s>=2" % mode, ({i: F(-1) for i, v in enumerate(vars_) if v[("inF" if mode == "F" else "inP")]}, F(-2))))
        rows.append(("M15-n(beta=0)", ({i: F(v["M"]) for i, v in enumerate(vars_) if v[("inF" if mode == "F" else "inP")]}, F(15 - n))))
    rows = [r for r in rows if r[0] not in drop_rows]
    obj = {i: F(v["u"]) - F(v["p"], 3) for i, v in enumerate(vars_)}
    return {"rows": rows, "obj": obj, "target": F(2 * n, 3) - 4, "f": n, "n": len(names),
            "names": names, "branch": branch, "mode": mode}
