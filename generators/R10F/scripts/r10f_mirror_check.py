"""R10F run 107 (2026-12-10): mirror symmetry of the classes that the certificate checker lists with the forward
orientation only (R10FCert17b.orientsP: `palin c` = palindromic chain sizes).

For each class with palindromic chain sizes, check:
  (1) S17B's mirror_automorphism(key) (copy in R10F/s17b_copy) is not None;
  (2) the checker tables are mirror-symmetric: arcL = arcR, no flank constraint fl2 (flankKind 4/5), typeAdj closed
      under the index reversal i -> L-1-i, and the MAX pattern list closed under the mirror e -> (2*8 + L - 1 - e.1)
      (offset o = e.1 - 8 maps to L - 1 - o);
  (3) the points of the 120-point list that contain the class.
Tables are parsed from the Lean sources (R10FArrGen3.lean, R10FCert17b.lean).

Usage: /usr/sbin/taskpolicy -c utility /usr/bin/python3 -I -B r10f_mirror_check.py
"""
import ast
import json
import re
import sys

BASE = "/Users/janis.klaise/git/collatz/erdos64"
TOP = BASE + "/lean/Erdos64/Planar/Top/"
R10F = BASE + "/fullproof/lean/R10F/"
sys.path.insert(0, R10F + "s17b_copy")
import s17b_common as C  # noqa: E402

NAMES = ["S3a", "S3b", "S3c", "S35a", "S35b", "S5", "S35C", "S353", "S636", "S6365", "S3563", "S63653", "S36",
         "S53935", "T66566", "S365", "S36633", "S39335", "S539335C", "S5C39335C", "S636633", "T653", "T6656"]


def parse_table(src, name, default):
    """Parse a Lean `def name : ℕ → T | a | b => v ...` table into a dict code -> python value."""
    m = re.search(r"def %s : [^\n]*\n((?:  \|[^\n]*\n)+)" % name, src)
    assert m, name
    out = {}
    for line in m.group(1).splitlines():
        line = line.strip()
        if not line.startswith("|"):
            continue
        lhs, rhs = line[1:].split("=>", 1)
        keys = [k.strip() for k in lhs.split("|")]
        val = ast.literal_eval(rhs.strip()) if rhs.strip() not in ("[]",) else []
        for k in keys:
            out[k] = val
    d = {}
    for c in range(23):
        d[c] = out.get(str(c), out.get("_", default))
    return d


def main():
    g3 = open(TOP + "R10FArrGen3.lean").read()
    cb = open(TOP + "R10FCert17b.lean").read()
    chain = parse_table(g3, "chainOf", [])
    arcL = parse_table(g3, "arcL", [])
    arcR = parse_table(g3, "arcR", [])
    fk = parse_table(g3, "flankKind", 0)
    ce = parse_table(g3, "ceOf", 0)
    tadj = parse_table(cb, "typeAdj", [])
    pats = parse_table(cb, "maxPats", [])
    pts = json.load(open(R10F + "wd9/r10f_s17_pts120.json"))["pts120"]
    bad = []
    for c in range(23):
        ch = chain[c]
        if ch != list(reversed(ch)):
            continue
        name = NAMES[c]
        key = C.CLASS_KEY[name]
        L = len(ch)
        aut = C.mirror_automorphism(key)
        sym_arc = arcL[c] == arcR[c]
        no_fl2 = fk[c] not in (4, 5)
        ta = set(tuple(sorted(e)) for e in tadj[c])
        ta_m = set(tuple(sorted((L - 1 - a, L - 1 - b))) for a, b in tadj[c])
        sym_ta = ta == ta_m
        ps = [tuple(sorted(tuple(e) for e in p)) for p in pats[c]]
        ps_m = [tuple(sorted((16 + L - 1 - e[0], e[1]) for e in p)) for p in pats[c]]
        sym_pat = set(ps) == set(ps_m)
        npts = sum(1 for p in pts if name in p)
        ok = aut is not None and sym_arc and no_fl2 and sym_ta and sym_pat
        print("class %2d %-10s key %2d chain %-16s aut %-5s arcL %-8s arcR %-8s fl %d ce %d typeAdj_sym %-5s "
              "maxPats_sym %-5s (%d pats) points %3d  %s"
              % (c, name, key, ch, aut is not None, arcL[c], arcR[c], fk[c], ce[c], sym_ta, sym_pat, len(ps), npts,
                 "OK" if ok else "NOT SYMMETRIC"))
        if not ok:
            bad.append((c, name, npts))
    print("not symmetric:", bad)


if __name__ == "__main__":
    main()
