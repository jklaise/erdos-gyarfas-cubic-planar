"""R10F Step 9 (run 79): control. S17R's row functions (read-only import) on ALL points of CA's no-case IP at 17
(w = 6: 613, w = 0: 1,654), to reproduce S17R's figures 187 (R1+R5+R35), 118 (MX), 62 (detours) at w = 6 and 772 at
w = 0. Run with python3 -I -B (no bytecode files in other folders).
Usage: /usr/sbin/taskpolicy -c utility /usr/bin/python3 -I -B r10f_s17ctrl.py
"""
import sys
from fractions import Fraction as F

CA = "/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/CA"
_argv = list(sys.argv)
sys.argv = ["x"]
sys.path.insert(0, CA)
sys.path.insert(0, "/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/S17R")
import ca_model as M  # noqa: E402
import enum_points as EP  # noqa: E402
import rows17 as R  # noqa: E402
import rows17b as RB  # noqa: E402
import rows17c as RC  # noqa: E402
sys.argv = _argv
R.TD = R.type_data()

for w in (6, 0):
    mm = M.build(17, [], which=18, w=w, split="F2", branch="A", cx=True)
    rows = [(nm, {j: F(c) for j, c in co.items()}, F(b)) for (nm, (co, b)) in mm["rows"]]
    m = {"f": 17, "names": list(M.S.NAMES), "rows": rows, "obj": mm["obj"], "n": len(M.S.NAMES)}
    pts = [{k: v for k, v in p["x"].items() if v} for p in EP.enumerate_points(m, 17)["points"]]
    a = [x for x in pts if not R.rows_ok(x)]
    b = [x for x in a if RB.r1_assign(x, mx=False)]
    c = [x for x in b if RB.r1_assign(x, mx=True)]
    d = [x for x in c if RC.killed(x) is None]
    print("w = %d: points %d | after R1+R5+R35 (linear) %d | after R1 assignment %d | after MX %d | after detours %d"
          % (w, len(pts), len(a), len(b), len(c), len(d)), flush=True)
