"""R10F run 69 (read-only checks after the advisor review).
(a) CA name -> key -> em.T rows: rows + 1 = p_text of hkip_spec for every CA name used at 17.
(b) Room per key at 9 with the 26 BUILT pairs and the star rows (largest rise of u9 of one key that keeps every
    unkilled count vector at sum g <= 2), and the tight vectors that contain T6.
"""
import sys
from fractions import Fraction as F

OUT = sys.argv[1] if len(sys.argv) > 1 else None
sys.path.insert(0, "/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/ip")
sys.path.insert(0, "/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/R10F/scripts")
import hkip_spec as S  # noqa: E402
import r10f_enum9gen as E  # noqa: E402

R3P = "/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/R3P/scripts/r3p_gen.py"
_argv = list(sys.argv)
sys.argv = ["x"]
src = open(R3P).read()
exec(src.rsplit("if __name__ == " + chr(39) + "__main__" + chr(39) + ":", 1)[0])
sys.argv = _argv

NAME_KEY = {"S3a": 1, "S3b": 1, "S3c": 1, "S35a": 2, "S35b": 2, "S5": 3, "S35C": 21, "S353": 4, "S636": 5,
            "S6365": 6, "S36633": 7, "S3563": 8, "S636633": 9, "S63653": 10, "S36": 11, "T6": 22, "T65": 23,
            "T653": 24, "T6656": 25, "T66566": 26, "S365": 12, "T663": 27, "S9353": 13, "S393953": 14,
            "S39335": 15, "S53935": 16, "S9335C": 28, "S39335C": 29, "S5935C": 30, "S539335C": 31,
            "S5C39335C": 32, "S95C3": 33, "S395C3": 34, "S3663663": 17, "T9": 36, "S36563": 18, "S936": 19,
            "S3936": 20, "SBIG": 35}
bad = []
for v in S.VARS:
    nm, p_text = v[0], v[3]
    k = NAME_KEY[nm]
    t = em.T[k]
    nrows = len(t["rows"])
    npath = len(t["path"])
    if nrows + 1 != p_text or npath != p_text:
        bad.append((nm, k, "rows", nrows, "path", npath, "p_text", p_text, "p_app", v[4]))
print("(a) CA names:", len(S.VARS), "mapping mismatches (rows + 1 or path vs p_text):", bad)

# (b) room per key with the 26 built pairs
vs = E.vectors()
G = {k: F(E.G3[k], 3) for k in E.KEYS}
keep = [a for a in vs if E.kill_ok(a) and E.star_ok(a)]
print("(b) unkilled vectors (26 pairs + stars):", len(keep), "max sum g:", max(sum(G[k] * a[k] for k in a) for a in keep))
for k in E.KEYS:
    rooms = [(F(2) - sum(G[j] * a[j] for j in a)) / a[k] for a in keep if a.get(k, 0) > 0]
    print("   key", k, "room", min(rooms) if rooms else "no vector")
tight = [a for a in keep if sum(G[k] * a[k] for k in a) == 2]
print("   tight vectors:", len(tight))
for a in tight:
    print("     ", {k: v for k, v in a.items() if v})
