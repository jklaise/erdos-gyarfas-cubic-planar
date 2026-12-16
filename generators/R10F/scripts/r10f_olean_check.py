"""R10F (2026-12-11, after the laptop restart): for every R10F Lean module (Top/R10F*.lean and the R10F
subfolders), report whether the olean exists and is newer than the source, and the last .out file of the module
in R10F/wd with its error count. Prints the modules that need a new compile."""
import glob
import os

BASE = "/Users/janis.klaise/git/collatz/erdos64"
TOP = BASE + "/lean/Erdos64/Planar/Top/"
OLE = BASE + "/lean/.lake/build/lib/lean/Erdos64/Planar/Top/"
WD = BASE + "/fullproof/lean/R10F/wd/"
FAILED_DRAFTS = {"R10FWordA", "R10FWordB", "R10FMax6p2B", "R10FX20Cl", "R10FBound11", "R10FEnum9", "R10FEnum9b",
                 "R10FTrees9", "R10FT9Tab", "R10FT9Win", "R10FArrGen", "R10FArrGen2", "R10FArrGen3b", "R10FC17b",
                 "R10FC17"}
# the 19 modules of R10FC17c killed at 4.5 GB, replaced by R10FC17d (memo section 23)
KILLED_C = {"N%03d" % i for i in [441, 442, 443, 444, 447, 448, 449, 450, 453, 454, 455, 456, 459, 460, 462, 465, 466,
                                  467, 468]}

srcs = sorted(glob.glob(TOP + "R10F*.lean") + glob.glob(TOP + "R10F*/*.lean") + glob.glob(TOP + "R10F*/*/*.lean"))
outs = glob.glob(WD + "*.out")
need = []
n_ok = 0
for s in srcs:
    rel = s[len(TOP):-5]
    mod = rel.replace("/", ".")
    top = rel.split("/")[0]
    o = OLE + rel + ".olean"
    st = os.path.getmtime(s)
    has = os.path.exists(o)
    newer = has and os.path.getmtime(o) >= st
    base = rel.split("/")[-1]
    mine = [x for x in outs if x.endswith("_" + base + ".out") or x.endswith("_" + mod + ".out")]
    last = max(mine, key=os.path.getmtime) if mine else None
    nerr = None
    if last:
        txt = open(last, errors="replace").read()
        nerr = txt.count("error")
    killed = top in FAILED_DRAFTS or base in FAILED_DRAFTS or (top == "R10FC17c" and base in KILLED_C)
    if killed:
        continue
    if not newer:
        need.append((rel, "olean missing" if not has else "olean older than source", last and os.path.basename(last), nerr))
    else:
        n_ok += 1
print("modules with a fresh olean:", n_ok)
print("modules that need a compile:", len(need))
for x in need:
    print(" ", x)
