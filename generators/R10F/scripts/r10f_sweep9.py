"""R10F: final sweep of the Step-7 Lean files (read-only: stat and grep).

For each module: the last compile output (.out) has no error line and no sorryAx; every printed axiom line is within
[propext, Classical.choice, Quot.sound] (or no axioms); the scheduler exit code is 0; the olean exists, is not older
than the source, and is not older than the olean of any direct `Erdos64.Planar.*` import.
Usage: /usr/sbin/taskpolicy -c utility /usr/bin/python3 -I r10f_sweep9.py
"""
import os
import re

BASE = "/Users/janis.klaise/git/collatz/erdos64"
SRC = BASE + "/lean/Erdos64/Planar/"
OLE = BASE + "/lean/.lake/build/lib/lean/Erdos64/Planar/"
WD = BASE + "/fullproof/lean/R10F/wd/"
CSV = ("/private/tmp/claude-501/-Users-janis-klaise-git-collatz/39a370fc-91a0-42cb-9c28-f0b2dc2d6cbf/scratchpad/"
       "s3t/survey/wd/combined_results.csv")
MODS = [("ab", "R10FTList9"), ("ac", "R10FK9RunsT"), ("ad", "R10FK9RunsA"), ("ae", "R10FK9RunsB"),
        ("ah", "R10FK9Kill"), ("aj", "R10FTrees9b"), ("ak", "R10FEnum9c"), ("al", "R10FBound9"), ("am", "R10FTop9")]
STD = {"propext", "Classical.choice", "Quot.sound"}


def main():
    exits = {}
    for line in open(CSV):
        p = line.strip().split(",")
        if p and p[0].startswith("r10f_"):
            exits[p[0]] = p[1]
    ok_all = True
    for tag, m in MODS:
        out = WD + "r10f_%s_%s.out" % (tag, m)
        txt = open(out).read()
        errs = len(re.findall(r": error", txt))
        sorry = txt.count("sorryAx")
        ax_lines = re.findall(r"depends on axioms: \[([^\]]*)\]", txt)
        bad_ax = [a for a in ax_lines if not set(x.strip() for x in a.split(",")) <= STD]
        noax = txt.count("does not depend on any axioms")
        src = SRC + "Top/%s.lean" % m
        ole = OLE + "Top/%s.olean" % m
        to = os.path.getmtime(ole)
        ts = os.path.getmtime(src)
        newer_imports = []
        for imp in re.findall(r"^public import Erdos64\.Planar\.(\S+)", open(src).read(), re.M):
            io = OLE + imp.replace(".", "/") + ".olean"
            if not os.path.exists(io) or os.path.getmtime(io) > to:
                newer_imports.append(imp)
        ex = exits.get("r10f_%s_%s" % (tag, m))
        ok = errs == 0 and sorry == 0 and not bad_ax and ex == "0" and to >= ts and not newer_imports
        ok_all &= ok
        print("%-12s exit %s errors %d sorryAx %d axiom lines %d (+%d none) bad %d olean>=src %s newer imports %s -> %s"
              % (m, ex, errs, sorry, len(ax_lines), noax, len(bad_ax), to >= ts, newer_imports or "none",
                 "OK" if ok else "CHECK"))
    print("ALL OK" if ok_all else "NOT ALL OK")


if __name__ == "__main__":
    main()
