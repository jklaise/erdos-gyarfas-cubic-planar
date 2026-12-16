"""R10F run 108 (2026-12-10): which MAX patterns (records `22 s p`) the size-17 certificates use.

Reads the certificate modules R10FC17c/*.lean and R10FC17d/*.lean (code lists and the theorem heads), walks the
records of each code list (10, 11, 12, 13: one natural; 20 i r: 3; 21 n + 4n: 2 + 4n; 22 s p: 3; 23 x: 2), and counts
the MAX records by (class of slot s, pattern p). Prints the pattern entries (offset, size) of each used pattern.

Usage: /usr/sbin/taskpolicy -c utility /usr/bin/python3 -I -B r10f_max_stats.py
"""
import ast
import collections
import glob
import re

TOP = "/Users/janis.klaise/git/collatz/erdos64/lean/Erdos64/Planar/Top/"


def parse_pats():
    src = open(TOP + "R10FCert17b.lean").read()
    m = re.search(r"def maxPats : [^\n]*\n((?:  \|[^\n]*\n)+)", src)
    out = {}
    for line in m.group(1).splitlines():
        line = line.strip()
        lhs, rhs = line[1:].split("=>", 1)
        for k in lhs.split("|"):
            k = k.strip()
            if k != "_":
                out[int(k)] = ast.literal_eval(rhs.strip())
    return out


def walk(code):
    """Yield (s, p) of the MAX records of one code list."""
    i = 0
    n = len(code)
    while i < n:
        r = code[i]
        if r in (10, 11, 12, 13):
            i += 1
        elif r == 20:
            i += 3
        elif r == 21:
            i += 2 + 4 * code[i + 1]
        elif r == 22:
            yield code[i + 1], code[i + 2]
            i += 3
        elif r == 23:
            i += 2
        else:
            raise ValueError("bad record %d at %d" % (r, i))


def main():
    pats = parse_pats()
    cnt = collections.Counter()
    nfiles = 0
    for f in sorted(glob.glob(TOP + "R10FC17c/*.lean") + glob.glob(TOP + "R10FC17d/*.lean")):
        src = open(f).read()
        nfiles += 1
        defs = dict(re.findall(r"def (\w+) : List ℕ := (\[[0-9, ]*\])", src))
        for m in re.finditer(r"theorem \w+ : cert(?:Range|Prefix) (\d+) (\[[0-9, ]*\]) [^=]*? (\w+) = true", src):
            first, perm, name = int(m.group(1)), ast.literal_eval(m.group(2)), m.group(3)
            order = [first] + perm
            code = ast.literal_eval(defs[name])
            for s, p in walk(code):
                cnt[(order[s], p)] += 1
    print("files", nfiles, "MAX records", sum(cnt.values()))
    for (c, p), k in sorted(cnt.items(), key=lambda x: -x[1]):
        pat = pats[c][p]
        print("class %2d pid %2d count %7d pattern %s" % (c, p, k, [(e[0] - 8, e[1]) for e in pat]))


if __name__ == "__main__":
    main()
