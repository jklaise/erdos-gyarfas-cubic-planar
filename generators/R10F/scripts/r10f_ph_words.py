"""R10F run 115 (2026-12-11): the words of the placeholder leaves (`23 x`) of the size-17 certificates, per chunk
theorem and per prefix piece, with the template (o, gl) of each leaf. Python twin of the Lean replay `phWordsList`
and `prefixWords` (Top/R10FPh17.lean): the walk of `chkLoop` without the kill checks (records 13, 20, 21, 22 consumed
as in `chkLoop`, 23 records its task word, 12 branches on the next gap with 6, 7, 9, 10, 0).

Input: the chunk theorems `certRange F P K0 K1 NAME = true` of R10FC17c (without the 19 killed modules) and R10FC17d,
the prefix pieces `certPrefix F P K VS NAME = true` of R10FC17d, and their code lists.
Output (one JSON object per line): wd10/r10f_ph_words.jsonl with keys module, name, kind ("range" | "prefix"),
first, perm, k0, k1 (range) or k, vs (prefix), leaves = [[o, gl, w], ...] in walk order, where w is the Lean word
(a natural number, 4 bits per position, positions 0..16).
Usage: /usr/sbin/taskpolicy -c utility /usr/bin/python3 -I -B r10f_ph_words.py
"""
import ast
import glob
import json
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import r10f_arrgen_twin as T  # noqa: E402

TOP = "/Users/janis.klaise/git/collatz/erdos64/lean/Erdos64/Planar/Top/"
OUT = "/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/R10F/wd10/r10f_ph_words.jsonl"
KILLED_C = {"N%03d" % i for i in [441, 442, 443, 444, 447, 448, 449, 450, 453, 454, 455, 456, 459, 460, 462, 465,
                                  466, 467, 468]}
VALS = [6, 7, 9, 10, 0]


def orientsP(cls):
    if not cls:
        return [[]]
    rest = orientsP(cls[1:])
    opts = [True] if T.CHAIN[cls[0]] == T.CHAIN[cls[0]][::-1] else [True, False]
    return [[x] + r for r in rest for x in opts]


def tpl_list(first, perm):
    cls = [first] + perm
    G = 17 - sum(len(T.CHAIN[c]) for c in cls)
    return [(o, gl) for o in orientsP(cls) for gl in T.comps(G, len(cls))]


def build(order, ori, gl):
    """Template word (digits 0..16) and gap positions (increasing), as `build` of R10FArrGen3."""
    w = [1] * 17
    gaps = []
    p = 0
    for c, o, g in zip(order, ori, gl):
        ch = T.CHAIN[c]
        L = len(ch)
        for j, s in enumerate(ch):
            w[(p + j) if o else (p + L - 1 - j)] = s
        gaps += [(p + L + j) % 17 for j in range(g)]
        p += L + g
    return w, gaps


def word_nat(w):
    return sum(d << (4 * q) for q, d in enumerate(w))


def walk(code, i, gaps, w, leaves, tpl):
    """One task node: returns the index after its records (the order of `chkLoop`)."""
    r = code[i]
    if r == 13:
        return i + 1
    if r in (20, 22):
        return i + 3
    if r == 21:
        return i + 2 + 4 * code[i + 1]
    if r == 23:
        leaves.append([tpl[0], tpl[1], word_nat(w)])
        return i + 2
    if r == 12:
        if not gaps:
            raise ValueError("branch with no gap")
        g = gaps[0]
        i += 1
        for v in VALS:
            w2 = list(w)
            w2[g] = v
            i = walk(code, i, gaps[1:], w2, leaves, tpl)
        return i
    raise ValueError("bad record %d" % r)


def main():
    files = sorted(glob.glob(TOP + "R10FC17c/*.lean")) + sorted(glob.glob(TOP + "R10FC17d/*.lean"))
    out = open(OUT + ".tmp", "w")
    n_range = n_prefix = n_leaves = 0
    for f in files:
        sub, base = f.split("/")[-2], os.path.basename(f)[:-5]
        if sub == "R10FC17c" and base in KILLED_C:
            continue
        src = open(f).read()
        defs = dict(re.findall(r"def (\w+) : List ℕ := (\[[0-9, ]*\])", src))
        for m in re.finditer(r"theorem (\w+)_ok : certRange (\d+) (\[[0-9, ]*\]) (\d+) (\d+) (\w+) = true", src):
            name, first, perm, k0, k1 = m.group(6), int(m.group(2)), ast.literal_eval(m.group(3)), int(m.group(4)), \
                int(m.group(5))
            code = ast.literal_eval(defs[name])
            tpls = tpl_list(first, perm)[k0:k1]
            order = [first] + perm
            i = 0
            leaves = []
            for (o, gl) in tpls:
                if code[i] == 10:
                    i += 1
                elif code[i] == 11:
                    w, gaps = build(order, o, gl)
                    i = walk(code, i + 1, gaps, w, leaves, (o, gl))
                else:
                    raise ValueError("bad template record in %s" % name)
            if i != len(code):
                raise ValueError("code not consumed in %s" % name)
            out.write(json.dumps({"module": "%s.%s" % (sub, base), "name": name, "kind": "range", "first": first,
                                  "perm": perm, "k0": k0, "k1": k1, "leaves": leaves}) + "\n")
            n_range += 1
            n_leaves += len(leaves)
        for m in re.finditer(r"theorem (\w+)_ok : certPrefix (\d+) (\[[0-9, ]*\]) (\d+) (\[[0-9, ]*\]) (\w+) = true",
                             src):
            name, first, perm, k, vs = m.group(6), int(m.group(2)), ast.literal_eval(m.group(3)), int(m.group(4)), \
                ast.literal_eval(m.group(5))
            code = ast.literal_eval(defs[name])
            o, gl = tpl_list(first, perm)[k]
            w, gaps = build([first] + perm, o, gl)
            for g, v in zip(gaps, vs):
                w[g] = v
            leaves = []
            i = walk(code, 0, gaps[len(vs):], w, leaves, (o, gl))
            if i != len(code):
                raise ValueError("code not consumed in %s" % name)
            out.write(json.dumps({"module": "%s.%s" % (sub, base), "name": name, "kind": "prefix", "first": first,
                                  "perm": perm, "k": k, "vs": vs, "leaves": leaves}) + "\n")
            n_prefix += 1
            n_leaves += len(leaves)
    out.close()
    os.rename(OUT + ".tmp", OUT)
    print("range chunks:", n_range, "prefix pieces:", n_prefix, "leaves:", n_leaves)
    print("written", OUT)


if __name__ == "__main__":
    main()
