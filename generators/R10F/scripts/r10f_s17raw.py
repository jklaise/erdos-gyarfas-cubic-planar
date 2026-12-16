"""R10F Step 11 (run 92): the raw candidate count of the arrangement generator per point (arithmetic only).

Per point of S17B (118 points; s17b_stage3_summary.json for the point types and S17B's arrangement counts;
s17b_enum.jsonl.gz for one arrangement string per point, to read the chain length of every type and the gap count):
  raw = (cyclic orders of the cluster multiset, (k-1)! / prod(mult!)) x 2^(non-palindromic clusters)
        x C(G - 1, k - 1) (gap lengths >= 1) x 5^G (gap classes 6, 7, 9, 10, B),
with k clusters and G = 17 - (chain faces) gap faces. No restriction rule is applied (an upper bound for a plain
generator). Compares with S17B's distinct arrangements (sum of first kills per point).
Usage: /usr/sbin/taskpolicy -c utility /usr/bin/python3 -I -B r10f_s17raw.py
"""
import collections
import gzip
import json
from math import comb, factorial

B = "/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/S17B/"
TOOLS = ("MAX", "RUN", "FAM", "RUNL", "FAM2", "NC", "F4", "F4b", "none")


def main():
    summ = json.load(open(B + "s17b_stage3_summary.json"))
    arrs = {r["i"]: sum(r.get(t, 0) for t in TOOLS) for r in summ["rows"]}
    xs = {r["i"]: r["x"] for r in summ["rows"]}
    one = {}
    with gzip.open(B + "s17b_enum.jsonl.gz", "rt") as fh:
        for ln in fh:
            r = json.loads(ln)
            i = r.get("i")
            if i is None or i in one:
                continue
            a = r.get("arr") or r.get("arrangement") or r.get("s") or None
            if a is None:
                for v in r.values():
                    if isinstance(v, list) and v and isinstance(v[0], str):
                        a = v[0]
                        break
                    if isinstance(v, str) and "/" in v:
                        a = v
                        break
            if a is not None:
                one[i] = a
    if not one:
        with gzip.open(B + "s17b_enum.jsonl.gz", "rt") as fh:
            print("enum format:", fh.readline()[:400])
        return
    tot_raw = 0
    tot_arr = 0
    worst = []
    for i, x in sorted(xs.items()):
        if i not in one:
            continue
        tok = one[i].split()
        G = sum(1 for t in tok if t.startswith("g/"))
        per = collections.Counter(t.split("/")[0] for t in tok if not t.startswith("g/"))
        k = sum(x.values())
        den = 1
        for v in x.values():
            den *= factorial(v)
        cyc = factorial(k - 1) / den          # cyclic orders up to rotation (no symmetry assumed)
        ori = 0
        seqs = collections.defaultdict(list)
        for t in tok:
            if not t.startswith("g/"):
                nm, s = t.split("/")
                seqs[nm].append(s)
        for nm, m in x.items():
            L = len(seqs[nm]) // m if m else 0
            s = seqs[nm][:L]
            if s != s[::-1]:
                ori += m
        raw = cyc * (2 ** ori) * comb(G - 1, k - 1) * 5 ** G
        tot_raw += raw
        tot_arr += arrs[i]
        worst.append((raw, i, k, G, arrs[i]))
    worst.sort(reverse=True)
    print("points %d | raw candidates %.4g | S17B distinct arrangements %d | ratio %.1f"
          % (len(worst), tot_raw, tot_arr, tot_raw / max(1, tot_arr)))
    print("largest raw counts (raw, point, k, G, S17B arrangements):", worst[:8])


if __name__ == "__main__":
    main()
