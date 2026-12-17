"""Compare rotplanar verdicts (definition of Defs.lean) with nauty planarg (planar graphs of the same input).
Usage: python3 -I -B compare.py <name> <all.g6> <rot.out> <planarg.out>"""
import sys
name, allf, rotf, plf = sys.argv[1:5]
allg = [l.strip() for l in open(allf) if l.strip() and not l.startswith('>')]
rot = {}
for l in open(rotf):
    g, v = l.split()
    rot[g] = v
pl = set(l.strip() for l in open(plf) if l.strip() and not l.startswith('>'))
agree = disagree = skipped = nplanar = skipped_planar = 0
bad = []
for g in allg:
    v = rot[g]
    p = g in pl
    nplanar += p
    if v == 'S':
        skipped += 1
        skipped_planar += p
    elif (v == 'P') == p:
        agree += 1
    else:
        disagree += 1
        bad.append((g, v, 'planar' if p else 'nonplanar'))
print('%-28s graphs %8d | planarg planar %7d | agree %8d | DISAGREE %d | skipped %d (of them planar %d)' % (
    name, len(allg), nplanar, agree, disagree, skipped, skipped_planar))
for b in bad[:10]:
    print('   MISMATCH', b)
