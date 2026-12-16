"""R3P (12-11): count t6 r = 4 leaves in the written production certificates and test `lcF4` (every r = 4 leaf names an
f-label of the model in vs). Reads the module files only (all `decLC 0x.. len` blocks and the model's fpos).
  l9_r4count.py A:B [A2:B2 ...]   -> wd/l9/prod/r4count.jsonl {id, r4, r4bad, leaves6}"""
import sys, os, re, json, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import l9_prod as PR
MODS = '/Users/janis.klaise/git/collatz/erdos64/lean/Erdos64/Planar/L9/P'
WD = '/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/R3P/wd/l9/prod'
BLK = re.compile(r'decLC (0x[0-9a-f]+) (\d+)')


def main():
    ids = []
    for a in sys.argv[1:]:
        lo, hi = [int(x) for x in a.split(':')]
        ids += list(range(lo, hi))
    t0 = time.time()
    tot = dict(models=0, with_r4=0, r4=0, r4bad=0, models_bad=0)
    with open(os.path.join(WD, 'r4count.jsonl'), 'w') as fo:
        for mid in ids:
            fn = os.path.join(MODS, 'M%05d.lean' % mid)
            if not os.path.exists(fn):
                continue
            src = open(fn).read()
            mf = re.search(r'\n  fpos := (\[[^\n]*\])\n', src)
            fl = set(int(x) for x in re.findall(r'\((\d+), \d+\)', mf.group(1)))
            r4 = r4bad = 0
            for hx, ln in BLK.findall(src):
                st = PR.dec(int(hx, 16), int(ln))
                while st:
                    x = st.pop()
                    if x[0] == 'node':
                        st.extend(x[1])
                    elif x[0] == 't6' and x[1] == 4:
                        r4 += 1
                        if not any(v in fl for v in x[2]):
                            r4bad += 1
            tot['models'] += 1
            tot['with_r4'] += r4 > 0
            tot['r4'] += r4
            tot['r4bad'] += r4bad
            tot['models_bad'] += r4bad > 0
            fo.write(json.dumps(dict(id=mid, r4=r4, r4bad=r4bad)) + '\n')
            fo.flush()
    print('DONE', json.dumps(tot), '%.0f s' % (time.time() - t0), flush=True)


if __name__ == '__main__':
    main()
