# Emit the Lean tables of item 2.7 from the same model as gen_27.py (labels lA, lN, edgesN).
import importlib.util, sys
spec = importlib.util.spec_from_file_location('g27', 'gen_27.py')
g27 = importlib.util.module_from_spec(spec); spec.loader.exec_module(g27)
rows_two = []
rows_single = {}
for j in (1, 2):
    C9 = g27.find_cycle(g27.cfg_single(j, 9))
    assert C9 is not None and g27.cycB(g27.cfg_single(j, 9), C9)
    rows_single[j] = C9
    for L0 in (5, 6, 7):
        for Lj in (5, 6, 7):
            E = g27.cfg_two(j, L0, Lj)
            C = g27.find_cycle(E)
            assert C is not None and g27.cycB(E, C)
            rows_two.append((j, L0, Lj, C))
def lst(C): return '[' + ', '.join(str(x) for x in C) + ']'
out = []
for j in (1, 2):
    items = ['(%d, %d, %s)' % (L0, Lj, lst(C)) for (jj, L0, Lj, C) in rows_two if jj == j]
    out.append('def cert27T%d : List (ℕ × ℕ × List ℕ) := [' % j)
    out.append(',\n'.join('  ' + x for x in items))
    out.append(']\n')
for j in (1, 2):
    out.append('def cert27S%d : List ℕ := %s\n' % (j, lst(rows_single[j])))
open('item27_tables.lean.txt', 'w').write('\n'.join(out))
print('written', len(rows_two), 'two-face rows')
