# Item 2.8 one-face configurations (9-faces meeting S).
# g_0 (walk labels 6, 3, 11 at positions 0,1,2; p >= 3 -> p+20): cfgS(6,3,11,9).
# h_i (walk labels (a0, a1) at positions 0, 1; p >= 2 -> p+20): edgesN + cycle with lH.
import sys
import importlib.util
spec = importlib.util.spec_from_file_location('g27', 'gen_27.py')
g27 = importlib.util.module_from_spec(spec); spec.loader.exec_module(g27)
EDGES_N = g27.EDGES_N

def lH(a0, a1, p):
    if p == 0: return a0
    if p == 1: return a1
    return p + 20

def cfgH(a0, a1, L):
    return EDGES_N + [(lH(a0, a1, p), lH(a0, a1, (p + 1) % L)) for p in range(L)]

def main():
    out = {}
    C = g27.find_cycle(g27.cfg_single(0, 9)) if False else None
    # g_0: labels (6,3,11)
    E = EDGES_N + [(p + 20 if p >= 3 else (6, 3, 11)[p], (p + 1) % 9) for p in []]
    cyc = []
    labs = [6, 3, 11] + [p + 20 for p in range(3, 9)]
    E = EDGES_N + [(labs[p], labs[(p + 1) % 9]) for p in range(9)]
    C0 = g27.find_cycle(E)
    print('g0 single (9):', C0, 'valid' if (C0 is not None and g27.cycB(E, C0)) else 'MISSING')
    out['g0'] = C0
    for (name, a0, a1) in [('h0', 7, 6), ('h1', 9, 8), ('h2', 11, 10)]:
        E = cfgH(a0, a1, 9)
        Ch = g27.find_cycle(E)
        print(name, 'single (9):', Ch, 'valid' if (Ch is not None and g27.cycB(E, Ch)) else 'MISSING')
        out[name] = Ch
    # triangle-free check: the eight-cycles are already in item 2.7 (tri1, tri2)
    if '--write' in sys.argv:
        with open('cert28.txt', 'w') as f:
            for k, v in out.items():
                f.write('%s %s\n' % (k, ' '.join(str(x) for x in v)))
        print('written')

if __name__ == '__main__':
    main()
