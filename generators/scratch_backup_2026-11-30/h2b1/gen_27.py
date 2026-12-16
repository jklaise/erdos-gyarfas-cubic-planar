# Item 2.7 configurations (base dart d0; g_0 has length L0 in 5..7; neighbour g_j, j in {1,2}).
# Walk of g_j from Dg j: positions 0,1,2 carry (8,4,7) for j=1 and (10,5,9) for j=2; positions p>=3
# carry p+20 (the neighbour's new labels). Walk of g_0: positions 0,1,2 carry (6,3,11), p>=3: p+9.
import sys
EDGES_N = [(0,1),(1,2),(0,2),(0,3),(1,4),(2,5),(3,6),(6,7),(7,4),(4,8),(8,9),(9,5),
           (5,10),(10,11),(11,3)]
S_LAB = {1: (8, 4, 7), 2: (10, 5, 9)}

def labA(p):
    if p == 0: return 6
    if p == 1: return 3
    if p == 2: return 11
    return p + 9

def labJ(j, p):
    if p < 3: return S_LAB[j][p]
    return p + 20

def cycA(L0):
    return [(labA(p), labA((p + 1) % L0)) for p in range(L0)]

def cycJ(j, L):
    return [(labJ(j, p), labJ(j, (p + 1) % L)) for p in range(L)]

def cfg_two(j, L0, Lj):
    return EDGES_N + cycA(L0) + cycJ(j, Lj)

def cfg_single(j, L):
    return EDGES_N + cycJ(j, L)

def cycB(E, C):
    if len(C) < 3 or len(set(C)) != len(C):
        return False
    def adj(a, b):
        return any((x == a and y == b) or (x == b and y == a) for (x, y) in E)
    return all(adj(C[i], C[i + 1]) for i in range(len(C) - 1)) and adj(C[-1], C[0])

def find_cycle(E, lengths=(4, 8, 16)):
    A = {}
    for a, b in E:
        A.setdefault(a, set()).add(b); A.setdefault(b, set()).add(a)
    for n in lengths:
        for start in sorted(A):
            stack = [(start, [start])]
            while stack:
                v, path = stack.pop()
                if len(path) == n:
                    if start in A[v] and path[1] < path[-1]:
                        return path
                    continue
                for w in A[v]:
                    if w > start and w not in path:
                        stack.append((w, path + [w]))
    return None

def main():
    rows_two, rows_single, bad = [], [], []
    for j in (1, 2):
        E = cfg_single(j, 9)
        C = find_cycle(E)
        if C is None: bad.append(('single', j, 9))
        else:
            assert cycB(E, C) and len(C) in (4, 8, 16)
            rows_single.append((j, 9, C))
        for L0 in (5, 6, 7):
            for Lj in (5, 6, 7):
                E = cfg_two(j, L0, Lj)
                C = find_cycle(E)
                if C is None: bad.append(('two', j, L0, Lj))
                else:
                    assert cycB(E, C) and len(C) in (4, 8, 16)
                    rows_two.append((j, L0, Lj, C))
    # triangles (3-faces) with one extra edge
    tri = {1: ([0, 3, 6, 7, 8, 4, 1, 2], (7, 8)), 2: ([1, 4, 8, 9, 10, 5, 2, 0], (9, 10))}
    for j, (C, extra) in tri.items():
        E = EDGES_N + [extra]
        assert cycB(E, C), (j, C)
    print('single rows:', rows_single)
    print('two-face rows:', len(rows_two), 'without cycle:', bad)
    print('triangle cycles checked: OK')
    if '--write' in sys.argv:
        with open('cert27.txt', 'w') as f:
            items = ['(%d, %d, %d, [%s])' % (j, L0, Lj, ', '.join(map(str, C))) for (j, L0, Lj, C) in rows_two]
            lines = ['  ' + ', '.join(items[i:i+3]) for i in range(0, len(items), 3)]
            f.write(',\n'.join(lines) + '\n')
        with open('cert27single.txt', 'w') as f:
            items = ['(%d, %d, [%s])' % (j, L, ', '.join(map(str, C))) for (j, L, C) in rows_single]
            f.write(',\n'.join('  ' + x for x in items) + '\n')
        print('written')

if __name__ == '__main__':
    main()
