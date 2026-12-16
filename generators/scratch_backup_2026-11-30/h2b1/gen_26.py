# Item 2.6 configurations: g_0 (walk from Dg 0: positions 0,1,2 = 6,3,11) and g_1 (walk from Dg 1:
# positions 0,1,2 = 8,4,7), of lengths L0, L1 in 5..7, sharing one edge: positions (k, k+1) of g_0
# and (m+1, m) of g_1 (crosswise, since the two faces traverse the edge in opposite directions).
# Labels: S labels < 12; positions p >= 3 of g_0 carry p + 9; positions p >= 3 of g_1 carry p + 20,
# except the two shared positions m, m+1 which carry k + 10 (= position k+1 of g_0) and k + 9.
import sys
EDGES_N = [(0,1),(1,2),(0,2),(0,3),(1,4),(2,5),(3,6),(6,7),(7,4),(4,8),(8,9),(9,5),
           (5,10),(10,11),(11,3)]

def labA(L0, p):
    if p == 0: return 6
    if p == 1: return 3
    if p == 2: return 11
    return p + 9

def labB(L1, k, m, p):
    if p == 0: return 8
    if p == 1: return 4
    if p == 2: return 7
    if p == m: return k + 10      # fvert D1 m = fvert D0 (k+1)
    if p == m + 1: return k + 9   # fvert D1 (m+1) = fvert D0 k
    return p + 20

def cfg(L0, L1, k, m):
    E = list(EDGES_N)
    for p in range(L0):
        E.append((labA(L0, p), labA(L0, (p + 1) % L0)))
    for p in range(L1):
        E.append((labB(L1, k, m, p), labB(L1, k, m, (p + 1) % L1)))
    return E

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
    rows = []
    bad = []
    for L0 in range(5, 8):
        for L1 in range(5, 8):
            for k in range(3, L0 - 1):        # 3 <= k, k+1 <= L0 - 1
                for m in range(3, L1 - 1):    # 3 <= m, m+1 <= L1 - 1
                    E = cfg(L0, L1, k, m)
                    # the labels of the two cycles must be distinct vertices: the identification
                    # labB(m) = labA(k+1), labB(m+1) = labA(k) is the only one
                    C = find_cycle(E)
                    if C is None:
                        bad.append((L0, L1, k, m))
                    else:
                        rows.append((L0, L1, k, m, C))
    print('configurations:', len(rows) + len(bad), 'with cycle:', len(rows), 'without:', bad)
    if '--write' in sys.argv:
        with open('/private/tmp/claude-501/-Users-janis-klaise-git-collatz/39a370fc-91a0-42cb-9c28-f0b2dc2d6cbf/scratchpad/h2b1/cert26.txt', 'w') as f:
            items = ['(%d, %d, %d, %d, [%s])' % (a, b, c, d, ', '.join(str(x) for x in C)) for (a, b, c, d, C) in rows]
            lines = []
            for i in range(0, len(items), 3):
                lines.append('  ' + ', '.join(items[i:i+3]))
            f.write(',\n'.join(lines) + '\n')
        print('written')

if __name__ == '__main__':
    main()
