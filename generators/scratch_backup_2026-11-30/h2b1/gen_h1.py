# Generator for the 2.5 (1) table (case g_0 = h_1): rows (L, s, o, cycle) for the Lean file.
# The definitions below mirror Lean's `labH`, `edgesN`, `cfgEH` and `allU` exactly (Item25.lean).
EDGES_N = [(0,1),(1,2),(0,2),(0,3),(1,4),(2,5),(3,6),(6,7),(7,4),(4,8),(8,9),(9,5),
           (5,10),(10,11),(11,3)]

def labH(L, s, o, p):
    if p == 0: return 6
    if p == 1: return 3
    if p == 2: return 11
    if p == s: return 8 if o == 1 else 9
    if p == s + 1: return 9 if o == 1 else 8
    return p + 9

def cfgEH(L, s, o):
    return EDGES_N + [(labH(L, s, o, p), labH(L, s, o, (p + 1) % L)) for p in range(L)]

def allU(L, s, o, C):
    img = {labH(L, s, o, p) for p in range(L)}
    return all(a < 12 or a in img for a in C)

def cycB(E, C):
    if len(C) < 3 or len(set(C)) != len(C):
        return False
    def adj(a, b):
        return any((x == a and y == b) or (x == b and y == a) for (x, y) in E)
    for i in range(len(C) - 1):
        if not adj(C[i], C[i + 1]):
            return False
    return adj(C[-1], C[0])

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

rows = []
for L in range(5, 19):
    for s in range(3, L - 1):
        for o in (0, 1):
            E = cfgEH(L, s, o)
            C = find_cycle(E)
            assert C is not None, (L, s, o)
            assert cycB(E, C) and len(C) in (4, 8, 16) and allU(L, s, o, C), (L, s, o, C)
            rows.append((L, s, o, C))
print(len(rows), 'rows, all checked in Python')
with open('/private/tmp/claude-501/-Users-janis-klaise-git-collatz/39a370fc-91a0-42cb-9c28-f0b2dc2d6cbf/scratchpad/h2b1/certH.txt', 'w') as f:
    items = ['(%d, %d, %d, [%s])' % (L, s, o, ', '.join(str(x) for x in C)) for (L, s, o, C) in rows]
    # 4 entries per line
    lines = []
    for i in range(0, len(items), 4):
        lines.append('  ' + ', '.join(items[i:i+4]))
    f.write(',\n'.join(lines) + '\n')
print('written certH.txt')
