import re, sys
BP = '/Users/janis.klaise/git/collatz/erdos64/BLUEPRINT_HK_S2_2026-11-29.md'
text = open(BP, encoding='utf-8').read().splitlines()
ROW = re.compile(r'^\s+([a-z]\d\d?)\s+l=(\d+): (.+?)\s+\(\|A\| = (\d+), cycle (\d+)\)\s*$')
def code(name):
    if name[0] == 'x': return int(name[1:]) - 1
    if name[0] == 'y': return 4 + int(name[1:])
    if name[0] == 'p': i, j = int(name[1]), int(name[2]); return 10 + 2*(i-1) + (j-1)
    raise ValueError(name)
def parse(start_marker, end_marker):
    s = next(k for k, l in enumerate(text) if start_marker in l)
    e = next(k for k in range(s, len(text)) if end_marker in text[k])
    rows = []
    for l in text[s:e]:
        m = ROW.match(l)
        if m:
            v, lval, path, alen, cyc = m.group(1), int(m.group(2)), m.group(3).split(), int(m.group(4)), int(m.group(5))
            rows.append((code(v), lval, [code(p) for p in path], int(alen), int(cyc), v, path))
    return rows
t214 = parse("Certificate TABLE' (v, l", "Tag: PROVED.")
t215 = parse("Certificate TABLE (v, l", "Tag: PROVED.")
print(len(t214), len(t215))
# sanity in Python: consecutive adjacency and cycle length
def edges(rowset):
    E = set()
    for (a,b) in rowset: E.add((a,b)); E.add((b,a))
    return E
S_p = []
for x in range(5): S_p.append((x, (x+1) % 5))
for x in range(5): S_p.append((x, 5+x))
for j in range(2,6):
    yj = 4+j; yn = 4 + (j % 5 + 1)
    p1 = 10+2*(j-1); p2 = p1+1
    S_p += [(yj,p1),(p1,p2),(p2,yn)]
S = []
for x in range(5): S.append((x, (x+1) % 5))
for x in range(5): S.append((x, 5+x))
for j in range(1,6):
    yj = 4+j; yn = 4 + (j % 5 + 1)
    p1 = 10+2*(j-1); p2 = p1+1
    S += [(yj,p1),(p1,p2),(p2,yn)]
E_p = edges(S_p); E = edges(S)
print('edges S\'', len(S_p), 'edges S', len(S))
bad = []
for (v,l,A,alen,cyc,vn,pn) in t214:
    ok = all((A[i],A[i+1]) in E_p for i in range(len(A)-1)) and len(set(A))==len(A) and A[0]==v and A[-1]==code('y1') and len(A)-1==alen and l+alen==cyc
    if not ok: bad.append(('214',vn,l,pn))
for (v,l,A,alen,cyc,vn,pn) in t215:
    ok = all((A[i],A[i+1]) in E for i in range(len(A)-1)) and len(set(A))==len(A) and A[0]==v and A[-1]==code('p11') and len(A)-1==alen and l+alen==cyc
    if not ok: bad.append(('215',vn,l,pn))
print('python-check failures:', bad)
def lean_list(xs): return '[' + ', '.join(str(x) for x in xs) + ']'
def gen(name, rows, edgelist, base, keyset, desc):
    lines = []
    lines.append(f'/-- {desc} Each row is `(v, l, A)`: `A` is a path of the abstract graph from `v` to the base `{base}`,'
                 f' and `l + (|A| - 1) ∈ {{4, 8, 16}}`. -/')
    lines.append(f'def {name} : List (ℕ × ℕ × List ℕ) :=')
    body = []
    for (v,l,A,alen,cyc,vn,pn) in rows:
        body.append(f'  ({v}, {l}, {lean_list(A)})')
    lines.append('  [' + ',\n   '.join(b.strip() for b in body) + ']')
    lines.append('')
    return '\n'.join(lines)
out = {}
out['214'] = (t214, S_p)
out['215'] = (t215, S)
import json
json.dump({'t214': [[r[0],r[1],r[2],r[5],r[6]] for r in t214], 't215': [[r[0],r[1],r[2],r[5],r[6]] for r in t215],
           'S_p': S_p, 'S': S}, open(sys.argv[1], 'w'))
print('dumped')
