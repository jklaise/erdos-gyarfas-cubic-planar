"""TDX E7: emit the (6,12) runs for the shortening route: o in 0..3 (nn, nm, mn, mm), K in 5..10, a in {rel mod K :
rel in -3..4}. Leaves: emit_xcert phase 2, SUB first, h22 on cluster faces only, h231..h234 on cluster faces only,
a root leaf when the initial state is refuted. Writes Lean list text `RUNS` to OUT and prints statistics."""
import importlib.util, io, contextlib, collections, sys, re
TDX = '/private/tmp/claude-501/-Users-janis-klaise-git-collatz/39a370fc-91a0-42cb-9c28-f0b2dc2d6cbf/scratchpad/tdx'
src = open(TDX + '/cost_k6.py').read().split("base = json.load")[0]
ns = {'__name__': 'k6', '__file__': TDX + '/cost_k6.py'}
exec(compile(src, 'cost_k6_head', 'exec'), ns)
cs, em, g = ns['cs'], ns['em'], ns['g']
em.PREF[0] = 'sub'
em.t22_witness = cs.t22_cluster
OO = ['nn', 'nm', 'mn', 'mm']

def tree_text(P, stats):
    st0 = g.init_state(P)
    root = em.partial_leaf(P, st0, 2)
    if root is not None:
        stats['root_' + root[0]] += 1; stats['leaves'] += 1
        return ('XCert.leaf (%s)' % root[1]) if root[0] == 'leaf' else root[1]
    stats['nodes'] += 1
    return em.emit(P, st0, 0, 2, stats)

def main():
    out_path = sys.argv[1]
    runs = []
    tot = collections.Counter()
    for o, oo in enumerate(OO):
        for K in range(5, 11):
            for a in sorted({rel % K for rel in range(-3, 5)}):
                P = em.mkP(6, 12, oo, K, a)
                stats = collections.Counter()
                t = tree_text(P, stats)
                leaves = sum(v for k, v in stats.items() if k not in ('nodes',)) - stats.get('leaves', 0) + stats.get('leaves', 0)
                order = ', '.join('(%d, %d)' % sv for sv in P.order)
                runs.append('⟨%d, %d, %d, [%s], %s⟩' % (o, K, a, order, t))
                for k, v in stats.items(): tot[k] += v
                tot['runs'] += 1
    # count leaves in the text
    text = '[\n  ' + ',\n  '.join(runs) + ']'
    kinds = collections.Counter(re.findall(r'XCert\.(leaf \(Cert\.m2|leaf \(Cert\.t3|leaf \(Cert\.l13|t1|sub1|sub|h22|h231|h232|h233|h234|t4)\b', text))
    open(out_path, 'w').write(text)
    print('runs', tot['runs'], 'stats', dict(tot))
    print('leaf kinds in text', dict(kinds), 'total leaves', sum(kinds.values()))
    # face-0 check for h22 and h23x
    bad = 0
    for m in re.finditer(r'XCert\.h22 \d+ \[([0-9, ]*)\]', text):
        if 0 in [int(x) for x in m.group(1).split(',') if x.strip()]: bad += 1
    for m in re.finditer(r'XCert\.(h231|h232) (\d+) (\d+) ', text):
        if '0' in (m.group(2), m.group(3)): bad += 1
    for m in re.finditer(r'XCert\.h233 (\d+) (\d+) (\d+) ', text):
        if '0' in m.groups(): bad += 1
    for m in re.finditer(r'XCert\.h234 \d+ (\d+) \d+ (\d+) \d+ (\d+) ', text):
        if '0' in m.groups(): bad += 1
    print('face-0 h22/h23x leaves:', bad)

if __name__ == '__main__':
    main()
