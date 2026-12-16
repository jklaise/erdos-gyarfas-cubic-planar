"""TDX E6: rerun the row-only runs with K <= 6 with h231..h234 restricted to cluster faces (index >= 1)."""
import importlib.util, json, collections, sys, time
TDX = '/private/tmp/claude-501/-Users-janis-klaise-git-collatz/39a370fc-91a0-42cb-9c28-f0b2dc2d6cbf/scratchpad/tdx'
spec = importlib.util.spec_from_file_location('cs', TDX + '/cost_sample.py')
cs = importlib.util.module_from_spec(spec); spec.loader.exec_module(cs)
em, g = cs.em, cs.g
orig = dict(t23=em.find_t23, t233=em.find_t233, t234=em.find_t234)
used0 = collections.Counter()

def find_t23_c(P, st, n):
    nf = len(P.faces)
    E = []
    for i in range(nf):
        d = {}
        for p in range(len(P.faces[i][1])):
            e = em.edge_at_py(P, st, i, p)
            if e is not None and e[0] != e[1]:
                d.setdefault(frozenset(e), p)
        E.append(d)
    for i in range(1, nf):
        if len(P.faces[i][1]) != n: continue
        for j in range(i + 1, nf):
            if len(P.faces[j][1]) != n or not g.distinct(P, i, j): continue
            common = sorted(sorted(e) for e in (set(E[i]) & set(E[j])))
            if common:
                e = frozenset(common[0])
                return (i, j, E[i][e], E[j][e])
    return None

def find_t234_c(P, st):
    nf = len(P.faces)
    labsl = [em.labs(P, st, i) for i in range(nf)]
    verts = sorted(set(l for lab in labsl[1:] for l in lab if l is not None))
    for x in verts:
        pick = {}
        for i in range(1, nf):
            n = len(P.faces[i][1])
            if n in (3, 5, 6) and n not in pick and x in labsl[i]:
                pick[n] = (i, labsl[i].index(x))
        if all(k in pick for k in (3, 5, 6)):
            return (x, pick[3][0], pick[3][1], pick[5][0], pick[5][1], pick[6][0], pick[6][1])
    return None

def find_t233_c(P, st):
    nf = len(P.faces)
    E = []
    for i in range(nf):
        d = {}
        for p in range(len(P.faces[i][1])):
            e = em.edge_at_py(P, st, i, p)
            if e is not None and e[0] != e[1]:
                d.setdefault(frozenset(e), p)
        E.append(d)
    for f in range(1, nf):
        if len(P.faces[f][1]) != 6: continue
        adj3 = [h for h in range(1, nf) if len(P.faces[h][1]) == 3 and set(E[f]) & set(E[h])]
        for x_i, a_ in enumerate(adj3):
            for b_ in adj3[x_i + 1:]:
                if not g.distinct(P, a_, b_): continue
                ea = sorted(set(E[f]) & set(E[a_]), key=lambda z: sorted(z))[0]
                eb = sorted(set(E[f]) & set(E[b_]), key=lambda z: sorted(z))[0]
                return (f, a_, b_, E[f][ea], E[a_][ea], E[f][eb], E[b_][eb])
    return None

em.find_t23, em.find_t233, em.find_t234 = find_t23_c, find_t233_c, find_t234_c
base = json.load(open(TDX + '/cs_rowA.json')); base.update(json.load(open(TDX + '/cs_rowB.json')))
tot_b, tot_n = collections.Counter(), collections.Counter()
changed_runs = 0; new_unclosed = collections.Counter(); changed_examples = []
t0 = time.time()
for key, v in base.items():
    k1, k2 = map(int, key.split(','))
    for (oo, K, a, rel, stb) in v['per']:
        if K > 6: continue
        stn = cs.run(k1, k2, oo, K, a, time.time() + 60)
        tot_b['runs'] += 1; tot_n['runs'] += 1
        for kk in ('leaves', 'unclosed', 'root_runs_flag'):
            pass
        tot_b['leaves'] += stb.get('leaves', 0); tot_n['leaves'] += stn.get('leaves', 0)
        tot_b['unclosed'] += stb.get('unclosed', 0); tot_n['unclosed'] += stn.get('unclosed', 0)
        rb = any(k.startswith('root_') for k in stb); rn = any(k.startswith('root_') for k in stn)
        tot_b['root'] += rb; tot_n['root'] += rn
        if dict(stb) != dict(stn):
            changed_runs += 1
            if len(changed_examples) < 8: changed_examples.append((key, oo, K, a, stb, dict(stn)))
        if stn.get('unclosed', 0) > stb.get('unclosed', 0):
            new_unclosed[key] += stn['unclosed'] - stb.get('unclosed', 0)
print('K<=6 runs', tot_b['runs'], 'baseline', dict(tot_b), 'restricted', dict(tot_n), 'secs', round(time.time() - t0, 1))
print('changed runs', changed_runs)
print('new unclosed by pair', dict(new_unclosed))
for ex in changed_examples: print('  ', ex)
