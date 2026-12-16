# Generator for the distinctness block of Item213.lean (track H2b3).
ATOMS = ['x0','x1','x2','x3','x4','y0','y1','y2','y3','a0','b0','a2','b2']
IDX = {a: i for i, a in enumerate(ATOMS)}
EXPR = {
    'x0': 'H.ρ.fvert d₀ 0', 'x1': 'H.ρ.fvert d₀ 1', 'x2': 'H.ρ.fvert d₀ 2',
    'x3': 'H.ρ.fvert d₀ 3', 'x4': 'H.ρ.fvert d₀ 4',
    'y0': 'yv H d₀ 0', 'y1': 'yv H d₀ 1', 'y2': 'yv H d₀ 2', 'y3': 'yv H d₀ 3',
    'a0': 'P0 H d₀ 3', 'b0': 'P0 H d₀ 4', 'a2': 'P2 H d₀ 3', 'b2': 'P2 H d₀ 4',
}
EXCEPTIONS = {('y3','a0'), ('y3','b0'), ('y0','a2'), ('y0','b2'),
              ('a0','a2'), ('a0','b2'), ('b0','a2'), ('b0','b2')}
POS = {'y0': ('P0', 2), 'y1': ('P0', 5), 'y2': ('P2', 2), 'y3': ('P2', 5)}
PROOF = {}

def kind(a):
    return a[0]

def proof(u, v):
    """Proof term of `EXPR u ≠ EXPR v` for canonical u < v (not an exception)."""
    ku, kv = kind(u), kind(v)
    if ku == 'x' and kv == 'x':
        return '(x_ne hP (by norm_num) (by norm_num) (by norm_num))'
    if ku == 'y' and kv == 'y':
        return f'(item212 hP {u[1]} {v[1]} (by norm_num) (by norm_num) (by norm_num))'
    if ku == 'x' and kv == 'y':
        return f'(Ne.symm (y_ne_x_all hP (by norm_num) (by norm_num)))'
    if ku == 'x' and v in ('a0','b0'):
        return '(Ne.symm (P0_ne_x hP h0 (by norm_num) (by norm_num) (by norm_num)))'
    if ku == 'x' and v in ('a2','b2'):
        return '(Ne.symm (P2_ne_x hP h2 (by norm_num) (by norm_num) (by norm_num)))'
    if ku == 'y' and v in ('a0','b0'):
        # y vs f0-positions
        if u == 'y2':
            return '(Ne.symm (P0_ne_yv2 hP h0 (by norm_num)))'
        if u in POS:
            return f'(by rw [← {POS[u][0]}_{POS[u][1]}{" h0" if POS[u][1]==5 else ""}]; exact ne_P0 h0 (by norm_num) (by norm_num) (by norm_num))'
        if u == 'y2':
            return '(Ne.symm (P0_ne_yv2 hP h0 (by norm_num)))'
    if ku == 'y' and v in ('a2','b2'):
        if u == 'y1':
            return '(Ne.symm (P2_ne_yv1 hP h2 (by norm_num)))'
        if u in ('y2','y3'):
            return f'(by rw [← P2_{POS[u][1]}{" h2" if POS[u][1]==5 else ""}]; exact ne_P2 h2 (by norm_num) (by norm_num) (by norm_num))'
    if ku == 'a' or ku == 'b':
        pass
    if u in ('a0','b0') and v in ('a0','b0'):
        return '(ne_P0 h0 (by norm_num) (by norm_num) (by norm_num))'
    if u in ('a2','b2') and v in ('a2','b2'):
        return '(ne_P2 h2 (by norm_num) (by norm_num) (by norm_num))'
    raise ValueError(f'no proof for {u} {v}')

def name(u, v):
    return f'N_{u}_{v}'

def general_block():
    lines = []
    for i, u in enumerate(ATOMS):
        for v in ATOMS[i+1:]:
            if (u, v) in EXCEPTIONS:
                continue
            lines.append(f'  have {name(u, v)} : {EXPR[u]} ≠ {EXPR[v]} := {proof(u, v)}')
    return '\n'.join(lines)

def pair_fact(u, v):
    """Name of the fact `EXPR u ≠ EXPR v` for an arbitrary ordered pair (u, v)."""
    if IDX[u] < IDX[v]:
        return name(u, v)
    return f'(Ne.symm {name(v, u)})'

def nodup_simp(atoms):
    facts = []
    for i, u in enumerate(atoms):
        for v in atoms[i+1:]:
            facts.append(pair_fact(u, v))
    return ', '.join(facts)

def nodup_expr(atoms):
    return '[' + ', '.join(EXPR[a] for a in atoms) + ']'

if __name__ == '__main__':
    import sys
    print(general_block())
    print('-----')
    for leaf in [
        ['y3','y0','a0','b0','y1','x1','x2','x3'],
        ['y3','a0','b0','y1','x1','x0','x4','x3'],
        ['y3','b0','a0','y0','x0','x1','x2','x3'],
        ['x0','y0','a0','a2','y2','x2','x3','x4'],
        ['x0','y0','a0','b0','a2','y2','x2','x1'],
        ['x1','x2','y2','a2','y0','a0','b0','y1'],
    ]:
        print(nodup_expr(leaf))
        print(nodup_simp(leaf))
        print('---')
