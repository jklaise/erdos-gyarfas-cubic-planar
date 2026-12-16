"""RP27 FAM2 data of the placeholder leaves: for each matched FAM2 leaf (plc_match.py output), S17B's family:
blocked_families (R10F/s17b_copy/s17b_st3.py, read only) on R10F's arrangement of the template and word
(r10f_cert17.s17b_arr), the first family whose UNC pairs are all certified by R3P's FAM2 uses of the leaf; its objects
in R10F's record format (k a b v): face (0, p, 0, v), run (1, start, length, v), cluster (2, slot, 0, v) with cluster
values chosen so that the total is 15 or 47. A Python twin of the Lean `fam2Kill` and `famOccurs` checks the result.
Output (JSON lines): the record plus "obs" (flat list), "cp" (pairs in the order of their uses), "cpuse" (per pair the
use [model, k, i, j, p, q]), "fam_ok", "occ_ok".
Usage: plc_fam2.py MATCHED.jsonl OUT.jsonl"""
import sys, os, json, itertools
R10S = '/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/R10F/scripts'
sys.path.insert(0, R10S)
sys.path.insert(0, os.path.join(R10S, '..', 's17b_copy'))
import r10f_cert17 as CT  # noqa: E402
import s17b_st3 as ST3  # noqa: E402

CT.NAME[21] = "T653"
CT.KEY[21] = CT.SR.kind("T653").key


def fam2_ok(lay, w, objs, cp):
    tot = 0
    for ob in objs:
        val = lay.obj_val(w, ob)
        if val is None:
            return False
        tot += val
    P = [lay.obj_pos(ob) for ob in objs]
    cps = set(map(tuple, cp))
    for x in range(len(objs)):
        for y in range(x + 1, len(objs)):
            for p in P[x]:
                for q in P[y]:
                    if p == q or (q - p) % 17 in (1, 16):
                        return False
                    if not (lay.cna(w, p, q) or (p, q) in cps or (q, p) in cps):
                        return False
    return tot in (15, 47)


def fam_occurs(lay, objs):
    return all(ob[0] in (0, 1) or (lay.cls[ob[1]], ob[3]) in [(3, 3), (6, 3), (6, 4)] for ob in objs)


def to_obs(lay, w, fam):
    fixed, clus = [], []
    for tag in fam:
        if tag[0] == 'face':
            fixed.append((0, tag[1], 0, 0))
        elif tag[0] == 'run':
            fixed.append((1, tag[1][0], len(tag[1]), 0))
        else:
            clus.append(tag[1])
    base = 0
    for ob in fixed:
        v = lay.obj_val(w, ob)
        if v is None:
            return None
        base += v
    opts = [CT.omega(lay.cls[ci]) for ci in clus]
    for vals in itertools.product(*opts):
        if base + sum(vals) in (15, 47):
            return fixed + [(2, ci, 0, v) for ci, v in zip(clus, vals)]
    return None


def fam_one(r):
    """The FAM2 data of one matched FAM2 leaf record (in place; returns r)."""
    order, ori, gl, w = r['order'], r['ori'], r['gl'], r['w']
    lay = CT.Lay(order, ori, gl)
    A = CT.s17b_arr(lay, w, order, ori, gl)
    uses = {}
    for u in r['fam2']:
        if u[4] is not None and u[5] is not None:
            uses.setdefault((min(u[4], u[5]), max(u[4], u[5])), u)
    r['obs'], r['cp'], r['cpuse'], r['fam_ok'], r['occ_ok'] = None, None, None, False, False
    for unc, fam in ST3.blocked_families(A):
        if not all(tuple(pq) in uses for pq in unc):
            continue
        objs = to_obs(lay, w, fam)
        if objs is None:
            continue
        cp = [[uses[tuple(pq)][4], uses[tuple(pq)][5]] for pq in unc]
        r['obs'] = [x for ob in objs for x in ob]
        r['cp'] = cp
        r['cpuse'] = [uses[tuple(pq)] for pq in unc]
        r['fam_ok'] = fam2_ok(lay, w, objs, cp)
        r['occ_ok'] = fam_occurs(lay, objs)
        r['family'] = [list(t) if isinstance(t, tuple) else t for t in fam]
        break
    return r


def main():
    src, out = sys.argv[1], sys.argv[2]
    stats = {'fam2': 0, 'ok': 0}
    with open(out, 'w') as fo:
        for line in open(src):
            r = json.loads(line)
            if r['runl'] or not r['fam2']:
                continue
            stats['fam2'] += 1
            fam_one(r)
            if r['fam_ok'] and r['occ_ok']:
                stats['ok'] += 1
            fo.write(json.dumps(r) + '\n')
    print(json.dumps(stats))


main()
