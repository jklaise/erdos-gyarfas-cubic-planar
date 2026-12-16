"""R3P (12-15, coordinator task gap8): the missing pair uses for the 8 FAM2 leaves without a closing family
(COORD/gap8_2026-12-15.json). Each leaf lost the GAP use of M01020/M01029 (point 98, pair j = 1) and keeps one pair use.
Parts copied from l9_altfam.py (part A method); new model ids from FIRST_NEW = 3274.
  l9_gap8.py plan     (my code) per leaf: S17B's blocked families of the leaf's arrangement, in S17B's order; for each
                      family the UNC pairs that no current index use covers ((p, q) as RP27's plc_match4 computes it);
                      each such pair: the part A model (window_between(p, q), forced chord (face_id p, face_id q), lmOK,
                      l9_prod.checked_cert = mirror chkLC + lcF4); a family whose uncovered pairs all have a model is a
                      candidate (at most MAXC per leaf). A leaf without candidates: (iii) wider windows (up to 5 positions
                      on each side, length <= 16) for the uncovered pairs of the families in order.
                      -> wd/l9/prod/gap8_plan.json
  l9_gap8.py select   (RP27 code, read only, own process; python3 -I -B) per leaf: RP27's plc_fam2.fam_one on the leaf
                      record of RP27's plc_all4_m.jsonl with its current fam2 entries plus the candidate's new pair
                      entries; the first candidate for which fam_one picks a family with fam_ok and occ_ok True.
                      -> wd/l9/prod/gap8_select.json
  l9_gap8.py write    (my code) the chosen uses: an X module on a model whose LAST compile is clean (RP27's test), else a
                      new model (f4 inline); Lean sources (new files only); candidate index wd/l9/prod/use_index.jsonl.new
                      = the current index + the new uses (nothing removed)
  l9_gap8.py check    (RP27 code, read only, own process) plc_match4 main() with IDX = the candidate and W = the scratch
                      folder wd/l9/prod/scratch_gap8/ (copies of plc_all2.jsonl, plc_all3_m.jsonl): fallback 0, none 0,
                      k-mismatch 0, no use on a rejected model; fam_one on every record of the 8 arrangements: fam_ok and
                      occ_ok True for the 8 leaves. -> wd/l9/prod/gap8_check.json
  l9_gap8.py commit   only after a passed check: atomic rename of the candidate onto use_index.jsonl; manifests
                      q_0000_<lane>_bg<nn>."""
import sys, os, json, re, io, shutil, collections, contextlib, signal, time

WD = '/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/R3P/wd/l9/prod'
SCRIPTS = os.path.dirname(os.path.abspath(__file__))
LP = '/Users/janis.klaise/git/collatz/erdos64/lean/Erdos64/Planar/L9/P/'
RPW = '/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/RP27/PLC/wd/'
RPS = '/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/RP27/PLC/scripts/'
GAP8 = '/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/COORD/gap8_2026-12-15.json'
PLAN = os.path.join(WD, 'gap8_plan.json')
SELECT = os.path.join(WD, 'gap8_select.json')
NEWIDX = os.path.join(WD, 'use_index.jsonl.new')
WSTAT = os.path.join(WD, 'gap8_write.json')
CHECK = os.path.join(WD, 'gap8_check.json')
SCR = os.path.join(WD, 'scratch_gap8') + '/'
COMMITTED = os.path.join(WD, 'gap8_committed')
PFX = 'Erdos64.Planar.L9.P.'
K = 17
FIRST_NEW = 3274
LIMIT = 90
MAXC = 4
MAXU = 1200
REJ = [240, 264, 327, 341, 1020, 1029, 1247, 1267, 1706, 1787, 1933, 2546, 3053, 3110]
LANES = ['l9a', 'l9b', 'l9c', 'l9d', 'l9e', 'l9f', 'l9g']


def akey(cls, ori, gl, word):
    return (tuple(cls), tuple(bool(x) for x in ori), tuple(gl), int(word))


def skey(k):
    return json.dumps([list(k[0]), list(k[1]), list(k[2]), k[3]])


def ident(r):
    return (r['module'], r['code'], tuple(r['order']), tuple(bool(x) for x in r['ori']), tuple(r['gl']), int(r['word']))


def key_noorder(d):
    return repr((d['nl'], d['faces'], d['fpos'], d['allow'], d['fedges'], d['forced'], d['cna'], d['fpos_face'],
                 d['forced_chords'], d['witness'], d['szat']))


def pq_of(d, W):
    """(p, q) of a FAM2 use as RP27's plc_match4 computes it (forcedCh, fcp of the model; W[0] of the use)."""
    fc = d['forced_chords']
    if len(fc) != 1 or not W:
        return None
    i, j = fc[0]
    ff = d['fpos_face']
    if ff[i] is None or ff[j] is None:
        return None
    p, q = (W[0] + ff[i]) % K, (W[0] + ff[j]) % K
    return (min(p, q), max(p, q))


def load_models():
    allm = {}
    for m in json.load(open(os.path.join(WD, 'models.json'))):
        allm[m['id']] = m
    um = json.load(open(os.path.join(WD, 'unm_models.json')))
    for m in um['new']:
        allm[m['id']] = m
    for fn in ('t653_models.json', 'repair_models.json'):
        for m in json.load(open(os.path.join(WD, fn))):
            allm[m['id']] = m
    for m in json.load(open(os.path.join(WD, 'altfam_plan.json')))['news']:
        allm[m['id']] = m
    return allm


def index_by_key():
    idx = collections.defaultdict(list)
    for line in open(os.path.join(WD, 'use_index.jsonl')):
        u = json.loads(line)
        idx[akey(u['cls'], u['ori'], u['gl'], u['word'])].append(u)
    return idx


# ---------------------------------------------------------------------------------------------------------- plan
class Timeout(Exception):
    pass


def _alarm(signum, frame):
    raise Timeout()


def plan():
    sys.path.insert(0, SCRIPTS)
    import l9_lmof as LO
    LO.C.CLASS_KEY['T653'] = 24
    LO.CODE['T653'] = 21
    import l9_unm2
    l9_unm2.NAME[21] = 'T653'
    import l9_prodlib as PL
    import l9_prod as PR
    import s17b_st3 as ST
    signal.signal(signal.SIGALRM, _alarm)
    ST.L11[0] = True
    t0 = time.time()
    if os.path.exists(COMMITTED):
        raise SystemExit('STOP: committed already')
    allm = load_models()
    nocert = set()
    for l in open(os.path.join(WD, 'prod_stats.jsonl')):
        r = json.loads(l)
        if 'err' in r:
            nocert.add(r['id'])
    dead = set(REJ) | nocert
    idx = index_by_key()
    leaves = json.load(open(GAP8))
    stats = collections.Counter()

    def build_one(sk, A, raw, j, i, s, w, forced, leaf, limit):
        signal.alarm(limit)
        try:
            res = PL.build(A, raw, w, forced, None)
            if res is None:
                return None
            d, m, pre, a, W, mm = res
            ok = LO.lmOK(a, W)
            if not (ok[0] if isinstance(ok, tuple) else ok):
                return None
            cc = PR.checked_cert(d)
            if cc is None:
                return None
        except Timeout:
            stats['timeouts'] += 1
            return 'timeout'
        finally:
            signal.alarm(0)
        if [list(a.cls), list(a.ori), list(a.gl), a.word] != json.loads(sk):
            raise SystemExit('STOP: arrangement mismatch %s' % sk)
        use = dict(i=i, s=s, tool='FAM2', j=j, w=list(w), forced=[list(f) for f in forced], run=None,
                   a=[a.cls, a.ori, a.gl, a.word], W=W, leaf=leaf)
        return dict(use=use, d=cc[0], nodes=cc[2])

    def wider(w):
        lo, L = w[0], len(w)
        out = []
        for extra in range(1, 11):
            for left in range(0, extra + 1):
                right = extra - left
                if left > 5 or right > 5 or L + extra > 16:
                    continue
                out.append([(lo - left + t) % K for t in range(L + extra)])
        return out

    out = []
    for lf in leaves:
        kk = akey(lf['order'], lf['ori'], lf['gl'], lf['word'])
        sk = skey(kk)
        leaf = dict(module=lf['module'], code=lf['code'], order=lf['order'], ori=lf['ori'], gl=lf['gl'],
                    word=lf['word'])
        ents = idx[kk]
        if not ents:
            raise SystemExit('STOP: leaf %s not in the index' % lf['code'])
        cov = {}
        for u in ents:
            if u['tool'] != 'FAM2' or u['model'] in dead:
                continue
            pq = pq_of(allm[u['model']]['d'], u['W'])
            if pq:
                cov[pq] = [u['model'], u['use'], u['module']]
        have = set((min(h[2], h[3]), max(h[2], h[3])) for h in lf['have'])
        if not have <= set(cov):
            raise SystemExit('STOP: %s: have %r not in the covered pairs %r' % (lf['code'], have, sorted(cov)))
        i0, s0 = ents[0]['point'], ents[0]['arr']
        cells, clusters, sz = l9_unm2.rebuild(leaf)
        A = LO.KL.Arr(cells, clusters, sz)
        raw = (cells, clusters, sz)
        fams = ST.blocked_families(A)
        tries = {}
        cands = []

        def cert_pair(p, q, j, w=None):
            w = w or ST.window_between(p, q)
            key = (p, q, tuple(w))
            if key not in tries:
                r = build_one(sk, A, raw, j, i0, s0, w, [(ST.face_id(A, p), ST.face_id(A, q))], leaf, LIMIT)
                if r not in (None, 'timeout'):
                    r['pq'] = [p, q]
                tries[key] = r
            r = tries[key]
            return None if r in (None, 'timeout') else r

        for fi, (unc, fam) in enumerate(fams):
            need = [(j, tuple(pq)) for j, pq in enumerate(unc) if tuple(pq) not in cov]
            got = []
            for j, (p, q) in need:
                r = cert_pair(p, q, j)
                if r is None:
                    break
                got.append(r)
            else:
                cands.append(dict(fi=fi, unc=[list(x) for x in unc], fam=[list(t) if isinstance(t, tuple) else t
                                                                          for t in fam],
                                  need=[list(pq) for j, pq in need], built=got, how='family'))
                if len(cands) >= MAXC:
                    break
        if not cands:
            # (iii) wider windows for the uncovered pairs, families in order
            for fi, (unc, fam) in enumerate(fams):
                need = [(j, tuple(pq)) for j, pq in enumerate(unc) if tuple(pq) not in cov]
                got = []
                for j, (p, q) in need:
                    r = cert_pair(p, q, j)
                    if r is None:
                        for w2 in wider(ST.window_between(p, q)):
                            r = cert_pair(p, q, j, w2)
                            if r is not None:
                                break
                    if r is None:
                        break
                    got.append(r)
                else:
                    cands.append(dict(fi=fi, unc=[list(x) for x in unc], fam=[list(t) if isinstance(t, tuple) else t
                                                                              for t in fam],
                                      need=[list(pq) for j, pq in need], built=got, how='wider'))
                    if len(cands) >= MAXC:
                        break
        res = dict(leaf=leaf, key=sk, cov=[[list(k), v] for k, v in cov.items()], nfams=len(fams),
                   fams=[[list(x) for x in unc] for unc, fam in fams][:40], cands=cands,
                   tried=[[k[0], k[1], list(k[2]), (v if v in (None, 'timeout') else 'ok')] for k, v in tries.items()])
        out.append(res)
        print(lf['code'], lf['word'], 'families', len(fams), 'candidates', [(c['fi'], c['need'], c['how']) for c in cands],
              'pair builds', len(tries), 'accepted', sum(1 for v in tries.values() if v not in (None, 'timeout')),
              '%.0f s' % (time.time() - t0), flush=True)
    for res in out:
        for c in res['cands']:
            for b in c['built']:
                b['kn'] = key_noorder(b['d'])
    json.dump(dict(leaves=out, nocert=sorted(nocert), stats=dict(stats)), open(PLAN, 'w'))
    print('PLAN DONE leaves', len(out), 'without candidates', sum(1 for r in out if not r['cands']), dict(stats),
          '%.0f s' % (time.time() - t0), flush=True)


# ---------------------------------------------------------------------------------------------------------- RP27 code
def rp27(path):
    src = open(path).read().rsplit('\nmain()', 1)[0]
    g = {'__name__': 'r3p_gap8', '__file__': path}
    exec(compile(src, path, 'exec'), g)
    return g


# ---------------------------------------------------------------------------------------------------------- select
def select():
    F2 = rp27(RPS + 'plc_fam2.py')
    P = json.load(open(PLAN))
    want = {}
    for res in P['leaves']:
        want[ident(res['leaf'])] = res
    recs = {}
    for line in open(RPW + 'plc_all4_m.jsonl'):
        r = json.loads(line)
        if ident(r) in want:
            recs[ident(r)] = r
    out = []
    for idt, res in want.items():
        r0 = recs.get(idt)
        if r0 is None:
            raise SystemExit('STOP: leaf %r not in RP27 plc_all4_m.jsonl' % (idt,))
        cur = dict(r0)
        F2['fam_one'](cur)
        before = dict(fam_ok=cur['fam_ok'], occ_ok=cur['occ_ok'], family=cur.get('family'), cpuse=cur['cpuse'])
        choice = None
        for ci, c in enumerate(res['cands']):
            r = json.loads(json.dumps(r0))
            for b in c['built']:
                p, q = b['pq']
                r['fam2'].append([-1, -1, None, None, p, q, 'NEW', 'NEW'])
            F2['fam_one'](r)
            ok = bool(r['cpuse']) and r['fam_ok'] and r['occ_ok']
            newp = set((b['pq'][0], b['pq'][1]) for b in c['built'])
            used = set((min(u[4], u[5]), max(u[4], u[5])) for u in (r['cpuse'] or []))
            print(res['leaf']['code'], res['leaf']['word'], 'candidate', ci, 'family', c['fi'], c['need'], '->',
                  'fam_ok', r['fam_ok'], 'occ_ok', r['occ_ok'], 'uses new pairs', newp <= used, flush=True)
            if ok and newp <= used and choice is None:
                choice = dict(cand=ci, family=r['family'], cp=r['cp'], fam_ok=r['fam_ok'], occ_ok=r['occ_ok'])
        out.append(dict(leaf=res['leaf'], before=before, choice=choice))
    json.dump(out, open(SELECT, 'w'))
    print('SELECT DONE leaves', len(out), 'with a choice', sum(1 for x in out if x['choice']), flush=True)


# ---------------------------------------------------------------------------------------------------------- write
def write():
    sys.path.insert(0, SCRIPTS)
    import l9_lmof as LO
    LO.C.CLASS_KEY['T653'] = 24
    LO.CODE['T653'] = 21
    import l9_prod as PR
    import l9_unm4
    import l9_xwatch as XW
    if os.path.exists(COMMITTED):
        raise SystemExit('STOP: committed already')
    P = json.load(open(PLAN))
    S = json.load(open(SELECT))
    if any(x['choice'] is None for x in S):
        raise SystemExit('STOP: a leaf has no chosen family')
    ch = {ident(x['leaf']): x['choice']['cand'] for x in S}
    allm = load_models()
    last = XW.last_rows()
    outs, names = XW.manifests()
    clean = {}
    for mid in sorted(allm):
        if mid in REJ or mid in P['nocert']:
            continue
        if XW.clean('M%05d' % mid, last, outs):
            clean.setdefault(key_noorder(allm[mid]['d']), mid)
    built = []
    for res in P['leaves']:
        c = res['cands'][ch[ident(res['leaf'])]]
        for b in c['built']:
            built.append(dict(b, leafkey=res['key']))
    xu = collections.OrderedDict()
    nm = collections.OrderedDict()
    first = {}
    for o in built:
        sk = (o['leafkey'], json.dumps(o['use']['forced']), json.dumps(o['use']['W']))
        if sk in first:
            o['dup'] = sk
            continue
        first[sk] = o
        if o['kn'] in clean:
            xu.setdefault(clean[o['kn']], []).append(o)
        else:
            nm.setdefault(o['kn'], []).append(o)
    xmods = []
    for mid, os_ in xu.items():
        kx = 0
        while os.path.exists(LP + 'X%05d_%02d.lean' % (mid, kx)):
            kx += 1
        name = 'X%05d_%02d' % (mid, kx)
        name2, text = l9_unm4.xmodule(mid, kx, [o['use'] for o in os_])
        assert name2 == name
        open(LP + name + '.lean', 'x').write(text)
        for k, o in enumerate(os_):
            o['target'] = dict(module=PFX + name, model=mid, use=k)
        xmods.append(dict(name=name, model=mid, uses=len(os_)))
        print('wrote', name, len(os_), 'uses (model %d compiled clean)' % mid, flush=True)
    news = []
    for t, (kn, os_) in enumerate(nm.items()):
        nid = FIRST_NEW + t
        d0 = os_[0]['d']
        cc = PR.checked_cert(d0)
        if cc is None or cc[2] != os_[0]['nodes'] or cc[0]['order'] != d0['order']:
            raise SystemExit('STOP: certificate of new model %d changed' % nid)
        uses = [o['use'] for o in os_]
        text, nb, ns = PR.module_text(nid, cc[0], uses, cc[1], 1200, cc[2], 'P')
        open(LP + 'M%05d.lean' % nid, 'x').write(text)
        for name, tx in PR.use_modules(nid, uses, 'P'):
            open(LP + name + '.lean', 'x').write(tx)
        for k, o in enumerate(os_):
            o['target'] = dict(module=PFX + ('M%05d' % nid if k < MAXU else 'U%05d_%02d' % (nid, k // MAXU - 1)),
                               model=nid, use=k)
        news.append(dict(id=nid, uses=len(uses), nodes=cc[2], bytes=len(text)))
        print('wrote M%05d' % nid, len(uses), 'uses', cc[2], 'nodes', len(text), 'bytes', flush=True)
    for o in built:
        if 'dup' in o:
            o['target'] = first[o['dup']]['target']
    lines = [l if l.endswith('\n') else l + '\n' for l in open(os.path.join(WD, 'use_index.jsonl'))]
    n0 = len(lines)
    done = set()
    added = []
    for o in built:
        t, u = o['target'], o['use']
        if (t['module'], t['use']) in done:
            continue
        done.add((t['module'], t['use']))
        e = dict(cls=u['a'][0], ori=u['a'][1], gl=u['a'][2], word=u['a'][3], module=t['module'], model=t['model'],
                 use=t['use'], W=u['W'], tool='FAM2', pair=u['j'], point=u['i'], arr=u['s'])
        lines.append(json.dumps(e) + '\n')
        added.append(dict(e, leaf=[u['leaf']['module'], u['leaf']['code']], pq=o['pq']))
    tmp = NEWIDX + '.tmp'
    open(tmp, 'w').write(''.join(lines))
    os.replace(tmp, NEWIDX)
    json.dump(dict(n0=n0, lines=len(lines), added=added, xmods=xmods, news=news), open(WSTAT, 'w'))
    print('WRITE DONE index', n0, '->', len(lines), 'added', len(added), 'X modules', len(xmods), 'new models',
          len(news), flush=True)


# ---------------------------------------------------------------------------------------------------------- check
def check():
    P = json.load(open(PLAN))
    wst = json.load(open(WSTAT))
    os.makedirs(SCR, exist_ok=True)
    for fn in ('plc_all2.jsonl', 'plc_all3_m.jsonl'):
        shutil.copyfile(RPW + fn, SCR + fn)
    M4 = rp27(RPS + 'plc_match4.py')
    M4['W'] = SCR
    M4['IDX'] = NEWIDX
    buf = io.StringIO()
    with contextlib.redirect_stdout(buf):
        M4['main']()
    st = json.loads(buf.getvalue().strip().splitlines()[-1])
    deadm = set(REJ) | set(P['nocert'])
    keys = set(res['key'] for res in P['leaves'])
    eight = set(ident(res['leaf']) for res in P['leaves'])
    on_dead, n, recs = 0, 0, []
    for line in open(SCR + 'plc_all4_m.jsonl'):
        r = json.loads(line)
        n += 1
        for e in r['runl']:
            if e[0] in deadm or int(re.sub(r'\D', '', e[3] or 'M0')[:5] or 0) in deadm:
                on_dead += 1
        for e in r['fam2']:
            if e[0] in deadm or int(re.sub(r'\D', '', e[7] or 'M0')[:5] or 0) in deadm:
                on_dead += 1
        if skey(akey(r['order'], r['ori'], r['gl'], r['word'])) in keys:
            recs.append(r)
    F2 = rp27(RPS + 'plc_fam2.py')
    res8 = []
    other = collections.Counter()
    for r in recs:
        if r['runl']:
            other['runl'] += 1
            continue
        F2['fam_one'](r)
        ok = bool(r['cpuse']) and r['fam_ok'] and r['occ_ok']
        if ident(r) in eight:
            res8.append(dict(module=r['module'], code=r['code'], word=r['word'], ok=ok, fam_ok=r['fam_ok'],
                             occ_ok=r['occ_ok'], family=r.get('family'), cp=r['cp'], cpuse=r['cpuse']))
        else:
            other['other record ' + ('ok' if ok else 'NOT ok')] += 1
    before = collections.Counter()
    for line in open(RPW + 'plc_all4_f2.jsonl'):
        r = json.loads(line)
        if r.get('runl'):
            continue
        before['fam2 records'] += 1
        if not (r.get('cpuse') and r.get('fam_ok') and r.get('occ_ok')):
            before['not ok'] += 1
            if ident(r) not in eight:
                before['not ok, not one of the 8'] += 1
    passed = (st.get('leaf_fallback', 0) == 0 and st.get('leaf_none', 0) == 0 and st.get('k_mismatch', 0) == 0 and
              on_dead == 0 and len(res8) == len(eight) and all(x['ok'] for x in res8) and
              not other.get('other record NOT ok') and st.get('index_uses') == wst['lines'])
    out = dict(passed=passed, match4=st, records=n, uses_on_rejected=on_dead, leaves=res8, other=dict(other),
               rp27_now=dict(before), lines=wst['lines'], n0=wst['n0'])
    json.dump(out, open(CHECK, 'w'))
    print('CHECK', json.dumps(out)[:3000], flush=True)


# ---------------------------------------------------------------------------------------------------------- commit
def commit():
    sys.path.insert(0, SCRIPTS)
    import l9_q
    C = json.load(open(CHECK))
    W_ = json.load(open(WSTAT))
    if not C['passed'] or os.path.getmtime(CHECK) < os.path.getmtime(NEWIDX):
        raise SystemExit('STOP: no passed check for the current candidate')
    qd = '/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/COORD/qwd/queue/'
    mods = ['L9/P/M%05d' % x['id'] for x in W_['news']] + ['L9/P/' + x['name'] for x in W_['xmods']]
    os.replace(NEWIDX, os.path.join(WD, 'use_index.jsonl'))
    open(COMMITTED, 'w').write(time.strftime('%Y-%m-%d %H:%M:%S %Z') + '\n')
    print('use_index.jsonl replaced:', W_['n0'], '->', W_['lines'], 'lines', flush=True)
    for k, m in enumerate(mods):
        ln = LANES[k % len(LANES)]
        name = 'q_0000_%s_bg%02d' % (ln, k // len(LANES) + 1)
        if any(os.path.exists(qd + name + x) for x in ('.json', '.json.done')):
            raise SystemExit('STOP: manifest %s exists' % name)
        print('queued', l9_q.queue(name, [m], outdir=os.path.join(WD, 'out', ln)), m, flush=True)
    print('COMMIT DONE', flush=True)


if __name__ == '__main__':
    dict(plan=plan, select=select, write=write, check=check, commit=commit)[sys.argv[1]]()
