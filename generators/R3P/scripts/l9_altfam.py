"""R3P (12-11, coordinator 09:0x step 4 and 09:1x): the COMPLETE use index wd/l9/prod/use_index.jsonl.
  (A) the 91 leaves whose S17B family used one of the 96 GAP uses (wd/l9/prod/leafalt.jsonl, run 79): uses for every
      UNC pair of the closing family that no remaining use of the arrangement covers; the 96 GAP uses leave the index;
  (D) index uses on a model without a checked certificate (feeder, prod_stats.jsonl "err"): repair as run 78 (wider
      windows for the same pair or run: up to 3 positions on each side, length <= 16), else the leaf-level
      alternatives of run 79 (a RUNL window, then another blocked family); the dead use leaves the index;
  (B) every arrangement that RP27's plc_match4 now takes from its fallback (plc_all4_m.jsonl records whose arrangement
      is not in the index: class-8 and T653 leaves) enters the index with ALL its current uses; a use on a rejected
      model: the moved uses of M03053/M03110 (repair_index.jsonl, run 78); the X uses on M00264/M00341/M01247 and uses
      on models without a certificate are repaired as in (D).
Every new model: the leaf's arrangement, lmOK, mirror-checked certificate (`l9_prod.checked_cert`: orders A/C, chkLC,
lcF4). Same content (all fields but the order) as a model whose LAST compile is clean -> extra use in a new X module
(L9/P/X<model>_<kk>); else a new model (ids from FIRST_NEW, f4 inline), grouped by content.
  l9_altfam.py plan    compute only -> wd/l9/prod/altfam_plan.json
  l9_altfam.py write   Lean sources (new models, X modules) + the candidate index wd/l9/prod/use_index.jsonl.new
  l9_altfam.py check   (python3 -I -B) RP27's PLC/scripts/plc_match4.py read only: its main() with IDX = the candidate
                       and W = wd/l9/prod/scratch_m4/ (copies of RP27's plc_all2.jsonl and plc_all3_m.jsonl), never
                       the driver's files; needs fallback 0, none 0, k-mismatch 0, no use on a rejected model; then
                       RP27's plc_fam2.fam_one on the FAM2 records of the changed arrangements (the 91 leaves by
                       identity). Writes wd/l9/prod/altfam_check.json, wd/l9/prod/leafalt_fam2.jsonl (plc_fam2 form)
  l9_altfam.py commit  only after a passed check: mv of the candidate onto use_index.jsonl (atomic rename); manifests
                       q_0000_<lane>_ba<nn> for the new modules"""
import sys, os, json, re, io, shutil, collections, contextlib, signal, time

WD = '/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/R3P/wd/l9/prod'
LP = '/Users/janis.klaise/git/collatz/erdos64/lean/Erdos64/Planar/L9/P/'
RPW = '/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/RP27/PLC/wd/'
RPS = '/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/RP27/PLC/scripts/'
PLAN = os.path.join(WD, 'altfam_plan.json')
NEWIDX = os.path.join(WD, 'use_index.jsonl.new')
CHECK = os.path.join(WD, 'altfam_check.json')
SCR = os.path.join(WD, 'scratch_m4') + '/'
COMMITTED = os.path.join(WD, 'altfam_committed')
PFX = 'Erdos64.Planar.L9.P.'
K = 17
FIRST_NEW = 3241
LIMIT = 90
MAXU = 1200
REJ = [240, 264, 327, 341, 1020, 1029, 1247, 1267, 1706, 1787, 1933, 2546, 3053, 3110]


def akey(cls, ori, gl, word):
    return (tuple(cls), tuple(bool(x) for x in ori), tuple(gl), int(word))


def skey(k):
    return json.dumps([list(k[0]), list(k[1]), list(k[2]), k[3]])


SRCW = {}


def key_noorder(d):
    return repr((d['nl'], d['faces'], d['fpos'], d['allow'], d['fedges'], d['forced'], d['cna'], d['fpos_face'],
                 d['forced_chords'], d['witness'], d['szat']))


def W_src(usemod, k):
    """W<k> of the module source (None if the source or the def is missing)."""
    if usemod not in SRCW:
        p = LP + usemod + '.lean'
        SRCW[usemod] = {}
        if os.path.exists(p):
            for x in re.finditer(r'\ndef W(\d+) : List ℕ := \[([^\]]*)\]', open(p).read()):
                SRCW[usemod][int(x.group(1))] = [int(t) for t in x.group(2).split(', ')] if x.group(2).strip() else []
    return SRCW[usemod].get(k)


# ---------------------------------------------------------------------------------------------------------- plan
class Timeout(Exception):
    pass


def _alarm(signum, frame):
    raise Timeout()


def plan():
    sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
    import l9_lmof as LO
    LO.C.CLASS_KEY['T653'] = 24
    LO.CODE['T653'] = 21
    import l9_unm2
    l9_unm2.NAME[21] = 'T653'
    import l9_prodlib as PL
    import l9_prod as PR
    import l9_f4groups as FG
    import s17b_st3 as ST
    signal.signal(signal.SIGALRM, _alarm)
    ST.L11[0] = True
    t0 = time.time()
    if os.path.exists(COMMITTED):
        raise SystemExit('STOP: an earlier plan was committed (%s); a new plan needs new ids' % COMMITTED)
    own = set()
    if os.path.exists(PLAN):
        P0 = json.load(open(PLAN))
        own = set('M%05d' % x['id'] for x in P0['news']) | set(x['name'] for x in P0['xmods'])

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

    def windows(w):
        lo, L = w[0], len(w)
        out = []
        for extra in range(1, 7):
            for left in range(0, extra + 1):
                right = extra - left
                if left > 3 or right > 3 or L + extra > 16:
                    continue
                out.append([(lo - left + t) % K for t in range(L + extra)])
        return out

    arrs = {}

    def arr(kk, leaf):
        if kk not in arrs:
            cells, clusters, sz = l9_unm2.rebuild(leaf)
            arrs[kk] = (LO.KL.Arr(cells, clusters, sz), (cells, clusters, sz))
        return arrs[kk]

    stats = collections.Counter()

    def build_one(kk, leaf, tool, j, i, s, w, forced, run, why, limit):
        """A use (dict) with its model, or None / 'timeout'."""
        A, raw = arr(kk, leaf)
        signal.alarm(limit)
        try:
            res = PL.build(A, raw, w, forced, run)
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
        if [list(a.cls), list(a.ori), list(a.gl), a.word] != json.loads(kk):
            raise SystemExit('STOP: arrangement mismatch %s' % kk)
        use = dict(i=i, s=s, tool=tool, j=j, w=list(w), forced=[list(f) for f in forced],
                   run=list(run) if run else None, a=[a.cls, a.ori, a.gl, a.word], W=W, leaf=leaf)
        return dict(key=kk, why=why, use=use, d=cc[0], nodes=cc[2])

    def repair_use(kk, leaf, ud, why):
        """Run 78: wider windows for the same pair (or run) of the use."""
        forced = [tuple(f) for f in ud['forced']]
        for w2 in windows(ud['w']):
            r = build_one(kk, leaf, ud['tool'], ud['j'], ud['i'], ud['s'], w2, forced, ud.get('run'), why, LIMIT)
            if r not in (None, 'timeout'):
                return r
        return None

    def leaf_alt(kk, leaf, i, s, why):
        """Run 79: (ii) a RUNL window, (i) another blocked family with every UNC pair accepted."""
        A, raw = arr(kk, leaf)
        for pos, bnd in ST.runl_candidates(A):
            r = build_one(kk, leaf, 'RUNL', 0, i, s, pos, [], pos, why, 60)
            if r not in (None, 'timeout'):
                return [r], ['RUNL', pos]
        for unc, fam in ST.blocked_families(A):
            got = []
            for j, (p, q) in enumerate(unc):
                r = build_one(kk, leaf, 'FAM2', j, i, s, ST.window_between(p, q),
                              [(ST.face_id(A, p), ST.face_id(A, q))], None, why, 60)
                if r in (None, 'timeout'):
                    break
                got.append(r)
            else:
                return got, ['FAM2', [list(pq) for pq in unc], [list(t) if isinstance(t, tuple) else t for t in fam]]
        return None, None

    def xuse(mid, umod, k):
        return um['extra'][str(mid)][int(umod.split('_')[1]) * MAXU + k]

    # models, rejected models, models without a certificate, GAP uses, compiled-clean models
    allm = {}
    for m in json.load(open(os.path.join(WD, 'models.json'))):
        allm[m['id']] = m
    um = json.load(open(os.path.join(WD, 'unm_models.json')))
    for m in um['new']:
        allm[m['id']] = m
    for fn in ('t653_models.json', 'repair_models.json'):
        for m in json.load(open(os.path.join(WD, fn))):
            allm[m['id']] = m
    bad = set(json.loads(l)['id'] for l in open(os.path.join(WD, 'verify.jsonl')) if not json.loads(l)['ok'])
    if bad != set(REJ):
        raise SystemExit('STOP: rejected models changed %r' % sorted(bad))
    nocert = set()
    for l in open(os.path.join(WD, 'prod_stats.jsonl')):
        r = json.loads(l)
        if 'err' in r:
            nocert.add(r['id'])
    dead_models = bad | nocert
    gaps = {}
    for l in open(os.path.join(WD, 'repair2.jsonl')):
        r = json.loads(l)
        if r.get('fix') != 'GAP':
            continue
        u = r['use']
        for k, v in enumerate(allm[r['id']]['uses']):
            if all(v.get(x) == u.get(x) for x in ('i', 's', 'tool', 'j', 'w', 'forced', 'a')):
                gaps[(r['id'], k)] = u
                break
        else:
            raise SystemExit('STOP: GAP use not found in model %d' % r['id'])
    res = FG.last_results()
    clean = set(mid for mid in allm if mid not in dead_models and FG.clean('P', 'M%05d' % mid, res))
    exist = {}
    for mid in sorted(clean):
        exist.setdefault(key_noorder(allm[mid]['d']), mid)
    print('models', len(allm), 'rejected', len(bad), 'no certificate', sorted(nocert), 'GAP uses', len(gaps),
          'compiled clean', len(clean), flush=True)
    idx = collections.defaultdict(list)
    for line in open(os.path.join(WD, 'use_index.jsonl')):
        u = json.loads(line)
        idx[akey(u['cls'], u['ori'], u['gl'], u['word'])].append(u)
    built = []         # new uses (with models)
    remove = set((m, k) for (m, k) in gaps)
    gapsout = []       # real gaps: no model for the arrangement (STOP)
    alts = {}          # arrangement -> leaf-level alternative used
    # (A) the 91 leaves
    gap_by_key = {}
    for (mid, k), u in gaps.items():
        gap_by_key.setdefault(akey(*u['a']), u)
    keysA = collections.OrderedDict()
    for l in open(os.path.join(WD, 'leafalt.jsonl')):
        lf = json.loads(l)
        if not lf['how'] or lf['how'][0] != 'FAM2':
            raise SystemExit('STOP: leaf without a FAM2 closing family %r' % (lf,))
        kk = akey(lf['order'], lf['ori'], lf['gl'], lf['word'])
        if kk not in idx:
            # run 79 matched (model, k) of X01247_00 (local k) against the GAP uses of M01247: a fallback leaf, part B
            stats['leafalt leaf in fallback mode (part B)'] += 1
            continue
        ent = keysA.setdefault(kk, dict(leaves=[], pairs=[]))
        ent['leaves'].append(lf)
        for j, pq in enumerate(lf['how'][1]):
            if (min(pq), max(pq)) not in [(x[0], x[1]) for x in ent['pairs']]:
                ent['pairs'].append((min(pq), max(pq), j))
    for kk, ent in keysA.items():
        cov = set()
        for u in idx[kk]:
            if (u['model'], u['use']) in gaps or u['tool'] != 'FAM2' or u['model'] in dead_models:
                continue
            pq = pq_of(allm[u['model']]['d'], u['W'])
            if pq:
                cov.add(pq)
        gu = gap_by_key[kk]
        lf = ent['leaves'][0]
        leaf = {x: lf[x] for x in ('module', 'code', 'order', 'ori', 'gl', 'word')}
        A, raw = arr(skey(kk), leaf)
        for p, q, j in ent['pairs']:
            if (p, q) in cov:
                stats['A pair covered by a remaining use'] += 1
                continue
            r = build_one(skey(kk), leaf, 'FAM2', j, gu['i'], gu['s'], ST.window_between(p, q),
                          [(ST.face_id(A, p), ST.face_id(A, q))], None, 'A', 300)
            if r in (None, 'timeout'):
                gapsout.append(dict(why='A', key=skey(kk), pair=[p, q], result=r))
                print('FAIL A', leaf['module'], leaf['code'], p, q, r, flush=True)
                continue
            built.append(r)
    print('A done: arrangements', len(keysA), 'uses built', sum(1 for b in built if b['why'] == 'A'),
          '%.0f s' % (time.time() - t0), flush=True)
    # (D) index uses on a model without a certificate (other than the GAP uses)
    dkeys = collections.OrderedDict()
    for kk, us in idx.items():
        for u in us:
            if u['model'] in dead_models and (u['model'], u['use']) not in gaps:
                dkeys.setdefault(kk, []).append(u)
    for kk, us in dkeys.items():
        sk = skey(kk)
        leaf = dict(module='S17B', code='point %d' % us[0]['point'], order=list(kk[0]), ori=list(kk[1]),
                    gl=list(kk[2]), word=kk[3])
        lost = False
        for u in us:
            remove.add((u['model'], u['use']))
            ud = allm[u['model']]['uses'][u['use']]
            r = repair_use(sk, leaf, ud, 'D')
            if r is None:
                lost = True
                print('D use', u['model'], u['use'], 'no wider window', flush=True)
            else:
                built.append(r)
        if lost:
            got, how = leaf_alt(sk, leaf, us[0]['point'], us[0]['arr'], 'D')
            if got is None:
                gapsout.append(dict(why='D', key=sk, uses=[[u['model'], u['use']] for u in us]))
                print('REAL GAP (D)', sk, flush=True)
            else:
                built.extend(got)
                alts[sk] = how
    print('D done: arrangements', len(dkeys), 'uses', sum(len(v) for v in dkeys.values()), 'built',
          sum(1 for b in built if b['why'] == 'D'), 'alternatives', len(alts), '%.0f s' % (time.time() - t0),
          flush=True)
    # (B) every fallback arrangement with all its uses
    recs = collections.defaultdict(list)
    for line in open(RPW + 'plc_all4_m.jsonl'):
        r = json.loads(line)
        kk = akey(r['order'], r['ori'], r['gl'], r['word'])
        if kk not in idx:
            recs[kk].append(r)
    rindex = {}
    for l in open(os.path.join(WD, 'repair_index.jsonl')):
        r = json.loads(l)
        rindex[(r['old_model'], r['old_use'])] = r
    B = collections.OrderedDict()
    for kk, rs in recs.items():
        sk = skey(kk)
        uses = collections.OrderedDict()
        for r in rs:
            for e in r['runl']:
                uses.setdefault((e[2], e[1]), ('RUNL', e[0]))
            for e in r['fam2']:
                uses.setdefault((e[6], e[1]), ('FAM2', e[0]))
        keep, fixed, why_not, lost = [], [], [], False
        for (umod, k), (tool, mid) in uses.items():
            ud = xuse(mid, umod, k) if umod[0] == 'X' else allm[mid]['uses'][k]
            if ud['tool'] != tool:
                why_not.append('tool of %s use %d' % (umod, k))
                continue
            if mid not in dead_models:
                W = W_src(umod, k)
                if W is None or W != ud['W']:
                    why_not.append('W of %s use %d: source %r, json %r' % (umod, k, W, ud['W']))
                    continue
                keep.append(dict(module=PFX + umod, model=mid, use=k, W=W, tool=tool, pair=ud.get('j', 0),
                                 point=ud.get('i', -1), arr=ud.get('s', 'leaf')))
            elif umod[0] != 'X' and (mid, k) in rindex:
                ri = rindex[(mid, k)]
                fixed.append(dict(module=ri['module'], model=ri['model'], use=ri['use'], W=ri['W'], tool=tool,
                                  pair=ud.get('j', 0), point=ud.get('i', -1), arr=ud.get('s', 'leaf')))
                stats['B use moved by run 78'] += 1
            else:
                leaf = dict(ud['leaf']) if 'leaf' in ud else dict(module=rs[0]['module'], code=rs[0]['code'],
                                                                  order=rs[0]['order'], ori=rs[0]['ori'],
                                                                  gl=rs[0]['gl'], word=rs[0]['word'])
                r = repair_use(sk, leaf, ud, 'B')
                stats['B use repaired' if r else 'B use without a wider window'] += 1
                if r is None:
                    lost = True
                else:
                    built.append(r)
        if lost and not why_not:
            r0 = rs[0]
            leaf = dict(module=r0['module'], code=r0['code'], order=r0['order'], ori=r0['ori'], gl=r0['gl'],
                        word=r0['word'])
            got, how = leaf_alt(sk, leaf, -1, 'leaf', 'B')
            if got is None:
                gapsout.append(dict(why='B', key=sk, records=[[r['module'], r['code']] for r in rs]))
                print('REAL GAP (B)', sk, flush=True)
            else:
                built.extend(got)
                alts[sk] = how
        B[sk] = dict(keep=keep, fixed=fixed, why_not=why_not, records=[[r['module'], r['code']] for r in rs])
    print('B done: arrangements', len(B), 'records', sum(len(v['records']) for v in B.values()), 'kept uses',
          sum(len(v['keep']) for v in B.values()), 'moved', sum(len(v['fixed']) for v in B.values()),
          'incomplete', sum(1 for v in B.values() if v['why_not']), dict(stats), '%.0f s' % (time.time() - t0),
          flush=True)
    # group: X uses per compiled model, new models per content
    xu = collections.OrderedDict()
    nm = collections.OrderedDict()
    first = {}
    for o in built:
        sk = (o['key'], o['use']['tool'], json.dumps(o['use']['forced']), json.dumps(o['use']['W']),
              json.dumps(o['use']['run']))
        if sk in first:
            o['dup_of'] = sk
            continue
        first[sk] = o
        kn = key_noorder(o['d'])
        if kn in exist:
            xu.setdefault(exist[kn], []).append(o)
        else:
            nm.setdefault(kn, []).append(o)
    xmods = []
    for mid, os_ in xu.items():
        kx = 0
        while os.path.exists(LP + 'X%05d_%02d.lean' % (mid, kx)) and 'X%05d_%02d' % (mid, kx) not in own:
            kx += 1
        name = 'X%05d_%02d' % (mid, kx)
        for k, o in enumerate(os_):
            o['target'] = dict(module=PFX + name, model=mid, use=k)
        xmods.append(dict(name=name, model=mid, uses=[o['use'] for o in os_]))
    news = []
    for t, (kn, os_) in enumerate(nm.items()):
        nid = FIRST_NEW + t
        if os.path.exists(LP + 'M%05d.lean' % nid) and 'M%05d' % nid not in own:
            raise SystemExit('STOP: M%05d.lean exists' % nid)
        for k, o in enumerate(os_):
            o['target'] = dict(module=PFX + ('M%05d' % nid if k < MAXU else 'U%05d_%02d' % (nid, k // MAXU - 1)),
                               model=nid, use=k)
        news.append(dict(id=nid, d=os_[0]['d'], nodes=os_[0]['nodes'], uses=[o['use'] for o in os_]))
    for o in built:
        if 'dup_of' in o:
            o['target'] = first[o['dup_of']]['target']
            o['dup_of'] = True
        o.pop('d', None)
    json.dump(dict(built=built, xmods=xmods, news=news, B=B, gaps=[list(k) for k in gaps],
                   remove=[list(k) for k in sorted(remove)], nocert=sorted(nocert), dkeys=[skey(k) for k in dkeys],
                   keysA=[skey(k) for k in keysA], alts=alts, gapsout=gapsout, stats=dict(stats)), open(PLAN, 'w'))
    print('PLAN DONE built uses', len(built), 'X modules', len(xmods), 'X uses', sum(len(x['uses']) for x in xmods),
          'new models', len(news), 'new model uses', sum(len(x['uses']) for x in news), 'nodes',
          sum(x['nodes'] for x in news), 'real gaps', len(gapsout), 'incomplete B',
          sum(1 for v in B.values() if v['why_not']), '%.0f s' % (time.time() - t0), flush=True)


# ---------------------------------------------------------------------------------------------------------- regroup
def regroup():
    """A planned new model whose content (all fields but the order) equals a written model (source exists, not
    rejected, has a certificate, not compiled clean yet) becomes an extra use in an X module on that model; the X
    module waits (wd/l9/prod/pending_x2.txt at commit) until l9_xwatch.py sees the model's last compile clean."""
    if os.path.exists(COMMITTED):
        raise SystemExit('STOP: committed')
    P = json.load(open(PLAN))
    allm = {}
    for m in json.load(open(os.path.join(WD, 'models.json'))):
        allm[m['id']] = m
    um = json.load(open(os.path.join(WD, 'unm_models.json')))
    for m in um['new']:
        allm[m['id']] = m
    for fn in ('t653_models.json', 'repair_models.json'):
        for m in json.load(open(os.path.join(WD, fn))):
            allm[m['id']] = m
    dead = set(REJ) | set(P['nocert'])
    sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
    import l9_f4groups as FG
    import l9_xwatch as XW
    tried = FG.last_results()       # modules with a runner row: clean ones were reused by plan, failed ones are not
    outs, queued = XW.manifests()   # module names in any queue manifest
    written = {}
    for mid in sorted(allm):
        name = 'M%05d' % mid
        if mid not in dead and os.path.exists(LP + name + '.lean') and name not in tried and name in queued:
            written.setdefault(key_noorder(allm[mid]['d']), mid)
    taken = set(x['name'] for x in P['xmods'])
    own = set(x['name'] for x in P['xmods'] if x.get('wait'))
    keep, moved, remap = [], 0, {}
    for nmod in P['news']:
        mid = written.get(key_noorder(nmod['d']))
        if mid is None:
            keep.append(nmod)
            continue
        kx = 0
        while (os.path.exists(LP + 'X%05d_%02d.lean' % (mid, kx)) and 'X%05d_%02d' % (mid, kx) not in own) or \
                'X%05d_%02d' % (mid, kx) in taken:
            kx += 1
        name = 'X%05d_%02d' % (mid, kx)
        taken.add(name)
        P['xmods'].append(dict(name=name, model=mid, uses=nmod['uses'], wait=True))
        for k in range(len(nmod['uses'])):
            remap[(nmod['id'], k)] = dict(module=PFX + name, model=mid, use=k)
        moved += 1
    for t, nmod in enumerate(keep):
        nid = FIRST_NEW + t
        for k in range(len(nmod['uses'])):
            remap[(nmod['id'], k)] = dict(module=PFX + ('M%05d' % nid if k < MAXU else
                                                       'U%05d_%02d' % (nid, k // MAXU - 1)), model=nid, use=k)
        nmod['id'] = nid
    for o in P['built']:
        t = o['target']
        if t['model'] >= FIRST_NEW and (t['model'], t['use']) in remap:
            o['target'] = remap[(t['model'], t['use'])]
    P['news'] = keep
    json.dump(P, open(PLAN, 'w'))
    print('REGROUP DONE new models kept', len(keep), 'nodes', sum(x['nodes'] for x in keep), 'moved to waiting X',
          moved, 'X modules', len(P['xmods']), 'waiting', sum(1 for x in P['xmods'] if x.get('wait')), flush=True)


# ---------------------------------------------------------------------------------------------------------- write
def write():
    sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
    import l9_lmof as LO
    LO.C.CLASS_KEY['T653'] = 24
    LO.CODE['T653'] = 21
    import l9_prod as PR
    import l9_unm4
    P = json.load(open(PLAN))
    if P['gapsout'] or any(v['why_not'] for v in P['B'].values()):
        raise SystemExit('STOP: the plan has real gaps or incomplete arrangements')
    for nmod in P['news']:
        cc = PR.checked_cert(nmod['d'])
        if cc is None or cc[2] != nmod['nodes'] or cc[0]['order'] != nmod['d']['order']:
            raise SystemExit('STOP: certificate of new model %d changed' % nmod['id'])
        text, nb, ns = PR.module_text(nmod['id'], cc[0], nmod['uses'], cc[1], 1200, cc[2], 'P')
        open(LP + 'M%05d.lean' % nmod['id'], 'w').write(text)
        for name, t in PR.use_modules(nmod['id'], nmod['uses'], 'P'):
            open(LP + name + '.lean', 'w').write(t)
        print('wrote M%05d' % nmod['id'], len(nmod['uses']), 'uses', nmod['nodes'], 'nodes', flush=True)
    for xm in P['xmods']:
        name, text = l9_unm4.xmodule(xm['model'], int(xm['name'].split('_')[1]), xm['uses'])
        assert name == xm['name']
        open(LP + name + '.lean', 'w').write(text)
        print('wrote', name, len(xm['uses']), 'uses', flush=True)
    remove = set(tuple(x) for x in P['remove'])
    lines, removed = [], 0
    for line in open(os.path.join(WD, 'use_index.jsonl')):
        u = json.loads(line)
        if (u['model'], u['use']) in remove:
            removed += 1
            continue
        lines.append(line if line.endswith('\n') else line + '\n')
    added = collections.Counter()
    done = set()

    def add(cls, ori, gl, word, e, why):
        if (e['module'], e['use']) in done:
            return
        done.add((e['module'], e['use']))
        lines.append(json.dumps(dict(cls=cls, ori=ori, gl=gl, word=word, module=e['module'], model=e['model'],
                                     use=e['use'], W=e['W'], tool=e['tool'], pair=e['pair'], point=e['point'],
                                     arr=e['arr'])) + '\n')
        added[why] += 1
    for o in P['built']:
        t, u = o['target'], o['use']
        add(u['a'][0], u['a'][1], u['a'][2], u['a'][3],
            dict(module=t['module'], model=t['model'], use=t['use'], W=u['W'], tool=u['tool'], pair=u['j'],
                 point=u['i'], arr=u['s']), o['why'])
    for kk, b in P['B'].items():
        cls, ori, gl, word = json.loads(kk)
        for e in b['keep'] + b['fixed']:
            add(cls, ori, gl, word, e, 'B kept' if e in b['keep'] else 'B moved')
    tmp = NEWIDX + '.tmp'
    open(tmp, 'w').write(''.join(lines))
    os.replace(tmp, NEWIDX)
    json.dump(dict(removed=removed, added=dict(added), lines=len(lines)), open(os.path.join(WD, 'altfam_write.json'),
                                                                                'w'))
    print('WRITE DONE new models', len(P['news']), 'X modules', len(P['xmods']), 'index: removed', removed,
          'added', dict(added), 'lines', len(lines), '->', NEWIDX, flush=True)


# ---------------------------------------------------------------------------------------------------------- check
def check():
    def load(path, strip=True):
        src = open(path).read()
        if strip:
            src = src.rsplit('\nmain()', 1)[0]
        g = {'__name__': 'r3p_check', '__file__': path}
        exec(compile(src, path, 'exec'), g)
        return g
    P = json.load(open(PLAN))
    wst = json.load(open(os.path.join(WD, 'altfam_write.json')))
    os.makedirs(SCR, exist_ok=True)
    for fn in ('plc_all2.jsonl', 'plc_all3_m.jsonl'):
        shutil.copyfile(RPW + fn, SCR + fn)
    M4 = load(RPS + 'plc_match4.py')
    M4['W'] = SCR
    M4['IDX'] = NEWIDX
    buf = io.StringIO()
    with contextlib.redirect_stdout(buf):
        M4['main']()
    st = json.loads(buf.getvalue().strip().splitlines()[-1])
    deadm = set(REJ) | set(P['nocert'])
    changed = set(P['keysA']) | set(P['dkeys']) | set(P['B'].keys())
    on_dead, n = 0, 0
    recs = []
    for line in open(SCR + 'plc_all4_m.jsonl'):
        r = json.loads(line)
        n += 1
        for e in r['runl']:
            if e[0] in deadm or int(re.sub(r'\D', '', e[3] or 'M0')[:5] or 0) in deadm:
                on_dead += 1
        for e in r['fam2']:
            if e[0] in deadm or int(re.sub(r'\D', '', e[7] or 'M0')[:5] or 0) in deadm:
                on_dead += 1
        if skey(akey(r['order'], r['ori'], r['gl'], r['word'])) in changed:
            recs.append(r)
    F2 = load(RPS + 'plc_fam2.py')
    cur = {}
    for line in open(RPW + 'plc_all4_f2.jsonl'):
        r = json.loads(line)
        cur[(r['module'], r['code'], tuple(r['order']), tuple(r['ori']), tuple(r['gl']), r['word'])] = r
    res = collections.Counter()
    gaps = set(tuple(x) for x in P['gaps'])
    okA = set()
    worse = []
    leaves = [json.loads(l) for l in open(os.path.join(WD, 'leafalt.jsonl'))]
    lset = set((lf['module'], lf['code'], tuple(lf['order']), tuple(lf['ori']), tuple(lf['gl']), lf['word'])
               for lf in leaves)
    with open(os.path.join(WD, 'leafalt_fam2.jsonl.tmp'), 'w') as fo:
        for r in recs:
            sk = skey(akey(r['order'], r['ori'], r['gl'], r['word']))
            g = 'A' if sk in P['keysA'] else ('D' if sk in P['dkeys'] else 'B')
            ident = (r['module'], r['code'], tuple(r['order']), tuple(r['ori']), tuple(r['gl']), r['word'])
            if r['runl']:
                res[g + ' runl'] += 1
                if g != 'B' or ident in lset:
                    fo.write(json.dumps(r) + '\n')
                continue
            F2['fam_one'](r)
            ok = bool(r['cpuse']) and r['fam_ok'] and r['occ_ok'] and \
                not any((c[0], c[1]) in gaps or c[0] in deadm for c in r['cpuse'])
            res[g + (' family ok' if ok else ' family NOT ok')] += 1
            if ok:
                okA.add(ident)
            c = cur.get(ident)
            if g == 'B' and c is not None and c.get('fam_ok') and c.get('occ_ok') and not ok:
                worse.append(ident)
            if g != 'B' or ident in lset:
                fo.write(json.dumps(r) + '\n')
    os.replace(os.path.join(WD, 'leafalt_fam2.jsonl.tmp'), os.path.join(WD, 'leafalt_fam2.jsonl'))
    missA = [(lf['module'], lf['code']) for lf in leaves
             if (lf['module'], lf['code'], tuple(lf['order']), tuple(lf['ori']), tuple(lf['gl']), lf['word'])
             not in okA]
    passed = (st.get('leaf_fallback', 0) == 0 and st.get('leaf_none', 0) == 0 and st.get('k_mismatch', 0) == 0 and
              on_dead == 0 and not missA and not worse and wst['removed'] == len(P['remove']))
    out = dict(passed=passed, match4=st, records=n, uses_on_rejected=on_dead, fam=dict(res), missA=missA,
               worse=[list(x) for x in worse][:20], n_worse=len(worse), removed=wst['removed'],
               remove_planned=len(P['remove']), added=wst['added'], lines=wst['lines'])
    json.dump(out, open(CHECK, 'w'))
    print('CHECK', json.dumps(out), flush=True)


# ---------------------------------------------------------------------------------------------------------- commit
def commit():
    sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
    import l9_q
    P = json.load(open(PLAN))
    C = json.load(open(CHECK))
    if not C['passed'] or os.path.getmtime(CHECK) < os.path.getmtime(NEWIDX):
        raise SystemExit('STOP: no passed check for the current candidate')
    items = []
    for nmod in P['news']:
        items.append((3.0 + nmod['nodes'] * 0.0037 + 0.2 * len(nmod['uses']), ['L9/P/M%05d' % nmod['id']] +
                      ['L9/P/U%05d_%02d' % (nmod['id'], k) for k in range((len(nmod['uses']) - 1) // MAXU)]))
    for xm in P['xmods']:
        if not xm.get('wait'):
            items.append((3.0 + 0.2 * len(xm['uses']), ['L9/P/' + xm['name']]))
    waiting = [xm['name'] for xm in P['xmods'] if xm.get('wait')]
    lanes = ['l9a', 'l9b', 'l9c']
    load = {ln: 0.0 for ln in lanes}
    per = {ln: [] for ln in lanes}
    for e, mods in sorted(items, key=lambda t: -t[0]):
        ln = min(lanes, key=lambda x: load[x])
        load[ln] += e
        per[ln].append((e, mods))
    os.replace(NEWIDX, os.path.join(WD, 'use_index.jsonl'))
    open(os.path.join(WD, 'pending_x2.txt'), 'w').write(''.join(x + '\n' for x in waiting))
    print('waiting X modules (pending_x2.txt, queued by l9_xwatch.py):', len(waiting), flush=True)
    open(COMMITTED, 'w').write(time.strftime('%Y-%m-%d %H:%M:%S') + '\n')
    print('use_index.jsonl replaced: lines', C['lines'], 'removed', C['removed'], 'added', C['added'], flush=True)
    for ln in lanes:
        cur, cs, kq = [], 0.0, 0
        for e, mods in per[ln]:
            if cur and cs + e > 1800:
                kq += 1
                print('queued', l9_q.queue('q_0000_%s_ba%02d' % (ln, kq), cur, outdir=os.path.join(WD, 'out', ln)),
                      len(cur), '%.0f s' % cs, flush=True)
                cur, cs = [], 0.0
            cur += mods
            cs += e
        if cur:
            kq += 1
            print('queued', l9_q.queue('q_0000_%s_ba%02d' % (ln, kq), cur, outdir=os.path.join(WD, 'out', ln)),
                  len(cur), '%.0f s' % cs, flush=True)
    print('COMMIT DONE loads (s)', {k: round(v) for k, v in load.items()}, flush=True)


if __name__ == '__main__':
    dict(plan=plan, regroup=regroup, write=write, check=check, commit=commit)[sys.argv[1]]()
