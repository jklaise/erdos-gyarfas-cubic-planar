"""TDX item 2: generate the hnorm-free W path. Copies every Realization-dependent declaration of the listed files
into new TdxW*.lean files, renames every copied declaration with suffix W, removes hL128, and patches hnorm."""
import re, sys, json
SRC = '/Users/janis.klaise/git/collatz/erdos64/lean/Erdos64/Planar/HK/S3/'
OUTDIR = sys.argv[1] if len(sys.argv) > 1 else SRC
# (original module, W module) in dependency order
FILES = [('TreeSound', 'TdxWSound'), ('TreeReal', 'TdxWReal'), ('TreeT1', 'TdxWT1'),
         ('LeafFaces', 'TdxWLeafFaces'), ('LeafItems', 'TdxWLeafItems'), ('LeafSub', 'TdxWLeafSub'),
         ('TreeShortenCompose', 'TdxWShorten'), ('TdxShortT1Full', 'TdxWShortT1Full'),
         ('TdxShortH23', 'TdxWShortH23'), ('TdxShortH234', 'TdxWShortH234'), ('TdxShortXR', 'TdxWShortXR'),
         ('TdxNoContact', 'TdxWNoContact'), ('TdxUsedER', 'TdxWUsedER')]
SEEDS = {'Realization', 'realOf', 'Good', 'CtcHyp', 'XLeafTransfersR'}
EXCLUDE = {'MaxPremises', 'maxroot_sound', 'SamePremises', 'sameroot_sound', 'maxPremises_false',
           'same_eq_of_premises', 'chkTop_sound', 'contactUsed', 'contactUsed_iff', 'ctcHyp_contact',
           'chkTop_contact_sound', 't1_sound', 'entry_face_eq'}
DECL_RE = re.compile(r'^(?:@\[[^\]]*\]\s*)?(?:private\s+)?(?:noncomputable\s+)?(theorem|def|lemma|structure|abbrev|instance|inductive)\s+([A-Za-z_][A-Za-z0-9_\'.]*)')
TOP_RE = re.compile(r'^(?:(?:theorem|def|lemma|structure|abbrev|instance|inductive|private|noncomputable|mutual|end|namespace|section|variable|open|set_option|attribute)\b|#print|/--|/-!|@\[)')

def parse(text):
    lines = text.split('\n')
    # header: up to and including the first 'variable' line block or the first declaration
    blocks, cur = [], []
    i = 0
    pend_doc = []
    items = []  # (kind, names, text)
    header = []
    in_header = True
    in_mutual = False
    for ln in lines:
        top = bool(TOP_RE.match(ln)) or ln.startswith('open Classical in')
        if in_mutual:
            cur.append(ln)
            if ln.startswith('end') and ln.strip() == 'end':
                items.append(('mutual', cur)); cur = []; in_mutual = False
            continue
        if top:
            if ln.startswith('/--') or ln.startswith('open Classical in') or ln.startswith('@['):
                # attaches to the next declaration
                if cur:
                    items.append(('block', cur)); cur = []
                pend_doc.append(ln)
                if ln.startswith('/--') and '-/' not in ln:
                    # multi-line docstring: keep collecting into pend_doc until '-/'
                    pend_doc.append('__DOCOPEN__')
                continue
            if cur:
                items.append(('block', cur)); cur = []
            if ln.startswith('mutual'):
                in_mutual = True
                cur = pend_doc + [ln]; pend_doc = []
                continue
            cur = [x for x in pend_doc if x != '__DOCOPEN__'] + [ln]; pend_doc = []
        else:
            if pend_doc and pend_doc[-1] == '__DOCOPEN__':
                pend_doc.insert(len(pend_doc) - 1, ln)
                if '-/' in ln:
                    pend_doc.pop()  # close
                continue
            cur.append(ln)
    if cur: items.append(('block', cur))
    return items

def names_of(block_lines):
    out = []
    for ln in block_lines:
        m = DECL_RE.match(ln)
        if m: out.append(m.group(2))
    return out

def word_re(name):
    return re.compile(r'(?<![A-Za-z0-9_\'.])' + re.escape(name) + r'(?![A-Za-z0-9_\'])')

texts = {o: open(SRC + o + '.lean').read() for o, _ in FILES}
parsed = {o: parse(texts[o]) for o, _ in FILES}
# W-needed names: fixpoint
wneed = set()
changed = True
while changed:
    changed = False
    for o, _ in FILES:
        for kind, bl in parsed[o]:
            nm = names_of(bl)
            if not nm: continue
            txt = '\n'.join(bl)
            if any(n in wneed for n in nm): continue
            body_mentions = any(word_re(s).search(txt) for s in SEEDS | wneed)
            if body_mentions and not any(n in EXCLUDE for n in nm):
                wneed |= set(nm); changed = True
wneed |= {'Realization', 'Good', 'CtcHyp'} - EXCLUDE
sys.stderr.write('W names (%d): %s\n' % (len(wneed), ' '.join(sorted(wneed))))
ren = sorted(wneed, key=len, reverse=True)
rx = [(word_re(n), n + 'W') for n in ren]

HNORM_OLD = "  hnorm : ∀ (i s : ℕ) (cyc : List ℕ), (faceList P)[i]? = some (s, cyc) → cyc.length ≤ 128"
HNORM_NEW = "  hnormS : ∀ (i s : ℕ) (cyc : List ℕ), (faceList P)[i]? = some (s, cyc) → s ≠ 0 → cyc.length ≤ 128"
L13_OLD = """  have hnj : H.Normal (H.ρ.face (Rl.Dr j)) := by
    apply H.normal_of_faceLen_le
    rw [Rl.hlen j sj Fj hfj']
    exact Rl.hnorm j sj Fj hfj'"""
L13_NEW = """  have hij : i ≠ j := by
    intro hij
    subst hij
    exact hFG rfl
  have hnor : H.Normal (H.ρ.face (Rl.Dr i)) ∨ H.Normal (H.ρ.face (Rl.Dr j)) := by
    by_cases hsj : sj = 0
    · left
      have hsi : si ≠ 0 := by
        intro hsi
        rcases faceList_side P hfi' with ⟨hi0, -⟩ | ⟨-, -, hs1⟩ | ⟨-, hs2⟩
        · rcases faceList_side P hfj' with ⟨hj0, -⟩ | ⟨-, -, hs1'⟩ | ⟨-, hs2'⟩
          · exact hij (hi0.trans hj0.symm)
          · omega
          · omega
        · omega
        · omega
      apply H.normal_of_faceLen_le
      rw [Rl.hlen i si Fi hfi']
      exact Rl.hnormS i si Fi hfi' hsi
    · right
      apply H.normal_of_faceLen_le
      rw [Rl.hlen j sj Fj hfj']
      exact Rl.hnormS j sj Fj hfj' hsj"""
REALOF_HNORM_OLD = """  hnorm := by
    intro i s cyc h
    rcases faceList_cases c1.T c2.T L a order i s cyc h with ⟨-, -, rfl⟩ |
      ⟨k, hk, -, -, rfl⟩ | ⟨k, hk, -, -, rfl⟩
    · simpa using hL128"""
REALOF_HNORM_NEW = """  hnormS := by
    intro i s cyc h hs
    rcases faceList_cases c1.T c2.T L a order i s cyc h with ⟨-, hs0, rfl⟩ |
      ⟨k, hk, -, -, rfl⟩ | ⟨k, hk, -, -, rfl⟩
    · exact absurd hs0 hs"""

def patch(txt):
    txt = txt.replace(HNORM_OLD, HNORM_NEW)
    if L13_OLD in txt:
        txt = txt.replace(L13_OLD, L13_NEW).replace('H.lemma13 _ _ hFG (Or.inr hnj)', 'H.lemma13 _ _ hFG hnor')
    txt = txt.replace(REALOF_HNORM_OLD, REALOF_HNORM_NEW)
    txt = txt.replace('exact Rl.hnorm i s F hi', 'exact Rl.hnormS i s F hi hs')
    txt = re.sub(r' \(hL128 : L ≤ 128\)', '', txt)
    txt = re.sub(r'(?<![A-Za-z0-9_])hL128(?![A-Za-z0-9_])', '', txt)
    return txt

def rename(txt):
    for r, new in rx:
        txt = r.sub(new, txt)
    return txt

prev_w = None
report = {}
for o, w in FILES:
    text = texts[o]
    # header: namespace, open, variable lines from the original
    hdr = [ln for ln in text.split('\n') if ln.startswith('namespace ') or ln.startswith('open ') and not ln.startswith('open Classical in') or ln.startswith('variable ')]
    ns = [ln for ln in hdr if ln.startswith('namespace ')]
    opens = [ln for ln in hdr if ln.startswith('open ')]
    vars_ = [ln for ln in hdr if ln.startswith('variable ')]
    body = []
    copied = []
    for kind, bl in parsed[o]:
        nm = names_of(bl)
        if nm and all(n in wneed for n in nm):
            t = '\n'.join(bl)
            t = '\n'.join(x for x in t.split('\n') if not x.startswith('#print'))
            t = rename(patch(t))
            body.append(t)
            copied += nm
    imports = ['public import Erdos64.Planar.HK.S3.' + o]
    if prev_w: imports.append('public import Erdos64.Planar.HK.S3.' + prev_w)
    out = ['/-', 'Erdős Problem 64 for cubic planar graphs: hnorm-free copy of the Realization part of `%s.lean`' % o,
           '(Track TDX, item 2: the W path). Generated by scratchpad/tdx/wgen/wcopy.py. Do not edit by hand.', '-/',
           'module', ''] + imports + ['', '@[expose] public section', ''] + ns + [''] + opens + [''] + vars_ + ['', '']
    out.append('\n\n'.join(body))
    out.append('')
    for n in copied:
        if not n.startswith('_'):
            out.append('#print axioms %sW' % n)
    out.append('')
    out.append('end ' + ns[0].split()[1])
    out.append('')
    open(OUTDIR + w + '.lean', 'w').write('\n'.join(out))
    report[w] = copied
    prev_w = w
json.dump(report, open('/private/tmp/claude-501/-Users-janis-klaise-git-collatz/39a370fc-91a0-42cb-9c28-f0b2dc2d6cbf/scratchpad/tdx/wgen/report.json', 'w'), indent=1)
for w, c in report.items():
    sys.stderr.write('%s: %d decls: %s\n' % (w, len(c), ' '.join(c)))
