"""R3P (12-11): add the `lcF4` theorems to production modules that have not compiled yet (text transform; the
certificate is unchanged).
  l9_f4inline.py ID [ID ...]   for each L9/P/M<ID>.lean without `theorem f4 `: adds the import of LcF4, per block
      `g<x>_<b> : lcF4L M K<x>_<b> = true` after the K definition, per node `h<x> : lcF4 M (LC.node CH<x>) = true`
      after the CH definition, `f4` after `ref`, and the axioms line; the file is replaced atomically.
Prints one line per model: ID done|skip <reason>."""
import sys, os, re
P = '/Users/janis.klaise/git/collatz/erdos64/lean/Erdos64/Planar/L9/P'
TOK = re.compile(r'K\d+_\d+|\[LC\.node CH\d+\]')


def transform(src, mid):
    if re.search(r'^theorem f4 ', src, re.M):
        return None, 'has f4'
    lines = src.split('\n')
    out = []
    small = any(l.startswith('noncomputable def C : LC :=') for l in lines)
    for l in lines:
        out.append(l)
        if l == 'public import Erdos64.Planar.L9.LmWB':
            out.append('public import Erdos64.Planar.L9.LcF4')
            continue
        m = re.match(r'^noncomputable def K(\d+)_(\d+) : List LC := ', l)
        if m:
            x, b = m.group(1), m.group(2)
            out.append('theorem g%s_%s : lcF4L M K%s_%s = true := by decide +kernel' % (x, b, x, b))
            continue
        m = re.match(r'^noncomputable def CH(\d+) : List LC := (.*)$', l)
        if m:
            x, body = m.group(1), m.group(2)
            parts = []
            for t in TOK.findall(body):
                if t.startswith('K'):
                    parts.append('g' + t[1:])
                else:
                    parts.append('(lcF4L_one_true h%s)' % t[len('[LC.node CH'):-1])

            def nest(ps):
                return ps[0] if len(ps) == 1 else '(lcF4L_append_true %s %s)' % (ps[0], nest(ps[1:]))
            out.append('theorem h%s : lcF4 M (LC.node CH%s) = true := lcF4_node_true %s' % (x, x, nest(parts)))
            continue
        if l.startswith('theorem ref : lcRefuted M C = true'):
            out.append('theorem f4 : lcF4 M C = true := by decide +kernel')
            continue
        if l.startswith('theorem ref : lcRefuted M (LC.node CH0) = true'):
            out.append('theorem f4 : lcF4 M (LC.node CH0) = true := h0')
            continue
        m = re.match(r'^#print axioms (Erdos64\.Planar\.L9\.P\.M\d+)\.ref$', l)
        if m:
            out.append('#print axioms %s.f4' % m.group(1))
    txt = '\n'.join(out)
    if 'public import Erdos64.Planar.L9.LcF4' not in txt:
        return None, 'no LmWB import line'
    if not re.search(r'^theorem f4 ', txt, re.M):
        return None, 'no ref line'
    if not small and not re.search(r'^theorem h0 ', txt, re.M):
        return None, 'no CH0'
    return txt, 'ok'


def main():
    for a in sys.argv[1:]:
        mid = int(a)
        fn = os.path.join(P, 'M%05d.lean' % mid)
        src = open(fn).read()
        txt, why = transform(src, mid)
        if txt is None:
            print(mid, 'skip', why, flush=True)
            continue
        tmp = fn + '.f4tmp'
        open(tmp, 'w').write(txt)
        os.replace(tmp, fn)
        print(mid, 'done', flush=True)


if __name__ == '__main__':
    main()
