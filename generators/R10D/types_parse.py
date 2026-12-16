"""R10D: parse the 36 cluster types of HK/S3/TypeData.lean (read only) and build the 72 oriented types.

Each type: name, n, faces (cyclic vertex lists), path, outer, rows, rowSizes, topSizes.
mirror(X): faces reversed, path reversed, outer reversed, rows reversed (as in TypeData.lean).
Checks: the parsed data reproduce rowSizes and topSizes (the same check as ClusterType.wf).
"""
import re

TYPEDATA = '/Users/janis.klaise/git/collatz/erdos64/lean/Erdos64/Planar/HK/S3/TypeData.lean'


def _parse_list(s):
    s = s.strip()
    return eval(s)  # lists of ints only (checked by the regex below)


def load_types():
    txt = open(TYPEDATA).read()
    out = []
    for m in re.finditer(r'def (hk\d\d) : ClusterType where(.*?)(?=\n/--|\ndef |\n/-!)', txt, re.S):
        key, body = m.group(1), m.group(2)
        d = {'key': key}
        name = re.search(r'name := "(.*)"\n', body).group(1)
        d['name'] = name.replace('\\"', '"')
        for fld in ('n', ):
            d[fld] = int(re.search(r'\b' + fld + r' := (\d+)', body).group(1))
        for fld in ('faces', 'path', 'outer', 'rows', 'rowSizes', 'topSizes'):
            mm = re.search(r'\b' + fld + r' := (\[[\[\]\d,\s]*\])', body, re.S)
            assert mm, (key, fld)
            raw = mm.group(1)
            assert re.fullmatch(r'[\[\]\d,\s]*', raw)
            d[fld] = _parse_list(raw)
        out.append(d)
    keys = [d['key'] for d in out]
    assert keys == ['hk%02d' % i for i in range(1, 37)], keys
    for d in out:
        check(d)
    return out


def mirror(d):
    e = dict(d)
    e['key'] = d['key'] + 'm'
    e['name'] = d['name'] + ' (mirror)'
    e['faces'] = [list(reversed(F)) for F in d['faces']]
    e['path'] = list(reversed(d['path']))
    e['outer'] = list(reversed(d['outer']))
    e['rows'] = list(reversed(d['rows']))
    e['rowSizes'] = list(reversed(d['rowSizes']))
    check(e)
    return e


def check(d):
    faces = d['faces']
    assert d['rowSizes'] == [len(faces[r]) for r in d['rows']], d['key']
    tops = [len(faces[i]) for i in range(len(faces)) if i not in d['rows']]
    assert d['topSizes'] == tops, d['key']
    assert d['outer'][0] == d['path'][-1] and d['outer'][-1] == d['path'][0]
    assert len(d['rows']) + 1 == len(d['path'])


def oriented_types():
    base = load_types()
    return base + [mirror(d) for d in base]


if __name__ == '__main__':
    ts = oriented_types()
    print(len(ts), 'oriented types')
    for d in ts[:36]:
        print(d['key'], d['name'], 'p =', len(d['path']), 'rows', d['rowSizes'], 'tops', d['topSizes'])
