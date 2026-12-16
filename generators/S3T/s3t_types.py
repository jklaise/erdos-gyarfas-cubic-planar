"""Reads the 36 cluster types of Heckman-Krakovski section 3 from the Lean file TypeData.lean.

Track S3T. The Lean file is generated from types_frozen_2026-11-29.py by H3I. This reader only
parses the literal fields `faces`, `path`, `outer`, `rows`, `name`, `n` of each `def hkNN`.
"""
import re, sys

LEAN_TYPES = "/Users/janis.klaise/git/collatz/erdos64/lean/Erdos64/Planar/HK/S3/TypeData.lean"


def _nat_list(s):
    s = s.strip()
    assert s.startswith('[') and s.endswith(']'), s
    body = s[1:-1].strip()
    if not body:
        return []
    return [int(x) for x in body.split(',')]


def _list_of_lists(s):
    s = s.strip()
    assert s.startswith('[') and s.endswith(']'), s
    inner = s[1:-1]
    out = []
    for m in re.finditer(r'\[([^\[\]]*)\]', inner):
        out.append(_nat_list('[' + m.group(1) + ']'))
    return out


def read_types(path=LEAN_TYPES):
    """Return dict key (1..36) -> dict(name, n, faces, path, outer, rows)."""
    text = open(path, encoding='utf-8').read()
    types = {}
    for m in re.finditer(r'^def hk(\d\d) : ClusterType where\n(.*?)(?=^\S|\Z)', text, re.M | re.S):
        key = int(m.group(1))
        body = m.group(2)
        fields = {}
        cur = None
        for line in body.splitlines():
            s = line.strip()
            mm = re.match(r'^(name|n|faces|path|outer|rows|rowSizes|topSizes) := (.*)$', s)
            if mm:
                cur = mm.group(1)
                fields[cur] = mm.group(2)
            elif cur is not None and s:
                fields[cur] += ' ' + s
        name = fields['name'].strip().strip('"')
        types[key] = dict(
            key=key,
            name=name,
            n=int(fields['n']),
            faces=_list_of_lists(fields['faces']),
            path=_nat_list(fields['path']),
            outer=_nat_list(fields['outer']),
            rows=_nat_list(fields['rows']),
        )
    return types


def mirror(t):
    """The mirror image: faces reversed, path/outer/rows reversed (as in ClusterType.mirror)."""
    n = len(t['faces'])
    return dict(key=t['key'], name=t['name'] + ' (mirror)', n=t['n'],
                faces=[list(reversed(F)) for F in t['faces']],
                path=list(reversed(t['path'])), outer=list(reversed(t['outer'])),
                rows=list(reversed(t['rows'])))


if __name__ == '__main__':
    T = read_types()
    print(len(T), 'types')
    for k in sorted(T)[:3]:
        print(T[k])
    print(mirror(T[2]))
