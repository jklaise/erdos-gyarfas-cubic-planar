"""Check the log of a full build of this repository (the output of `lake build --no-ansi ...`).

It reports:
- whether Lake finished with "Build completed successfully";
- the number of project modules built, failed builds and error lines;
- every `#print axioms` report in the log (reports that wrap over several lines are joined), and whether
  each one lists only propext, Classical.choice and Quot.sound;
- every mention of sorryAx, and every "declaration uses `sorry`" warning outside ChallengePlanar.lean
  (which states the theorems with sorry on purpose);
- the axiom reports of the main theorems (the two theorems of ChallengePlanar.lean must have one).

Usage: python3 scripts/check_build_log.py build.log      (a .gz file is also accepted)
Exit code 0 if everything is as expected, 1 otherwise.
"""
import gzip
import re
import sys

STANDARD = {'propext', 'Classical.choice', 'Quot.sound'}
# The two theorems of ChallengePlanar.lean must have a report; the others are shown when the log has them.
REQUIRED = ['Erdos64.Planar.cubic_planar', 'Erdos64.Planar.cubic_planar_connected']
OTHERS = ['Erdos64.Planar.Top.Final.cubic_planar_le_seven', 'Erdos64.Planar.Top.Final.cubic_planar_connected_le_seven',
          'Erdos64.Planar.Top.Final.heckman_krakovski_vertex', 'Erdos64.Planar.Top.Final.heckman_krakovski',
          'Erdos64.Planar.Top.Final.hkCore']


def main(path):
    opener = gzip.open if path.endswith('.gz') else open
    with opener(path, 'rt', encoding='utf-8', errors='replace') as f:
        text = f.read()
    ok = True
    success = 'Build completed successfully' in text
    built = set(re.findall(r'^[✔ℹ⚠] \[\d+/\d+\] Built ((?:Erdos64|ChallengePlanar|SolutionPlanar)\S*)',
                           text, flags=re.M))
    failed = re.findall(r'^✖ .*$', text, flags=re.M)
    errors = re.findall(r'^error:|: error:', text, flags=re.M)
    print('build completed successfully: %s' % success)
    print('project modules built: %d | failed builds: %d | error lines: %d' % (len(built), len(failed), len(errors)))
    ok &= success and not failed and not errors
    reports = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", text, flags=re.S)
    no_axioms = re.findall(r"'([^']+)' does not depend on any axioms", text)
    axioms = {}
    bad = []
    for name, lst in reports:
        ax = {a.strip() for a in lst.replace('\n', ' ').split(',') if a.strip()}
        axioms[name] = ax
        if not ax <= STANDARD:
            bad.append((name, sorted(ax - STANDARD)))
    print('axiom reports: %d with axioms, %d without any axiom; reports with other axioms: %d'
          % (len(reports), len(no_axioms), len(bad)))
    for name, extra in bad[:20]:
        print('  NOT STANDARD: %s uses %s' % (name, ', '.join(extra)))
    ok &= not bad
    sorry_ax = text.count('sorryAx')
    # Lean writes "declaration uses `sorry`"; ChallengePlanar.lean has two such statements by design.
    warns = re.findall(r"^warning: ([^:\n]+):\d+:\d+: declaration uses [`']sorry[`']", text, flags=re.M)
    expected = [w for w in warns if w == 'ChallengePlanar.lean']
    other = [w for w in warns if w != 'ChallengePlanar.lean']
    print('mentions of sorryAx: %d | sorry warnings: %d in ChallengePlanar.lean (expected), %d elsewhere'
          % (sorry_ax, len(expected), len(other)))
    for w in sorted(set(other)):
        print('  SORRY in %s' % w)
    ok &= sorry_ax == 0 and not other
    for name in REQUIRED + OTHERS:
        if name in axioms:
            print('  %s: %s' % (name, ', '.join(sorted(axioms[name]))))
        elif name in REQUIRED:
            print('  %s: NO REPORT in this log' % name)
            ok = False
        else:
            print('  %s: no report in this log' % name)
    print('RESULT: %s' % ('OK' if ok else 'NOT OK'))
    return 0 if ok else 1


if __name__ == '__main__':
    if len(sys.argv) != 2:
        print(__doc__)
        sys.exit(2)
    sys.exit(main(sys.argv[1]))
