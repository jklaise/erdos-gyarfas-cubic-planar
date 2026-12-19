"""Delete build intermediates that proof checking does not use, to save disk space during a full build.

For each module whose Lake trace (.lake/build/lib/lean/<module>.trace) exists and is at least five minutes
old, delete .lake/build/ir/<module>.c, <module>.c.hash and <module>.setup.json. Nothing else is touched
(no .olean, .olean.private, .olean.server, .ilean, .ir or .trace file).

Warning: Lake treats a module whose C file is missing as out of date. After this script has run, a new
`lake build` compiles those modules again.

Usage (from the root of the repository): python3 scripts/delete_c_files.py
"""
import os
import sys
import time

ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), '..'))
LIB = os.path.join(ROOT, '.lake', 'build', 'lib', 'lean')
IR = os.path.join(ROOT, '.lake', 'build', 'ir')
SUFFIXES = ('.c.hash', '.setup.json', '.c')


def main():
    if not os.path.isdir(IR):
        print('no %s yet' % IR)
        return 0
    now = time.time()
    count = freed = 0
    for d, _, files in os.walk(IR):
        for f in files:
            for suf in SUFFIXES:
                if not f.endswith(suf):
                    continue
                rel = os.path.relpath(os.path.join(d, f[:-len(suf)]), IR)
                trace = os.path.join(LIB, rel + '.trace')
                if os.path.exists(trace) and now - os.path.getmtime(trace) >= 300:
                    path = os.path.join(d, f)
                    size = os.path.getsize(path)
                    os.remove(path)
                    count += 1
                    freed += size
                break
    print('%s deleted %d files, %.2f GB' % (time.strftime('%H:%M:%S'), count, freed / 1e9))
    return 0


if __name__ == '__main__':
    sys.exit(main())
