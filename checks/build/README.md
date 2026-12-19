# Clean build of 2026-12-17

- `clean_build_2026-12-17.log.gz`: the complete output of
  `lake build --no-ansi Erdos64:elabArts SolutionPlanar:elabArts ChallengePlanar:elabArts`
  from the sources, for the Lean files of commit 91774bb (the same Lean files as later commits, except
  `Erdos64/Planar/Top/FinalU7.lean` and the root file `Erdos64.lean`, which were added after this build).
- `clean_build_2026-12-17.time.txt`: the output of `/usr/bin/time -l` around the build. The user and system
  times are right; the "real" figure is not (the build ran from 2026-12-16 09:36 to 2026-12-17 16:42,
  with two pauses of 4.1 hours in all).
- `finalu7_compile_2026-12-17.txt`: `FinalU7.lean` and the new root file, compiled with `lean -o` against
  this build, with the axiom reports of the two new theorems.

## The run

- Lean v4.36.0, Mathlib v4.36.0, an Apple M3 Max laptop, at most 8 Lean processes at a time
  (`LEAN_NUM_THREADS=8`).
- Result: "Build completed successfully (43727 jobs)", 20,099 of 20,099 project modules, no failure.
- CPU time: 225.3 hours (773,091 s user and 37,950 s system). Running time: 27.0 hours. Largest memory use:
  about 22 GB for the whole build and 4.9 GB for one Lean process.
- The C files of finished modules were deleted during the build to save disk (about 81 GB; see
  `scripts/delete_c_files.py`). This does not change what is checked.

## Check of the log

`python3 scripts/check_build_log.py checks/build/clean_build_2026-12-17.log.gz` gives:

```text
build completed successfully: True
project modules built: 20099 | failed builds: 0 | error lines: 0
axiom reports: 21604 with axioms, 3273 without any axiom; reports with other axioms: 0
mentions of sorryAx: 0 | sorry warnings: 2 in ChallengePlanar.lean (expected), 0 elsewhere
  Erdos64.Planar.cubic_planar: Classical.choice, Quot.sound, propext
  Erdos64.Planar.cubic_planar_connected: Classical.choice, Quot.sound, propext
  Erdos64.Planar.Top.Final.cubic_planar_le_seven: no report in this log
  Erdos64.Planar.Top.Final.cubic_planar_connected_le_seven: no report in this log
  Erdos64.Planar.Top.Final.heckman_krakovski_vertex: Classical.choice, Quot.sound, propext
  Erdos64.Planar.Top.Final.heckman_krakovski: Classical.choice, Quot.sound, propext
  Erdos64.Planar.Top.Final.hkCore: Classical.choice, Quot.sound, propext
RESULT: OK
```

The two theorems without a report in this log are in `FinalU7.lean`; their reports are in
`finalu7_compile_2026-12-17.txt` (propext, Classical.choice, Quot.sound). The two `sorry` warnings are
the statements of `ChallengePlanar.lean`, which uses `sorry` on purpose; no proof imports that file.
