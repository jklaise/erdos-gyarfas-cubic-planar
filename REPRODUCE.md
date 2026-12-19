# How to check the proof yourself

Checking the proof means building it from its sources: when Lean builds a module, its kernel checks every
proof in it. The build log then reports the axioms of every theorem that has a `#print axioms` command.

## What you need

| | Recommended | Notes |
|---|---|---|
| Processor | many cores | our build used about 225 hours of CPU time in all (214 hours of module build time) |
| Memory | about 5 GB per parallel Lean process | for example 256 GB for 48 to 64 processes |
| Disk | about 220 GB free | or about 140 GB with `DELETE_C_FILES=1` (see below) |
| Software | `git`, `elan` (https://github.com/leanprover/elan), `python3` | `elan` installs Lean v4.36.0 from `lean-toolchain` |
| Network | to download Mathlib's prebuilt files once | several GB |

How long it takes, from the module build times of our clean build (214 hours in all):

| Parallel Lean processes | Lower limit of the build time |
|---|---|
| 8 | 26.7 hours (our build on a laptop took 27 hours) |
| 16 | 13.4 hours |
| 32 | 6.7 hours |
| 64 | 3.3 hours |
| 128 or more | 2.2 hours (the longest chain of imports) |

The real time is somewhat longer than these limits, because Lake cannot always keep every process busy.
On a rented cloud machine with 64 cores and 256 GB of memory, expect roughly 4 to 6 hours.
GitHub's free CI runners are too small (4 cores and a limit of 6 hours for one job).

## Steps

```sh
git clone https://github.com/jklaise/erdos-gyarfas-cubic-planar.git
cd erdos-gyarfas-cubic-planar
scripts/reproduce.sh 32        # 32 parallel Lean processes; the default is one per CPU core
```

The script:

1. runs `lake exe cache get`, which downloads Mathlib's prebuilt files (set `SKIP_CACHE=1` to skip this);
2. builds `Erdos64`, `SolutionPlanar` and `ChallengePlanar` from their sources with
   `lake build --no-ansi Erdos64:elabArts SolutionPlanar:elabArts ChallengePlanar:elabArts`, and writes the
   output to `build_<date>.log`;
3. checks the log with `scripts/check_build_log.py`: the build succeeded, no module failed, every axiom
   report in the log lists only `propext`, `Classical.choice` and `Quot.sound`, no proof uses `sorry`, and
   the main theorems have reports.

It ends with `REPRODUCTION OK` or `REPRODUCTION NOT OK`.

To save disk, run `DELETE_C_FILES=1 scripts/reproduce.sh 32`. Lake writes a C file for every module
(about 81 GB in all), which proof checking does not use. With this option, `scripts/delete_c_files.py`
deletes the C files of finished modules every 5 minutes. A later `lake build` then compiles every module
again, because Lake treats a module without its C file as out of date.

Our own run of the build is in `checks/build/` (log, timing and the result of the check).

Not tested in this form: the script was written after our build. Our build ran the same `lake build`
command, but with Mathlib already built on the machine, so the step `lake exe cache get` was not run by
us. If you prefer not to trust Mathlib's prebuilt files, build Mathlib from source first (for example
with `lake build Mathlib`); this adds some hours of CPU time.

## What else to check

- The statements: `ChallengePlanar.lean` (the two theorems, with `sorry`) and `Erdos64/Planar/Defs.lean`
  (81 lines; the definition of planar graphs by rotation systems). These files and the Mathlib
  definitions that they use are what a reader must compare with the usual definitions. The paper
  (`paper/main.pdf`, Section 2) explains the definitions, and `checks/planarity/` compares the definition
  of planarity with a standard planarity test on all small graphs.
- `SolutionPlanar.lean` restates the two theorems with the same names and proves them, so that
  `lake comparator` (with `comparator.json`) can check that the proofs prove exactly the statements of
  `ChallengePlanar.lean` with the three permitted axioms. With Lean v4.36.0 this command needs
  `bubblewrap`, so it runs on Linux, and it does its own clean build. We have not run it.
- A second pass by Lean's kernel: `lake env leanchecker <Module>` replays the declarations of one module.
  In our samples it took about as long as building the module, so a replay of all modules in parallel
  costs about as much as the build.
- Independent kernels (for example `con-ron`, which ships with Lean): they accept the samples that we
  tried, but are far slower on parts of this proof. On the shared base of the local models of faces of
  length 17 (`Erdos64/Planar/L9/`), `con-ron` needed 3.9 hours, while Lean builds those modules in a few
  seconds each. A full replay with them is not practical as the proof stands.
