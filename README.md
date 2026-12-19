# The Erdős–Gyárfás conjecture for cubic planar graphs, in Lean 4

This repository contains a Lean 4 proof that every finite cubic planar graph has a cycle whose length is a
power of 2 (at least 4). This is the Erdős–Gyárfás conjecture (Erdős Problem 64) for the class of cubic planar
graphs. The general conjecture is still open.

Archive: https://doi.org/10.5281/zenodo.25327729. Paper: `paper/main.pdf`, also on Hexagon as
hexagon:2612.03434 (https://hexagonmath.org/abs/2612.03434).

## Main theorems

| Theorem | File | Statement |
|---|---|---|
| `Erdos64.Planar.cubic_planar` | `SolutionPlanar.lean` | A nonempty 3-regular planar graph has a cycle of length `2 ^ k` with `k ≥ 2`. |
| `Erdos64.Planar.cubic_planar_connected` | `SolutionPlanar.lean` | The same for a connected 3-regular planar graph. |
| `Erdos64.Planar.Top.Final.cubic_planar_le_seven` | `Erdos64/Planar/Top/FinalU7.lean` | A nonempty 3-regular planar graph has a cycle of length `2 ^ k` with `2 ≤ k ≤ 7`. |
| `Erdos64.Planar.Top.Final.cubic_planar_connected_le_seven` | `Erdos64/Planar/Top/FinalU7.lean` | The same for a connected 3-regular planar graph. |
| `Erdos64.Planar.Top.Final.heckman_krakovski_vertex` | `Erdos64/Planar/Top/FinalHKVertex.lean` | A 3-connected 3-regular planar graph has a cycle of length `2 ^ k` with `2 ≤ k ≤ 7`: the theorem of Heckman and Krakovski (Electron. J. Combin. 20(2) (2013) #P7), in their form (vertex connectivity, `IsThreeConnected`). |
| `Erdos64.Planar.Top.Final.heckman_krakovski` | `Erdos64/Planar/Top/FinalCore.lean` | The same for a 3-edge-connected 3-regular planar graph (Mathlib's `IsEdgeConnected 3`). |
| `Erdos64.Planar.Top.Final.hkCore` | `Erdos64/Planar/Top/FinalCore.lean` | No graph satisfies the interface `HK.HKData` (the core of the proof of Heckman and Krakovski). |

`ChallengePlanar.lean` has the two statements of `SolutionPlanar.lean` with `sorry`, for `lake comparator`
(configuration file `comparator.json`).

The definitions are those of Mathlib (`SimpleGraph`, `SimpleGraph.Walk.IsCycle`, `IsRegularOfDegree`,
`IsEdgeConnected`) and the definition of a planar graph in `Erdos64/Planar/Defs.lean`: a connected graph is
planar if it has no edge or has a rotation system that satisfies Euler's formula
`#V - #E + #faces = 2`; a graph is planar if each connected component is planar.

`IsThreeConnected G` (`Erdos64/Planar/ThreeConnected.lean`) is vertex 3-connectivity: `G` has at least 4
vertices, and for any vertices `a` and `b`, two vertices that are not `a` or `b` are joined by a walk that avoids
`a` and `b`. The same file proves that a 3-connected 3-regular graph is 3-edge-connected
(`isEdgeConnected_three_of_isThreeConnected`).

The theorems depend only on the axioms `propext`, `Classical.choice` and `Quot.sound` (`#print axioms`).

## Status (2026-12-17)

- Done: a clean build of this repository from its sources with `lake build` (finished 2026-12-17, Lean files
  of commit 91774bb). All 20,099 modules compiled. Each of the 21,604 `#print axioms` reports in the build
  lists only `propext`, `Classical.choice` and `Quot.sound` (or some of them), and no proof uses `sorry`. The
  file `Erdos64/Planar/Top/FinalU7.lean` was added after this build and compiled against it with `lean`.
- The log of this build and the check of its axiom reports are in `checks/build/`.
- Not done: a replay of the whole proof by Lean's `leanchecker` or by independent kernels, and a run of
  `lake comparator`. On samples, `leanchecker` takes about as long as the build of a module, while the
  independent kernel `con-ron` is far slower on parts of the proof (see `REPRODUCE.md`).

## Build

Requirements: `elan` with the toolchain in `lean-toolchain` (`leanprover/lean4:v4.36.0`). `lake build` gets
Mathlib v4.36.0 as pinned in `lake-manifest.json`. `REPRODUCE.md` explains how to build and check the whole
proof, with the script `scripts/reproduce.sh`.

The proof has about 20,000 modules and 3.5 GB of Lean source, most of it generated data (local models,
certificates and leaf proofs). The clean build of 2026-12-17 took about 225 CPU hours (27 hours with 8 parallel
jobs on an Apple M3 Max) and used at most about 22 GB of memory. It leaves about 118 GB of build products in
`.lake/build`, most of them `.olean.private` files (88 GB). Lake also writes a C file for each module, about
81 GB in all; these files are not needed to check the proof. To save disk space, they can be deleted after
each module is built, but Lake then treats the module as out of date, and a later `lake build` compiles it
again.

## Outline of the proof

- `Erdos64/Planar/Top/Final.lean`: the reduction of the conjecture for cubic planar graphs to one statement, the
  core `HKCoreStatement` (no graph satisfies the interface `HK.HKData`). The core is proved: `hkCore` in
  `Erdos64/Planar/Top/FinalCore.lean`. A 3-edge-connected graph without short
  power-of-2 cycles satisfies the interface (Case A). Other connected graphs are handled by a decomposition and a
  necklace argument (Case B). Graphs that are not connected are handled component by component.
- `Erdos64/Planar/HK/`: the method of Heckman and Krakovski (discharging over the faces of a minimal
  counterexample).
- `Erdos64/Planar/L9/` and `Erdos64/Planar/Top/`: the face bounds, face length by face length. At face length 17,
  the argument printed by Heckman and Krakovski does not close; this development closes it with
  computer-generated certificates, checked by the Lean kernel (`Top/R10F*`, `Top/PLT17b/`, `L9/P/`).
- `Erdos64/Planar/Top/FinalPh17.lean`, `FinalTop.lean`, `FinalCore.lean`, `FinalHKVertex.lean`,
  `FinalU7.lean`: the final assembly.

Three generated model files have more than 10,000 lines (`Erdos64/Planar/L9/P/M00000.lean`, `M00001.lean`,
`M00026.lean`).

## Author, licence and use of AI

Author: Janis Klaise. Licence: Apache License 2.0 (`LICENSE`) for the code and data; the paper in `paper/` is
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/). `formalization.yaml` has the project metadata
in the format that the Palomar registry uses.

The author used Anthropic's Claude (mainly Claude Opus 5.5, through Claude Code with several cooperating
agents) for most of the work: the analysis of the printed proof of Heckman and Krakovski, the design of the
proof and of the certificates, the Lean code, the generation of the data, and the first draft of the paper in
`paper/`. The author chose the problem, directed the agents, and decided the approach and the checks. The
correctness of the theorems does not rest on trust in the AI: the Lean kernel checks every proof, and the
statements are in `ChallengePlanar.lean` and `Erdos64/Planar/Defs.lean`, which a reader can compare with the
usual definitions. The author takes full responsibility for the mathematical claims, proofs, code, paper
content and references.
