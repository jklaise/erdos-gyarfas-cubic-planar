# The Erdős–Gyárfás conjecture for cubic planar graphs, in Lean 4

This repository contains a Lean 4 proof that every finite cubic planar graph has a cycle whose length is a
power of 2 (at least 4). This is the Erdős–Gyárfás conjecture (Erdős Problem 64) for the class of cubic planar
graphs. The general conjecture is still open.

## Main theorems

| Theorem | File | Statement |
|---|---|---|
| `Erdos64.Planar.cubic_planar` | `SolutionPlanar.lean` | A nonempty 3-regular planar graph has a cycle of length `2 ^ k` with `k ≥ 2`. |
| `Erdos64.Planar.cubic_planar_connected` | `SolutionPlanar.lean` | The same for a connected 3-regular planar graph. |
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

## Status (2026-12-15)

- Done: the five theorems above compile, with only the three standard axioms, in the development tree from
  which this repository was copied. That tree was built incrementally, one module at a time.
- Not done yet:
  - a clean build of this repository from its sources;
  - an independent replay of the proof by kernel checkers (for example `leanchecker` and `nanoda`);
  - a run of `lake comparator`.

## Build

Requirements: `elan` with the toolchain in `lean-toolchain` (`leanprover/lean4:v4.36.0`). `lake build` gets
Mathlib v4.36.0 as pinned in `lake-manifest.json`.

The proof has about 20,000 modules and 3.5 GB of Lean source, most of it generated data (local models,
certificates and leaf proofs). A full build writes about 100 GB to `.lake` and takes, by an estimate from the
incremental build, about 150 to 250 CPU hours.

## Outline of the proof

- `Erdos64/Planar/Top/Final.lean`: the conjecture for cubic planar graphs follows from one statement, the core
  `HKCoreStatement` (no graph satisfies the interface `HK.HKData`). A 3-edge-connected graph without short
  power-of-2 cycles satisfies the interface (Case A). Other connected graphs are handled by a decomposition and a
  necklace argument (Case B). Graphs that are not connected are handled component by component.
- `Erdos64/Planar/HK/`: the method of Heckman and Krakovski (discharging over the faces of a minimal
  counterexample).
- `Erdos64/Planar/L9/` and `Erdos64/Planar/Top/`: the face bounds, face length by face length. At face length 17,
  the argument printed by Heckman and Krakovski does not close; this development closes it with
  computer-generated certificates, checked by the Lean kernel (`Top/R10F*`, `Top/PLT17b/`, `L9/P/`).
- `Erdos64/Planar/Top/FinalPh17.lean`, `FinalTop.lean`, `FinalCore.lean`, `FinalHKVertex.lean`: the final
  assembly.

Three generated model files have more than 10,000 lines (`Erdos64/Planar/L9/P/M00000.lean`, `M00001.lean`,
`M00026.lean`).

## To do before publication

- Licence: not chosen yet.
- Authors: not filled in yet.
- Use of AI: a statement is to be written. Fact for it: most of the code and all of the generated data were
  produced by AI agents (Anthropic's Claude).
- Tell Heckman and Krakovski about the gap at face length 17 before this repository is public.
