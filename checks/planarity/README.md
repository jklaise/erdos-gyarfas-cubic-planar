# Computer check of the definition of planarity

`Erdos64/Planar/Defs.lean` defines planarity by rotation systems: a connected graph with an edge is
planar if it has a rotation system with `#V + #faces = #E + 2`, and a graph is planar if each connected
component is. This folder compares that definition with a standard planarity test.

- `rotplanar.c` decides the definition literally. It tries every rotation system of each component,
  traces the faces with the rule of `Defs.lean` (the face permutation sends a dart `d` to `rot d.symm`),
  and checks Euler's formula. A component with more than `2e7` rotation systems is skipped.
- `compare.py` compares its verdicts with those of `planarg` from nauty on the same graphs.
- `run.sh` generates the graphs with `geng` from nauty and runs the comparison.
- `results.txt` is the output of the run of 2026-12-17 (nauty 2.9.3, Apple clang 21), up to the connected
  cubic graphs with 16 vertices; the run for 18 vertices was not finished when it was committed.

The check is evidence, not a proof: it covers small graphs only. In the run of 2026-12-17 the two tests
gave the same verdict on every graph that was not skipped. The skipped graphs are dense graphs with 6
to 8 vertices.
