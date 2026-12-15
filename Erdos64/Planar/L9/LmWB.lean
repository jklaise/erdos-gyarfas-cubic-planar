/-
Erdős Problem 64 for cubic planar graphs: the label bounds of a local model (agent R3P, 2026-12-11). A per-model
Bool check for the target `LcSoundSXB`: the packed certificate states hold the labels below `nl` only.
-/
module

public import Erdos64.Planar.L9.LmCheck

/-!
# Label bounds `lmWB`

Face labels, forced labels, f-labels and witness labels are below `m.nl`. (In the packed state a label at or above
`m.nl` reads parent field 0, so the checker would put it into the class of label 0.)
-/

@[expose] public section

namespace Erdos64.Planar.L9

/-- **The label bounds of a model.** -/
def lmWB (m : LModel) : Bool :=
  m.faces.all (fun f => f.all (fun x => decide (x < m.nl))) &&
    m.forced.all (fun p => decide (p.1 < m.nl) && decide (p.2 < m.nl)) &&
    m.fpos.all (fun p => decide (p.1 < m.nl)) &&
    m.wit.all (fun x => decide (x < m.nl))

end Erdos64.Planar.L9

end
