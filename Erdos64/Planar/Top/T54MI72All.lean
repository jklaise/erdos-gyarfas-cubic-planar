/-
Erdős Problem 64 for cubic planar graphs: I-72 at faces of length at least 72 with five of the eight key inputs
discharged (agent T54M, 2026-12-03).
-/
module

public import Erdos64.Planar.Top.T54MI72K21
public import Erdos64.Planar.Top.T54MKey2U
public import Erdos64.Planar.Top.T54MI72K10

/-!
# I-72 with the keys 2, 10, 16, 21, 31 discharged

`l72_cnsI72PiF` (`Top/L72Top.lean`) needs `Exc10`, `Key27End6` and eight per-key inputs `CnsI72Key H k`
(`k = 2, 4, 10, 13, 14, 16, 21, 31`). Five are PROVED given `Exc10`: `l72_i72_k2X`, `l72_i72_k10X`, `l72_i72_k16X`,
`l72_i72_k21X`, `l72_i72_k31X`. So `CnsI72PiF H 72` follows from `Exc10`, `Key27End6` and the inputs of the keys
4, 13, 14 (their window lemmas still need `|f| ≤ 128`).
-/

@[expose] public section

namespace Erdos64.Planar.Top.T54M

open SimpleGraph Finset HK.S5 HK.S3 Top.Brg L72

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **I-72 at faces of length at least 72** from `Exc10`, `Key27End6` and the inputs of the keys 4, 13, 14. -/
theorem t54m_cnsI72PiF (H : HK.HKData G) (hE : Exc10 H) (hK27 : Key27End6 H)
    (h4 : CnsI72Key H 4) (h13 : CnsI72Key H 13) (h14 : CnsI72Key H 14) : CnsI72PiF H 72 :=
  l72_cnsI72PiF H hE hK27 (l72_i72_k2X H hE) h4 (l72_i72_k10X H hE) h13 h14 (l72_i72_k16X H hE)
    (l72_i72_k21X H hE) (l72_i72_k31X H hE)

end Erdos64.Planar.Top.T54M

end

#print axioms Erdos64.Planar.Top.T54M.t54m_cnsI72PiF
