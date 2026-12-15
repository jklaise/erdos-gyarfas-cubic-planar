/-
Erdős Problem 64 for cubic planar graphs: faces of length 18 from the remaining N1 pairs and N2 (with N3), with R3P's
production for the other `=F` pairs (agent T54M, 2026-12-07).
-/
module

public import Erdos64.Planar.Top.T54M18FC
public import Erdos64.Planar.Top.R3AllB

/-!
# Faces of length 18 from narrow named inputs

`n1F_18`: N1 at 18 from R3P's production (`BR10.r3_pairsNS_all` at 18: the 402 non-survivor `=P` pairs) and the named
input `N1RestAt H 18` (the 59 sorted `=F` pairs with key 11 or 12 and the 4 survivor pairs, key-30 mask).
`boundMidLowAt18_rest`: `BoundMidLowAt H 18` from `N1RestAt H 18` and `N2S H 18` (`boundMidLowAt18_n12`).
-/

@[expose] public section

namespace Erdos64.Planar.Top.T54M

open SimpleGraph Finset HK.S5 HK.S3 Erdos64.Planar.Top.Brg Erdos64.Planar.Top.BR10

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **N1 at 18 from R3P's production and the remaining pairs.** -/
theorem n1F_18 (H : HK.HKData G) (hRest : N1RestAt H 18) : N1F H 18 :=
  n1F_of H 18 (r3_pairsNS_all H 18 (by norm_num) (by norm_num)) hRest

/-- **Faces of length 18 from the remaining N1 pairs and N2 (with N3).** -/
theorem boundMidLowAt18_rest (H : HK.HKData G) (hRest : N1RestAt H 18) (hN2 : N2S H 18) :
    BoundMidLowAt H 18 :=
  boundMidLowAt18_n12 H (n1F_18 H hRest) hN2

end Erdos64.Planar.Top.T54M

end

#print axioms Erdos64.Planar.Top.T54M.n1F_18
#print axioms Erdos64.Planar.Top.T54M.boundMidLowAt18_rest
