/-
Erdős Problem 64 for cubic planar graphs: the consumers of the named input M-2, with M-2 discharged (agent M2).
-/
module

public import Erdos64.Planar.Top.M2ChainPosTop
public import Erdos64.Planar.Top.Brg12
public import Erdos64.Planar.Top.Brg2024
public import Erdos64.Planar.Top.LgiLarge

/-!
# M-2 discharged in its consumers

`m2_cnsChainPos` (`M2ChainPosTop.lean`) is passed to every consumer of `CnsChainPos` / `ChainPosAt`:
* the bridge sizes 12, 15 and 20..24 (`brg_face12_shared`, `brg_face15_shared`, `brg_face20to24_shared`), with
  `4 ≤ n0` added (the M-3 input `CnsVsPiF H n0` is antitone in `n0`, so this costs nothing);
* the faces of length at least `72` (`LgiLargeA`, `LgiLargeB`: the field `chainPos`).
-/

@[expose] public section

namespace Erdos64.Planar.Top.Brg

open SimpleGraph Finset HK.S5 HK.S3

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **M-2 at one face length** `n ≥ 4` (`ChainPosAt`, the form of `BrgBridge.lean`). -/
theorem m2_chainPosAt (H : HK.HKData G) (n : ℕ) (hn : 4 ≤ n) : ChainPosAt H n :=
  chainPosAt_of_cns H (m2_cnsChainPos H 4 le_rfl) hn

/-- **Faces of length 12 without M-2**: `brg_face12_shared` with `m2_cnsChainPos`. -/
theorem m2_brg_face12_shared (H : HK.HKData G) (n0 n1 : ℕ) (h4 : 4 ≤ n0) (h0 : n0 ≤ 12) (h1 : n1 ≤ 12)
    (hV : CnsVsPiF H n0) (hM : MRowAt H 12) (B : ℕ → ℚ) (hT : CnsChfTable H n1 B)
    (hB : ∀ k ∈ allowed12, B k ≤ t54max k) : BoundMidLowAt H 12 :=
  brg_face12_shared H n0 n1 h0 h1 (m2_cnsChainPos H n0 h4) hV hM B hT hB

/-- **Faces of length 15 without M-2**: `brg_face15_shared` with `m2_cnsChainPos`. -/
theorem m2_brg_face15_shared (H : HK.HKData G) (Lmin n0 n1 : ℕ) (hL : Lmin ≤ 15) (h4 : 4 ≤ n0) (h0 : n0 ≤ 15)
    (h1 : n1 ≤ 15) (hCtc : ∀ p ∈ Tree.ctcOpenPairs, Tree.TdxPairOK H Lmin p.1 p.2)
    (hV : CnsVsPiF H n0) (B : ℕ → ℚ) (hT : CnsChfTable H n1 B)
    (hB : ∀ k ∈ allowed15, B k ≤ t54max k) : BoundMidLowAt H 15 :=
  brg_face15_shared H Lmin n0 n1 hL h0 h1 hCtc (m2_cnsChainPos H n0 h4) hV B hT hB

/-- **Faces of length 20 to 24 without M-2**: `brg_face20to24_shared` with `m2_cnsChainPos`. -/
theorem m2_brg_face20to24_shared (H : HK.HKData G) (Lmin n0 n1 : ℕ) (hL : Lmin ≤ 20) (h4 : 4 ≤ n0)
    (h0 : n0 ≤ 20) (h1 : n1 ≤ 20)
    (hCtc : ∀ p ∈ Tree.ctcOpenPairs, p ≠ (25, 25) → Tree.TdxPairOK H Lmin p.1 p.2)
    (h2525 : Tree.TdxPairOK H Lmin 25 25) (h27 : ∀ n, 20 ≤ n → n ≤ 24 → TdxPairAt H n 27 27)
    (hV : CnsVsPiF H n0) (hM : ∀ n, 20 ≤ n → n ≤ 24 → MRowAt H n)
    (B : ℕ → ℚ) (hT : CnsChfTable H n1 B) (hB : ∀ k ∈ allKeys, B k ≤ t54max k) :
    ∀ n, 20 ≤ n → n ≤ 24 → BoundMidLowAt H n :=
  brg_face20to24_shared H Lmin n0 n1 hL h0 h1 hCtc h2525 h27 (m2_cnsChainPos H n0 h4) hV hM B hT hB

end Erdos64.Planar.Top.Brg

namespace Erdos64.Planar.Top

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **Faces of length at least 72, route A, without M-2.** -/
theorem m2_lgiLargeA (H : HK.HKData G) (hC : HK.S3.Tree.LgiContactOK H 72) (hV : CnsVsPiF H 72)
    (hI : CnsI72PiF H 72) : LgiLargeA H :=
  ⟨hC, m2_cnsChainPos H 72 (by norm_num), hV, hI⟩

/-- **Faces of length at least 72, route B, without M-2.** -/
theorem m2_lgiLargeB (H : HK.HKData G) (hC : HK.S3.Tree.LgiContactOK27 H 72) (hR : CnsRepl27 H)
    (hV : CnsVsPiF H 72) (hI : CnsI72PiF H 72) : LgiLargeB H :=
  ⟨hC, hR, m2_cnsChainPos H 72 (by norm_num), hV, hI⟩

end Erdos64.Planar.Top

#print axioms Erdos64.Planar.Top.Brg.m2_chainPosAt
#print axioms Erdos64.Planar.Top.Brg.m2_brg_face12_shared
#print axioms Erdos64.Planar.Top.Brg.m2_brg_face15_shared
#print axioms Erdos64.Planar.Top.Brg.m2_brg_face20to24_shared
#print axioms Erdos64.Planar.Top.m2_lgiLargeA
#print axioms Erdos64.Planar.Top.m2_lgiLargeB
