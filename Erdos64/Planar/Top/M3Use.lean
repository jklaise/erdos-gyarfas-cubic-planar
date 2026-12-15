/-
Erdős Problem 64 for cubic planar graphs: the consumers of the named inputs M-2 and M-3, with both discharged
(agent M3).
-/
module

public import Erdos64.Planar.Top.M3bTop
public import Erdos64.Planar.Top.M2Use

/-!
# M-2 and M-3 discharged in their consumers

`m3_cnsVsPiF` (`M3bTop.lean`, M-3) and `m2_cnsChainPos` (`M2ChainPosTop.lean`, M-2) are passed to every consumer of
`CnsVsPiF` / `VsAt` and `CnsChainPos`:
* the bridge sizes 12, 15 and 20..24 (`m2_brg_face12_shared`, `m2_brg_face15_shared`, `m2_brg_face20to24_shared`
  of `M2Use.lean`, at `n0 = 4`);
* the faces of length at least `72` (`m2_lgiLargeA`, `m2_lgiLargeB`: the field `vs`).
What is left in each statement is the list of the remaining named inputs.
-/

@[expose] public section

namespace Erdos64.Planar.Top.Brg

open SimpleGraph Finset HK.S5 HK.S3

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **M-3 at one face length** `n ≥ 4` (`VsAt`, the form of `BrgBridge.lean`). -/
theorem m3_vsAt (H : HK.HKData G) (n : ℕ) (hn : 4 ≤ n) : VsAt H n :=
  vsAt_of_cns H (m3_cnsVsPiF H 4 le_rfl) hn

/-- **Faces of length 12 without M-2 and M-3.** Left: M-ROW at 12 and Table 5.4 (T54). -/
theorem m23_brg_face12 (H : HK.HKData G) (n1 : ℕ) (h1 : n1 ≤ 12) (hM : MRowAt H 12) (B : ℕ → ℚ)
    (hT : CnsChfTable H n1 B) (hB : ∀ k ∈ allowed12, B k ≤ t54max k) : BoundMidLowAt H 12 :=
  m2_brg_face12_shared H 4 n1 le_rfl (by norm_num) h1 (m3_cnsVsPiF H 4 le_rfl) hM B hT hB

/-- **Faces of length 15 without M-2 and M-3.** Left: the CTC pairs and Table 5.4 (T54). -/
theorem m23_brg_face15 (H : HK.HKData G) (Lmin n1 : ℕ) (hL : Lmin ≤ 15) (h1 : n1 ≤ 15)
    (hCtc : ∀ p ∈ Tree.ctcOpenPairs, Tree.TdxPairOK H Lmin p.1 p.2) (B : ℕ → ℚ) (hT : CnsChfTable H n1 B)
    (hB : ∀ k ∈ allowed15, B k ≤ t54max k) : BoundMidLowAt H 15 :=
  m2_brg_face15_shared H Lmin 4 n1 hL le_rfl (by norm_num) h1 hCtc (m3_cnsVsPiF H 4 le_rfl) B hT hB

/-- **Faces of length 20 to 24 without M-2 and M-3.** Left: the CTC pairs (with `(25, 25)` and `(27, 27)`),
M-ROW at each length, and Table 5.4 (T54). -/
theorem m23_brg_face20to24 (H : HK.HKData G) (Lmin n1 : ℕ) (hL : Lmin ≤ 20) (h1 : n1 ≤ 20)
    (hCtc : ∀ p ∈ Tree.ctcOpenPairs, p ≠ (25, 25) → Tree.TdxPairOK H Lmin p.1 p.2)
    (h2525 : Tree.TdxPairOK H Lmin 25 25) (h27 : ∀ n, 20 ≤ n → n ≤ 24 → TdxPairAt H n 27 27)
    (hM : ∀ n, 20 ≤ n → n ≤ 24 → MRowAt H n)
    (B : ℕ → ℚ) (hT : CnsChfTable H n1 B) (hB : ∀ k ∈ allKeys, B k ≤ t54max k) :
    ∀ n, 20 ≤ n → n ≤ 24 → BoundMidLowAt H n :=
  m2_brg_face20to24_shared H Lmin 4 n1 hL le_rfl (by norm_num) h1 hCtc h2525 h27 (m3_cnsVsPiF H 4 le_rfl) hM
    B hT hB

end Erdos64.Planar.Top.Brg

namespace Erdos64.Planar.Top

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **Faces of length at least 72, route A, without M-2 and M-3.** Left: the contact input and I-72. -/
theorem m23_lgiLargeA (H : HK.HKData G) (hC : HK.S3.Tree.LgiContactOK H 72) (hI : CnsI72PiF H 72) :
    LgiLargeA H :=
  m2_lgiLargeA H hC (m3_cnsVsPiF H 72 (by norm_num)) hI

/-- **Faces of length at least 72, route B, without M-2 and M-3.** Left: the contact input, `CnsRepl27` and I-72. -/
theorem m23_lgiLargeB (H : HK.HKData G) (hC : HK.S3.Tree.LgiContactOK27 H 72) (hR : CnsRepl27 H)
    (hI : CnsI72PiF H 72) : LgiLargeB H :=
  m2_lgiLargeB H hC hR (m3_cnsVsPiF H 72 (by norm_num)) hI

end Erdos64.Planar.Top

#print axioms Erdos64.Planar.Top.Brg.m3_vsAt
#print axioms Erdos64.Planar.Top.Brg.m23_brg_face12
#print axioms Erdos64.Planar.Top.Brg.m23_brg_face15
#print axioms Erdos64.Planar.Top.Brg.m23_brg_face20to24
#print axioms Erdos64.Planar.Top.m23_lgiLargeA
#print axioms Erdos64.Planar.Top.m23_lgiLargeB
