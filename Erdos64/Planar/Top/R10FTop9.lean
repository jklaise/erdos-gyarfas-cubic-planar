/-
Erdős Problem 64 for cubic planar graphs: the top-level statement with the faces of length 9 filled in from
Table 5.4 at length 9 (agent R10F, 2026-12-04).
-/
module

public import Erdos64.Planar.Top.R10FTop
public import Erdos64.Planar.Top.R10FBound9

/-!
# The cubic planar statement with `ChfTable9` in place of `low9`

`TopInputs9 H` is `TopInputs H` with the field `low9 : BoundMidLowAt H 9` replaced by `chf9 : ChfTable9 H` (Table
5.4 at length 9, the values `u9`). `boundMidLowAt9` (`R10FBound9.lean`) gives `low9` from `chf9`.

* `topInputs_of9 : TopInputs9 H → TopInputs H`;
* `cubic_planar_top9`: `Controls.PlanarStatement` from `TopInputs9 H` for every `H`.
-/

@[expose] public section

universe u

namespace Erdos64.Planar.Top.R10F

open SimpleGraph Finset HK.S5 HK.S3 Top.Brg

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **The remaining named inputs**, with Table 5.4 at length 9 in place of the faces of length 9. -/
structure TopInputs9 (H : HK.HKData G) : Prop where
  /-- R3 (R3P production `r3S_k1_k2_pair`): as `TopInputs.ns`. -/
  ns : ∀ n, n = 10 ∨ n = 11 ∨ (20 ≤ n ∧ n ≤ 31) ∨ (33 ≤ n ∧ n ≤ 63) ∨ (65 ≤ n ∧ n ≤ 71) → BR10.R3PairsNSAt H n
  /-- R3: as `TopInputs.surv`. -/
  surv : ∀ n, (20 ≤ n ∧ n ≤ 31) ∨ (57 ≤ n ∧ n ≤ 63) → ∀ k1 k2, BR10.survS k1 k2 = true → R3PairAt H n k1 k2
  /-- BR10 (Form B): as `TopInputs.cls`. -/
  cls : ∀ n, (33 ≤ n ∧ n ≤ 56) ∨ (65 ≤ n ∧ n ≤ 71) → BR10.ClsRoutesAt H n
  /-- BR10 (Form B): as `TopInputs.tri`. -/
  tri : ∀ n, (33 ≤ n ∧ n ≤ 56) ∨ (65 ≤ n ∧ n ≤ 71) → BR10.TripleExclAt H n
  /-- Table 5.4 at length 9 (the values `u9`). -/
  chf9 : ChfTable9 H
  /-- Faces of length 17 (open). -/
  low17 : BoundMidLowAt H 17
  /-- Faces of length 18 (open). -/
  low18 : BoundMidLowAt H 18
  /-- Faces of length 19 (T54M). -/
  low19 : BoundMidLowAt H 19

/-- `TopInputs` from `TopInputs9` (`boundMidLowAt9`). -/
theorem topInputs_of9 (H : HK.HKData G) (I : TopInputs9 H) : TopInputs H :=
  ⟨I.ns, I.surv, I.cls, I.tri, boundMidLowAt9 H I.chf9, I.low17, I.low18, I.low19⟩

/-- **The Erdős–Gyárfás conjecture for cubic planar graphs** from `TopInputs9`. -/
theorem cubic_planar_top9
    (h : ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (H : HK.HKData G), TopInputs9 H) : Controls.PlanarStatement.{u} :=
  cubic_planar_top fun V _ _ G _ H => topInputs_of9 H (h V G H)

end Erdos64.Planar.Top.R10F

end

#print axioms Erdos64.Planar.Top.R10F.topInputs_of9
#print axioms Erdos64.Planar.Top.R10F.cubic_planar_top9
