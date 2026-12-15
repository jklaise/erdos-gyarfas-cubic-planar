/-
Erdős Problem 64 for cubic planar graphs: the top-level statement with the R3 inputs (`ns`, `surv`) and the faces of
length 19 filled in from agent R3P's assembly `Top/R3AllB.lean` (coordinator, 2026-12-07).
-/
module

public import Erdos64.Planar.Top.R10FTop9
public import Erdos64.Planar.Top.R3AllB
public import Erdos64.Planar.Top.T54M19P27R

/-!
# The cubic planar statement from five named inputs

`TopInputs5 H` is `TopInputs9 H` (`Top/R10FTop9.lean`) without the fields `ns`, `surv` and `low19`:
* `ns` from `BR10.r3_pairsNS_all` (every non-survivor `=P` pair at every length `9 ≤ n ≤ 128`);
* `surv` from `BR10.r3_pairsAt_20to24` (lengths 20..24), `BR10.r3_surv_25to31` and `BR10.r3_surv_57to63`;
* `low19` from `T54M.boundMidLowAt19_r3only` and `BR10.r3_pairsAt_19`.

Results:
* `topInputs9_of5 : TopInputs5 H → TopInputs9 H`;
* `cubic_planar_top5`: `Controls.PlanarStatement` from `TopInputs5 H` for every `H`.
-/

@[expose] public section

universe u

namespace Erdos64.Planar.Top.Coord

open SimpleGraph Finset HK.S5 HK.S3 Top.Brg Top.R10F

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **The remaining named inputs** (five fields). -/
structure TopInputs5 (H : HK.HKData G) : Prop where
  /-- RP27 (Form B): the class route tables of the survivor pairs. -/
  cls : ∀ n, (33 ≤ n ∧ n ≤ 56) ∨ (65 ≤ n ∧ n ≤ 71) → BR10.ClsRoutesAt H n
  /-- BR10 (Form B): the triple exclusion. -/
  tri : ∀ n, (33 ≤ n ∧ n ≤ 56) ∨ (65 ≤ n ∧ n ≤ 71) → BR10.TripleExclAt H n
  /-- Table 5.4 at length 9 (the values `u9`). -/
  chf9 : ChfTable9 H
  /-- Faces of length 17 (open). -/
  low17 : BoundMidLowAt H 17
  /-- Faces of length 18 (open). -/
  low18 : BoundMidLowAt H 18

/-- The survivor pairs are sorted pairs of `=P` keys. -/
theorem surv_keys (k1 k2 : ℕ) (hs : BR10.survS k1 k2 = true) :
    keyIsP k1 = true ∧ keyIsP k2 = true ∧ k1 ≤ k2 := by
  simp only [BR10.survS, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hs
  rcases hs with ((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩ <;> decide

/-- `TopInputs9` from `TopInputs5`. -/
theorem topInputs9_of5 (H : HK.HKData G) (I : TopInputs5 H) : TopInputs9 H where
  ns n hn := BR10.r3_pairsNS_all H n (by omega) (by omega)
  surv n hn k1 k2 hs := by
    rcases hn with hn | hn
    · by_cases h24 : n ≤ 24
      · obtain ⟨h1, h2, h3⟩ := surv_keys k1 k2 hs
        exact BR10.r3_pairsAt_20to24 H n hn.1 h24 k1 k2 h1 h2 h3
      · exact BR10.r3_surv_25to31 H n ⟨by omega, hn.2⟩ k1 k2 hs
    · exact BR10.r3_surv_57to63 H n hn k1 k2 hs
  cls := I.cls
  tri := I.tri
  chf9 := I.chf9
  low17 := I.low17
  low18 := I.low18
  low19 := T54M.boundMidLowAt19_r3only H (BR10.r3_pairsAt_19 H)

/-- **The Erdős–Gyárfás conjecture for cubic planar graphs** from `TopInputs5`. -/
theorem cubic_planar_top5
    (h : ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (H : HK.HKData G), TopInputs5 H) : Controls.PlanarStatement.{u} :=
  cubic_planar_top9 fun V _ _ G _ H => topInputs9_of5 H (h V G H)

end Erdos64.Planar.Top.Coord

end

#print axioms Erdos64.Planar.Top.Coord.topInputs9_of5
#print axioms Erdos64.Planar.Top.Coord.cubic_planar_top5
