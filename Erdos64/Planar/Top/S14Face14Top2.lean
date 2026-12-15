/-
Erdős Problem 64 for cubic planar graphs: faces of length 14 from the chf table of four keys (agent S14, 2026-12-02).
-/
module

public import Erdos64.Planar.Top.S14Face14Top
public import Erdos64.Planar.Top.S14Chf9

/-!
# Faces of length 14 from the chf table of the keys 1, 11, 12, 27

`s14_face14_of_chf` with the table of the nine keys `3, 5, 6, 19, 22, 23, 25, 26, 36` (`s14_chf9`, PROVED). The only
named input left for `BoundMidLowAt H 14` is `ChfTableAt H 14 keys4 u14` for the keys `1, 11, 12, 27`
(`u14 = 2, 2, 8/3, 4`).
-/

@[expose] public section

namespace Erdos64.Planar.Top.S14

open SimpleGraph Finset HK.S5 HK.S3 Top.Brg

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Two tables give the table of the union of their keys. -/
theorem chfTable_union (H : HK.HKData G) (n : ℕ) (ks1 ks2 ks : List ℕ) (B : ℕ → ℚ)
    (h1 : ChfTableAt H n ks1 B) (h2 : ChfTableAt H n ks2 B) (hks : ∀ k ∈ ks, k ∈ ks1 ∨ k ∈ ks2) :
    ChfTableAt H n ks B := by
  intro d₀ hf c hc k m hk hT
  rcases hks k hk with h | h
  · exact h1 d₀ hf c hc k m h hT
  · exact h2 d₀ hf c hc k m h hT

/-- The four keys left at 14. -/
def keys4 : List ℕ := [1, 11, 12, 27]

theorem allowed14_split : ∀ k ∈ allowed14, k ∈ keys9 ∨ k ∈ keys4 := by
  decide

/-- **Faces of length 14** from the chf table of the keys `1, 11, 12, 27` alone. -/
theorem s14_face14_of4 (H : HK.HKData G) (hT4 : ChfTableAt H 14 keys4 u14) : BoundMidLowAt H 14 :=
  s14_face14_of_chf H
    (chfTable_union H 14 keys9 keys4 allowed14 u14 (s14_chf9 H (s14_pairs14 H)) hT4 allowed14_split)

end Erdos64.Planar.Top.S14

end

#print axioms Erdos64.Planar.Top.S14.s14_face14_of4
