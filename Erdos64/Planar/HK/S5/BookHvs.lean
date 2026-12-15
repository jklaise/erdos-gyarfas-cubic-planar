/-
Erdős Problem 64 for cubic planar graphs: the vertex bound of [HK] 5.3(5), reduced.
-/
module

public import Erdos64.Planar.HK.S5.BookCluster

/-!
# The vertex bound, reduced ([HK] 5.3(5))

The vertex bound `hvs` of `BookCluster.lean` says that a vertex of the face on no path sends at most
`1/3`, counting the link it forwards. This file proves the own part. A vertex with no `3`-face at it
sends `1/3` by Rule 15 (`ownAmt_of_no_three`). It reduces `hvs` to two named facts.

* Fact (a): no `3`-face is at an off-path vertex of the face. This is [HK] 5.3(1) and 5.3(2).
* Fact (b): no link enters the face at an off-path vertex. This is [HK] 3.4.5.

Fact (b) is not proved here. By [HK] 3.4.5, a link into `f` at a vertex `u` needs the two faces at
`u` other than `f` to be `6`-faces. Excluding every link at an off-path vertex needs the cluster
types and their maximality, which lie outside this track.
-/

@[expose] public section

namespace Erdos64.Planar.HK.S5

open SimpleGraph Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Rule 15 for the sizes `a, b, c` of the faces at a vertex, when none of them is `3`. -/
theorem ownVal_of_no_three (a b c : ℕ) (r : Prop) (ha : a ≠ 3) (hb : b ≠ 3) (hc : c ≠ 3) :
    ownVal a b c r = 1 / 3 := by
  unfold ownVal
  have h12 : ¬ P12 a b c := by unfold P12; omega
  have h13 : ¬ P13 a b c := by unfold P13; omega
  have h14 : ¬ P14 a b c := by unfold P14; omega
  simp only [h12, h13, h14, ↓reduceIte]

/-- A vertex with no `3`-face among the faces at it sends `1/3` to the face of `d`. -/
theorem ownAmt_of_no_three (H : HK.HKData G) (d : G.Dart)
    (h0 : H.ρ.faceLen (H.ρ.face d) ≠ 3) (h1 : H.ρ.faceLen (H.ρ.face (H.ρ.rot d)) ≠ 3)
    (h2 : H.ρ.faceLen (H.ρ.face (H.ρ.rot (H.ρ.rot d))) ≠ 3) :
    ownAmt H d = 1 / 3 :=
  ownVal_of_no_three _ _ _ _ h0 h1 h2

/-- The vertex bound `hvs` of `BookCluster.lean`, reduced to the facts (a) and (b). The face has
length at least `9`, so its own `3`-face test holds. -/
theorem hvs_of_no_three_and_no_link (H : HK.HKData G) (d₀ : G.Dart)
    (hn : 9 ≤ H.ρ.faceLen (H.ρ.face d₀))
    (R : Finset (S3.Cluster H (H.ρ.face d₀)))
    (ha : ∀ d : G.Dart, H.ρ.face d = H.ρ.face d₀ → (∀ c ∈ R, d.fst ∉ c.pathVerts) →
      H.ρ.faceLen (H.ρ.face (H.ρ.rot d)) ≠ 3 ∧
        H.ρ.faceLen (H.ρ.face (H.ρ.rot (H.ρ.rot d))) ≠ 3)
    (hb : ∀ d : G.Dart, H.ρ.face d = H.ρ.face d₀ → (∀ c ∈ R, d.fst ∉ c.pathVerts) →
      lnk H (H.ρ.rot d).symm = 0) :
    ∀ d : G.Dart, H.ρ.face d = H.ρ.face d₀ → (∀ c ∈ R, d.fst ∉ c.pathVerts) →
      ownAmt H d + lnk H (H.ρ.rot d).symm ≤ 1 / 3 := by
  intro d hd hoff
  obtain ⟨h1, h2⟩ := ha d hd hoff
  have h0 : H.ρ.faceLen (H.ρ.face d) ≠ 3 := by
    rw [hd]
    omega
  linarith [ownAmt_of_no_three H d h0 h1 h2, hb d hd hoff]

end Erdos64.Planar.HK.S5

end
