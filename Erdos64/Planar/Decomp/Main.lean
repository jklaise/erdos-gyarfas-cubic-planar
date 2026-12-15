/-
Erdős Problem 64 for cubic planar graphs. Track D: the decomposition theorem.
-/
module

public import Erdos64.Planar.Decomp.RRot
public import Erdos64.Planar.Decomp.BRot

/-!
# The decomposition of a cubic planar graph that is not `3`-edge-connected

`exists_threeEdgeConnected_piece`: a connected cubic planar graph `G` that is not `3`-edge-connected
contains a `3`-edge-connected cubic planar graph `R` with an edge `st`, such that `R - st` maps
injectively and homomorphically into `G`.

The proof: take a split `A` of minimum size (`MinSplit.nonempty_minSplit`). Then `R = G[A] + st`
(`MinSplit.rGraph`) is cubic, `3`-edge-connected, and has a rotation system `MinSplit.rRot`
(`MinSplit.facesOf_le_numFaces_rRot`). The restriction of the rotation to `G[Aᶜ]` has at least
`|faces meeting Aᶜ| - 1` faces (`MinSplit.card_facesOf_compl_le`). Track M's genus inequality
`RotationSystem.genus_inequality` holds for both `R` and `G[Aᶜ]`; the faces of `G` meeting `A` and
`Aᶜ` are counted by `MinSplit.card_facesOf_add`; the dart counts of cubic graphs close the
arithmetic, which gives the Euler formula for `R`.
-/

@[expose] public section

universe u

namespace Erdos64.Planar.Decomp

open SimpleGraph Finset Erdos64.Planar

/-- The counting in the proof: the Euler formula for `R` follows from the Euler formula for `G`, the
genus inequalities for `R` and `G[Aᶜ]`, the face counts and the dart counts of cubic graphs. -/
theorem euler_arith {nV FG eGs DG SA SB FR eRs DR a FH eHs DH b : ℕ}
    (hG : nV + FG = eGs + 2) (hDG : DG = 3 * nV) (hDG2 : DG = 2 * eGs)
    (hA : SA + SB = FG + 2) (hR : a + FR ≤ eRs + 2) (hRl : SA ≤ FR)
    (hDR : DR = 2 * eRs) (hDR3 : DR = 3 * a)
    (hH : b + FH ≤ eHs + 2) (hHl : SB ≤ FH + 1) (hDH : DH = 2 * eHs) (hDH3 : DH + 2 = 3 * b)
    (hV : a + b = nV) : a + FR = eRs + 2 := by
  omega

set_option linter.unusedDecidableInType false in
/-- **Decomposition.** A connected cubic planar graph that is not `3`-edge-connected contains a
`3`-edge-connected cubic planar graph `R` with an edge `s t`, and an injective homomorphism
`φ : R - st → G`. -/
theorem exists_threeEdgeConnected_piece {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3) (hconn : G.Connected)
    (ρ : RotationSystem G)
    (heuler : Fintype.card V + ρ.numFaces = Fintype.card G.edgeSet + 2)
    (h3 : ¬ G.IsEdgeConnected 3) :
    ∃ (W : Type u) (_ : Fintype W) (_ : DecidableEq W) (R : SimpleGraph W) (_ : DecidableRel R.Adj)
      (ρR : RotationSystem R) (s t : W) (φ : W → V),
      R.IsRegularOfDegree 3 ∧ R.Connected ∧ R.IsEdgeConnected 3 ∧ R.Adj s t ∧
      Fintype.card W + ρR.numFaces = Fintype.card R.edgeSet + 2 ∧
      Function.Injective φ ∧ (∀ x y, R.Adj x y → s(x, y) ≠ s(s, t) → G.Adj (φ x) (φ y)) := by
  obtain ⟨M⟩ := nonempty_minSplit hconn hreg h3
  have heuler' : Nat.card V + ρ.numFaces = Nat.card G.edgeSet + 2 := by
    simp only [Nat.card_eq_fintype_card]
    exact heuler
  refine ⟨↥M.A, inferInstance, inferInstance, M.rGraph, inferInstance, M.rRot ρ,
    ⟨M.d₁.fst, M.mem_A_d₁fst⟩, ⟨M.d₂.fst, M.mem_A_d₂fst⟩, Subtype.val, ?_, ?_, ?_, ?_, ?_,
    Subtype.val_injective, ?_⟩
  · exact M.rGraph_regular hreg
  · exact M.rGraph_connected
  · exact M.rGraph_isEdgeConnected
  · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  · -- the Euler formula for `R`, from the genus inequalities and the face counts
    have gR := RotationSystem.genus_inequality (M.rRot ρ) M.rGraph_connected
      M.rGraph_edgeSet_nonempty
    have lR := M.facesOf_le_numFaces_rRot ρ hconn heuler'
    have eA := M.card_facesOf_add ρ hconn heuler'
    have lH := M.card_facesOf_compl_le ρ hreg hconn heuler'
    have hHconn := induce_connected ((M.A)ᶜ) M.conn_out M.induce_nonempty
    obtain ⟨δ₀, h₁, h₂, -⟩ := M.exists_dart_inS ρ hreg
    have hHE : (G.induce (((M.A)ᶜ : Finset V) : Set V)).edgeSet.Nonempty :=
      ⟨((iotaS ((M.A)ᶜ)).symm ⟨δ₀, h₁, h₂⟩).edge, Dart.edge_mem _⟩
    have gH := RotationSystem.genus_inequality (skipRot ρ ((M.A)ᶜ) hreg) hHconn hHE
    have dG := dart_card_eq_twice_card_edges G
    have dGV := card_dart_fst_mem hreg (univ : Finset V)
    have eG := G.edgeFinset_card
    have dR := dart_card_eq_twice_card_edges M.rGraph
    have cR := M.card_rDart hreg
    have eR := M.rGraph.edgeFinset_card
    have dH := dart_card_eq_twice_card_edges (G.induce (((M.A)ᶜ : Finset V) : Set V))
    have cH := M.card_dart_induce hreg
    have eH := (G.induce (((M.A)ᶜ : Finset V) : Set V)).edgeFinset_card
    have hA : Nat.card ↥M.A = M.A.card := by
      rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    have hB : Nat.card ↥(((M.A)ᶜ : Finset V) : Set V) = ((M.A)ᶜ).card := by
      rw [Nat.card_coe_set_eq, Set.ncard_coe_finset]
    have hVc : M.A.card + ((M.A)ᶜ).card = Fintype.card V := Finset.card_add_card_compl _
    rw [hA] at gR
    rw [hB] at gH
    simp only [Nat.card_eq_fintype_card] at gR gH
    rw [Fintype.card_coe]
    have hdG : Fintype.card G.Dart = 3 * Fintype.card V := by
      have e : (univ.filter fun δ : G.Dart => δ.fst ∈ (univ : Finset V)) = univ := by
        ext δ
        simp
      rw [e, Finset.card_univ, Finset.card_univ] at dGV
      exact dGV
    have hdG2 : Fintype.card G.Dart = 2 * Fintype.card G.edgeSet := by
      rw [dG, eG]
    have hdR2 : Fintype.card (M.rGraph).Dart = 2 * Fintype.card (M.rGraph).edgeSet := by
      rw [dR, eR]
    have hdH2 : Fintype.card (G.induce (((M.A)ᶜ : Finset V) : Set V)).Dart =
        2 * Fintype.card (G.induce (((M.A)ᶜ : Finset V) : Set V)).edgeSet := by
      rw [dH, eH]
    exact euler_arith heuler hdG hdG2 eA gR lR hdR2 cR gH lH hdH2 cH hVc
  · intro x y hxy hne
    have hxy' : G.Adj x.1 y.1 ∨ (x.1 = M.d₁.fst ∧ y.1 = M.d₂.fst) ∨
        (x.1 = M.d₂.fst ∧ y.1 = M.d₁.fst) := hxy
    rcases hxy' with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact h
    · exact absurd (Sym2.eq_iff.2 (Or.inl ⟨Subtype.ext h1, Subtype.ext h2⟩)) hne
    · exact absurd (Sym2.eq_iff.2 (Or.inr ⟨Subtype.ext h1, Subtype.ext h2⟩)) hne

end Erdos64.Planar.Decomp
