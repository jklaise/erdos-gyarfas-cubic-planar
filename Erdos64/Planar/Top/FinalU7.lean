/-
Erdős Problem 64 for cubic planar graphs: the bounded form, a cycle of length `2 ^ k` with
`2 ≤ k ≤ 7` (Remark 1.3 of the paper) (coordinator, 2026-12-17).
-/
module

public import Erdos64.Planar.Top.Final
public import Erdos64.Planar.Top.FinalCore

/-!
# The bounded form

The proof of `Erdos64.Planar.Top.cubic_planar_connected_of` derives a contradiction from the absence
of cycles with length in `HK.U7 = {4, 8, 16, 32, 64, 128}`. So the proof gives a cycle of length
`2 ^ k` with `2 ≤ k ≤ 7`, the bound of Heckman and Krakovski, for every nonempty cubic planar graph.

* `Erdos64.Planar.Top.Final.cubic_planar_connected_le_seven`: connected graphs. The proof is that of
  `Top.cubic_planar_connected_of`, with the core `Top.Final.hkCore` and the necklace step
  `Necklace.necklace_statement`.
* `Erdos64.Planar.Top.Final.cubic_planar_le_seven`: all nonempty graphs, by the component argument
  of `Controls.connected_implies_planar`.
-/

@[expose] public section

universe u

namespace Erdos64.Planar.Top.Final

open SimpleGraph

/-- A connected cubic planar graph has a cycle of length `2 ^ k` with `2 ≤ k ≤ 7`. -/
theorem cubic_planar_connected_le_seven {V : Type u} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3) (hplanar : IsConnectedPlanar G) :
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ k ≤ 7 ∧ c.IsCycle ∧ c.length = 2 ^ k := by
  classical
  obtain ⟨hconn, hE | ⟨ρ, heuler⟩⟩ := hplanar
  · -- a nonempty `3`-regular graph has an edge
    exfalso
    obtain ⟨v⟩ := hconn.nonempty
    have hcard : (G.neighborFinset v).card = 3 := by
      rw [card_neighborFinset_eq_degree]
      exact hreg v
    obtain ⟨w, hw⟩ : (G.neighborFinset v).Nonempty := by
      rw [← Finset.card_pos]
      omega
    rw [mem_neighborFinset] at hw
    have hmem : s(v, w) ∈ G.edgeSet := (mem_edgeSet G).2 hw
    rw [hE] at hmem
    exact hmem
  · have heuler' : Fintype.card V + ρ.numFaces = Fintype.card G.edgeSet + 2 := by
      simpa [Nat.card_eq_fintype_card] using heuler
    by_contra hno
    -- no cycle of `G` has length in `U7`
    have hU7 : ∀ l : List V, Erdos64.IsCyc G.Adj l → l.length ∉ HK.U7 := by
      intro l hl hmem
      obtain ⟨v, c, hc, hlen⟩ := CycleList.exists_walk_isCycle_length hl
      apply hno
      simp only [HK.U7, Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h | h | h | h | h | h
      · exact ⟨2, v, c, by decide, by decide, hc, by rw [hlen, h]; decide⟩
      · exact ⟨3, v, c, by decide, by decide, hc, by rw [hlen, h]; decide⟩
      · exact ⟨4, v, c, by decide, by decide, hc, by rw [hlen, h]; decide⟩
      · exact ⟨5, v, c, by decide, by decide, hc, by rw [hlen, h]; decide⟩
      · exact ⟨6, v, c, by decide, by decide, hc, by rw [hlen, h]; decide⟩
      · exact ⟨7, v, c, by decide, by decide, hc, by rw [hlen, h]; decide⟩
    by_cases h3 : G.IsEdgeConnected 3
    · -- Case A: `G` itself satisfies the interface
      exact hkCore V G (HK.HKData.ofEdgeConnectedPlanar ρ hreg hconn h3 heuler' hU7)
    · -- Case B: the decomposition and the necklace
      obtain ⟨W, _, _, R, _, ρR, s, t, φ, hRreg, hRconn, hR3, hst, hReuler, hφ, hφadj⟩ :=
        Decomp.exists_threeEdgeConnected_piece hreg hconn ρ heuler' h3
      have hU7R : ∀ l : List W,
          Erdos64.IsCyc (fun x y => R.Adj x y ∧ s(x, y) ≠ s(s, t)) l → l.length ∉ HK.U7 := by
        intro l hl
        have := hU7 (l.map φ) (isCyc_map hφ (fun x y h => hφadj x y h.1 h.2) hl)
        rwa [List.length_map] at this
      obtain ⟨V', _, _, N, _, ⟨H⟩⟩ :=
        Necklace.necklace_statement W R ρR s t hRreg hRconn hR3 hst hReuler hU7R
      exact hkCore V' N H

/-- **A nonempty cubic planar graph has a cycle of length `2 ^ k` with `2 ≤ k ≤ 7`** (Remark 1.3 of
the paper: the bound of Heckman and Krakovski for all cubic planar graphs). -/
theorem cubic_planar_le_seven {V : Type u} [Fintype V] [Nonempty V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3) (hplanar : IsPlanar G) :
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ k ≤ 7 ∧ c.IsCycle ∧ c.length = 2 ^ k := by
  classical
  obtain ⟨v0⟩ := ‹Nonempty V›
  let C : G.ConnectedComponent := G.connectedComponentMk v0
  have hCp : IsConnectedPlanar (G.induce C.supp) := hplanar C
  have hdeg : (G.induce C.supp).IsRegularOfDegree 3 := by
    unfold SimpleGraph.IsRegularOfDegree
    intro w
    have key : (G.induce C.supp).degree w = G.degree w.1 := by
      rw [← card_neighborSet_eq_degree, ← card_neighborSet_eq_degree]
      let e : (G.induce C.supp).neighborSet w ≃ G.neighborSet w.1 :=
        { toFun := fun x => ⟨x.1.1, x.2⟩
          invFun := fun y =>
            ⟨⟨y.1, C.mem_supp_of_adj_mem_supp w.2 ((mem_neighborSet G w.1 y.1).1 y.2)⟩,
            y.2⟩
          left_inv := fun x => rfl
          right_inv := fun y => rfl }
      exact Fintype.card_congr e
    rw [key]
    exact hreg w.1
  obtain ⟨k, v, c, hk2, hk7, hc, hlen⟩ := cubic_planar_connected_le_seven hdeg hCp
  refine ⟨k, v.1, c.map (Embedding.induce (G := G) C.supp).toHom, hk2, hk7, ?_, ?_⟩
  · exact (Walk.isCycle_map_iff_of_injective (f := (Embedding.induce (G := G) C.supp).toHom)
      (Embedding.induce (G := G) C.supp).injective).2 hc
  · exact (Walk.length_map _ _).trans hlen

end Erdos64.Planar.Top.Final

end

#print axioms Erdos64.Planar.Top.Final.cubic_planar_connected_le_seven
#print axioms Erdos64.Planar.Top.Final.cubic_planar_le_seven
