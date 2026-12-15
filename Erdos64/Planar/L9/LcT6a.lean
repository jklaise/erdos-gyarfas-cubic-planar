/-
Erdős Problem 64 for cubic planar graphs: LcSound, the third face at a vertex (agent R3P, 2026-12-11): if an edge
`v w1` lies on two faces `A`, `B`, the other two edges at `v` lie on one face `C` that is neither `A` nor `B`.
-/
module

public import Erdos64.Planar.L9.LcLeaf1

/-!
# The third face

* `nbr_of_three`: three distinct neighbours of a vertex are all its neighbours (degree 3).
* `face_two_edges`: a face at `v` has two edges at `v` to distinct neighbours.
* `third_face`.
-/

@[expose] public section

namespace Erdos64.Planar.L9

open SimpleGraph Erdos64.Planar

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {H : HK.HKData G}

/-- **Three distinct neighbours are all neighbours.** -/
theorem nbr_of_three (H : HK.HKData G) {v w1 w2 w3 x : V} (h12 : w1 ≠ w2) (h13 : w1 ≠ w3) (h23 : w2 ≠ w3)
    (a1 : G.Adj v w1) (a2 : G.Adj v w2) (a3 : G.Adj v w3) (ax : G.Adj v x) : x = w1 ∨ x = w2 ∨ x = w3 := by
  classical
  by_contra hx
  simp only [not_or] at hx
  obtain ⟨x1, x2, x3⟩ := hx
  have hnd : [w1, w2, w3, x].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.mem_singleton, List.not_mem_nil, not_or, List.nodup_nil,
      and_true, not_false_eq_true]
    exact ⟨⟨h12, h13, Ne.symm x1⟩, ⟨h23, Ne.symm x2⟩, Ne.symm x3⟩
  have hsub : [w1, w2, w3, x].toFinset ⊆ G.neighborFinset v := by
    intro y hy
    rw [List.mem_toFinset] at hy
    rw [SimpleGraph.mem_neighborFinset]
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl
    · exact a1
    · exact a2
    · exact a3
    · exact ax
  have hc := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hnd, SimpleGraph.card_neighborFinset_eq_degree, H.cubic.degree_eq] at hc
  simp at hc

/-- **A face at `v` has two edges at `v` to distinct neighbours.** -/
theorem face_two_edges (d : G.Dart) :
    ∃ x y, x ≠ y ∧ G.Adj d.fst x ∧ G.Adj d.fst y ∧ s(d.fst, x) ∈ H.ρ.faceEdges (H.ρ.face d) ∧
      s(d.fst, y) ∈ H.ρ.faceEdges (H.ρ.face d) := by
  have hl3 := H.three_le_faceLen (H.ρ.face d)
  have h0 : H.ρ.fvert d 0 = d.fst := rfl
  have hL : H.ρ.fvert d (H.ρ.faceLen (H.ρ.face d) - 1 + 1) = d.fst := by
    rw [show H.ρ.faceLen (H.ρ.face d) - 1 + 1 = H.ρ.faceLen (H.ρ.face d) by omega, H.ρ.fvert_faceLen d, h0]
  refine ⟨H.ρ.fvert d 1, H.ρ.fvert d (H.ρ.faceLen (H.ρ.face d) - 1), ?_, ?_, ?_, ?_, ?_⟩
  · intro e
    have := H.ρ.fvert_injOn d (H.faceCycle _) (by omega) (by omega) e
    omega
  · have := H.ρ.adj_fvert_succ d 0
    rwa [h0] at this
  · have := H.ρ.adj_fvert_succ d (H.ρ.faceLen (H.ρ.face d) - 1)
    rw [hL] at this
    exact this.symm
  · have := (H.ρ.mem_faceEdges_iff_exists d _).2 ⟨0, by omega, H.ρ.edge_fdart d 0⟩
    rwa [h0] at this
  · have := (H.ρ.mem_faceEdges_iff_exists d _).2 ⟨H.ρ.faceLen (H.ρ.face d) - 1, by omega,
      H.ρ.edge_fdart d (H.ρ.faceLen (H.ρ.face d) - 1)⟩
    rwa [hL, Sym2.eq_swap] at this

/-- **The third face.** -/
theorem third_face {v w1 w2 w3 : V} (h12 : w1 ≠ w2) (h13 : w1 ≠ w3) (h23 : w2 ≠ w3) (a1 : G.Adj v w1)
    (a2 : G.Adj v w2) (a3 : G.Adj v w3) {A B : H.ρ.Face} (hA : s(v, w1) ∈ H.ρ.faceEdges A)
    (hB : s(v, w1) ∈ H.ρ.faceEdges B) (hAB : A ≠ B) :
    ∃ dC : G.Dart, dC.fst = v ∧ H.ρ.face dC ≠ A ∧ H.ρ.face dC ≠ B ∧ s(v, w2) ∈ H.ρ.faceEdges (H.ρ.face dC) ∧
      s(v, w3) ∈ H.ρ.faceEdges (H.ρ.face dC) := by
  let d : G.Dart := ⟨(v, w1), a1⟩
  have hdv : d.fst = v := rfl
  have n1 := H.ρ.face_rot_ne H.cubic d (H.faceCycle _)
  have n2 := H.ρ.face_rot_rot_ne H.cubic d (H.faceCycle _)
  have n3 := H.ρ.face_rot_rot_ne_face_rot H.cubic d (H.faceCycle _)
  have f1 : (H.ρ.rot d).fst = v := by rw [H.ρ.fst_rot]
  have f2 : (H.ρ.rot (H.ρ.rot d)).fst = v := by rw [H.ρ.fst_rot, H.ρ.fst_rot]
  obtain ⟨d', hd'v, hC1, hC2⟩ : ∃ d' : G.Dart, d'.fst = v ∧ H.ρ.face d' ≠ A ∧ H.ρ.face d' ≠ B := by
    by_cases e0A : H.ρ.face d = A
    · by_cases e1B : H.ρ.face (H.ρ.rot d) = B
      · exact ⟨_, f2, fun e => n2 (e.trans e0A.symm), fun e => n3 (e.trans e1B.symm)⟩
      · exact ⟨_, f1, fun e => n1 (e.trans e0A.symm), e1B⟩
    · by_cases e0B : H.ρ.face d = B
      · by_cases e1A : H.ρ.face (H.ρ.rot d) = A
        · exact ⟨_, f2, fun e => n3 (e.trans e1A.symm), fun e => n2 (e.trans e0B.symm)⟩
        · exact ⟨_, f1, e1A, fun e => n1 (e.trans e0B.symm)⟩
      · exact ⟨d, hdv, e0A, e0B⟩
  obtain ⟨x, y, hxy, ax, ay, ex, ey⟩ := face_two_edges (H := H) d'
  rw [hd'v] at ax ay ex ey
  have hn1 : s(v, w1) ∉ H.ρ.faceEdges (H.ρ.face d') := fun h => by
    rcases edge_two_faces hA hB h hAB with e | e
    · exact hC1 e
    · exact hC2 e
  rcases nbr_of_three H h12 h13 h23 a1 a2 a3 ax with e1 | e1 | e1
  · rw [e1] at ex
    exact absurd ex hn1
  · rcases nbr_of_three H h12 h13 h23 a1 a2 a3 ay with e2 | e2 | e2
    · rw [e2] at ey
      exact absurd ey hn1
    · exact absurd (e1.trans e2.symm) hxy
    · rw [e1] at ex
      rw [e2] at ey
      exact ⟨d', hd'v, hC1, hC2, ex, ey⟩
  · rcases nbr_of_three H h12 h13 h23 a1 a2 a3 ay with e2 | e2 | e2
    · rw [e2] at ey
      exact absurd ey hn1
    · rw [e1] at ex
      rw [e2] at ey
      exact ⟨d', hd'v, hC1, hC2, ey, ex⟩
    · exact absurd (e1.trans e2.symm) hxy

end Erdos64.Planar.L9

end

#print axioms Erdos64.Planar.L9.third_face
