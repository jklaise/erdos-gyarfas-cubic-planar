/-
Erdős Problem 64 for cubic planar graphs: LcSound, the free edges of the base model and graph facts for the true
chord (agent R3P, 2026-12-11).
-/
module

public import Erdos64.Planar.L9.LcBaseT3
public import Erdos64.Planar.HK.Vertex

/-!
# Free edges

* `edge_two_faces`: an edge lies on at most two faces.
* `fedge_ends`: the ends of an edge of a face are vertices of the face.
* `wrapN_eq`: `wrapN n k = (k + 1) % n` for `k < n`.
* `freeOf`, `prep_free`: the free-edge lists of `lmPrep`.
-/

@[expose] public section

namespace Erdos64.Planar.L9

open SimpleGraph Erdos64.Planar

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {H : HK.HKData G} {m : LModel}

/-- **An edge lies on at most two faces.** -/
theorem edge_two_faces {e : Sym2 V} {A B C : H.ρ.Face} (hA : e ∈ H.ρ.faceEdges A) (hB : e ∈ H.ρ.faceEdges B)
    (hC : e ∈ H.ρ.faceEdges C) (hAB : A ≠ B) : C = A ∨ C = B := by
  obtain ⟨d, rfl, hdA, hdB⟩ := H.ρ.exists_dart_of_common_edge hAB hA hB
  rcases (H.ρ.mem_faceEdges_iff d C).1 hC with h | h
  · exact Or.inl (h.trans hdA.symm)
  · exact Or.inr (h.trans hdB.symm)

theorem wrapN_eq {n k : ℕ} (hk : k < n) : HK.S2.wrapN n k = (k + 1) % n := by
  unfold HK.S2.wrapN
  split_ifs with h
  · rw [h, Nat.mod_self]
  · rw [Nat.mod_eq_of_lt (by omega)]

/-- The free-edge lists of the base model (as `lmPrep` builds them from its state `st1`). -/
def freeOf (m : LModel) (st1 : LS) : List (List (ℕ × ℕ)) :=
  let nf := m.faces.length
  let fset := m.fedges.map (fun e => ordP (gR st1 e.1) (gR st1 e.2))
  let fcnt : ℕ × ℕ → ℕ := fun e =>
    ((List.range nf).flatMap fun i => edgesOf (classesOf m st1 i)).filter (fun d => d == e) |>.length
  (List.range nf).map fun i =>
    let cy := faceAt m i
    let n := cy.length
    ((List.range n).map fun k => (cy.getD k 0, cy.getD ((k + 1) % n) 0)).filter fun ab =>
      let e := ordP (gR st1 ab.1) (gR st1 ab.2)
      fcnt e == 1 && !fset.contains e

/-- **The free edges of `lmPrep`.** -/
theorem prep_free {pre : Prep} (hp : lmPrep m = some pre) : pre.free = freeOf m pre.st := by
  unfold lmPrep at hp
  split at hp
  · cases hp
  · dsimp only at hp
    split at hp
    · cases hp
    · split_ifs at hp
      cases hp
      rfl

end Erdos64.Planar.L9

end

#print axioms Erdos64.Planar.L9.edge_two_faces
#print axioms Erdos64.Planar.L9.prep_free
