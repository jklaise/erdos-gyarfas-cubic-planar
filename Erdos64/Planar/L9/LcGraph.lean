/-
Erdős Problem 64 for cubic planar graphs: LcSound, graph facts for a realisation of a local model (agent R3P,
2026-12-11).
-/
module

public import Erdos64.Planar.L9.LmRealT
public import Erdos64.Planar.HK.S2.Item29

/-!
# Graph facts for a realisation

* `lab_lt`: face labels are below `nl` (`lmWB`).
* `psi_mem_face`: the image of a label of face `i` lies on the face of `Df i`.
* `same_face`: two labels of one face with one image are equal (a face visits a vertex once).
* `adj_of_common`: two model faces with a common image are adjacent.
* `face_ne`: distinct model faces are distinct faces.
-/

@[expose] public section

namespace Erdos64.Planar.L9

open SimpleGraph Erdos64.Planar

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {H : HK.HKData G} {m : LModel}

theorem lab_lt (hwb : lmWB m = true) {i x : ℕ} (hx : x ∈ m.faces.getD i []) : x < m.nl := by
  unfold lmWB at hwb
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hwb
  rcases Nat.lt_or_ge i m.faces.length with hi | hi
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at hx
    exact hwb.1.1.1 _ (List.getElem_mem hi) x hx
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hi, Option.getD_none] at hx
    simp at hx

theorem pos_of_mem {i x : ℕ} (hi : i < m.faces.length) (hx : x ∈ m.faces.getD i []) :
    ∃ k, k < (m.faces.getD i []).length ∧ (m.faces.getD i []).getD k 0 = x := by
  obtain ⟨k, hk, hkx⟩ := List.mem_iff_getElem.1 hx
  refine ⟨k, hk, ?_⟩
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some, hkx]

theorem psi_mem_face (Rl : LmReal H m) {i x : ℕ} (hi : i < m.faces.length) (hx : x ∈ m.faces.getD i []) :
    Rl.psi x ∈ H.ρ.faceVerts (H.ρ.face (Rl.Df i)) := by
  obtain ⟨k, hk, hkx⟩ := pos_of_mem hi hx
  rw [← hkx, ← Rl.hface i k hi hk]
  exact H.ρ.fvert_mem_faceVerts_ex (Rl.Df i) k

/-- **Two labels of one face with one image are equal.** -/
theorem same_face (Rl : LmReal H m) {i x y : ℕ} (hi : i < m.faces.length) (hx : x ∈ m.faces.getD i [])
    (hy : y ∈ m.faces.getD i []) (h : Rl.psi x = Rl.psi y) : x = y := by
  obtain ⟨kx, hkx, ex⟩ := pos_of_mem hi hx
  obtain ⟨ky, hky, ey⟩ := pos_of_mem hi hy
  rw [← ex, ← ey, ← Rl.hface i kx hi hkx, ← Rl.hface i ky hi hky] at h
  have hl := Rl.hlen i hi
  have := H.ρ.fvert_injOn (Rl.Df i) (H.faceCycle _) (by rw [hl]; exact hkx) (by rw [hl]; exact hky) h
  rw [← ex, ← ey, this]

theorem face_ne (Rl : LmReal H m) {i j : ℕ} (hi : i < m.faces.length) (hj : j < m.faces.length) (hij : i ≠ j) :
    H.ρ.face (Rl.Df i) ≠ H.ρ.face (Rl.Df j) := by
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · exact Rl.hdist i j h hj
  · exact fun e => Rl.hdist j i h hi e.symm

/-- **Two model faces with a common image are adjacent.** -/
theorem adj_of_common (Rl : LmReal H m) {i j x y : ℕ} (hi : i < m.faces.length) (hj : j < m.faces.length)
    (hij : i ≠ j) (hx : x ∈ m.faces.getD i []) (hy : y ∈ m.faces.getD j []) (h : Rl.psi x = Rl.psi y) :
    H.FaceAdj (H.ρ.face (Rl.Df i)) (H.ρ.face (Rl.Df j)) := by
  have h1 := psi_mem_face Rl hi hx
  have h2 := psi_mem_face Rl hj hy
  rw [← h] at h2
  obtain ⟨e, he1, he2, -⟩ := H.ρ.exists_common_edge H.cubic (face_ne Rl hi hj hij) h1 h2
  exact ⟨e, he1, he2⟩

end Erdos64.Planar.L9

end

#print axioms Erdos64.Planar.L9.same_face
#print axioms Erdos64.Planar.L9.adj_of_common
