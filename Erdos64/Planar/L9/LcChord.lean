/-
Erdős Problem 64 for cubic planar graphs: LcSound, the true chord of two adjacent model faces (agent R3P,
2026-12-11), from HK's `pair_cross`.
-/
module

public import Erdos64.Planar.L9.LcFree

/-!
# The true chord

`true_chord`: two adjacent distinct model faces `i`, `j` share the edge between the labels at positions `k`, `k + 1`
of face `i`; the labels of face `j` at positions `m + 1`, `m` have the same images, and every common vertex of the two
faces is one of these two images.
-/

@[expose] public section

namespace Erdos64.Planar.L9

open SimpleGraph Erdos64.Planar

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {H : HK.HKData G} {m : LModel}

theorem psi_at (Rl : LmReal H m) {i k : ℕ} (hi : i < m.faces.length) (hk : k < (m.faces.getD i []).length) :
    Rl.psi ((m.faces.getD i []).getD k 0) = H.ρ.fvert (Rl.Df i) k :=
  (Rl.hface i k hi hk).symm

/-- **The true chord of two adjacent model faces.** -/
theorem true_chord (Rl : LmReal H m) {i j : ℕ} (hi : i < m.faces.length) (hj : j < m.faces.length) (hij : i ≠ j)
    (hadj : H.FaceAdj (H.ρ.face (Rl.Df i)) (H.ρ.face (Rl.Df j))) :
    ∃ k mm, k < (m.faces.getD i []).length ∧ mm < (m.faces.getD j []).length ∧
      Rl.psi ((m.faces.getD i []).getD k 0) =
        Rl.psi ((m.faces.getD j []).getD ((mm + 1) % (m.faces.getD j []).length) 0) ∧
      Rl.psi ((m.faces.getD i []).getD ((k + 1) % (m.faces.getD i []).length) 0) =
        Rl.psi ((m.faces.getD j []).getD mm 0) ∧
      ∀ w, w ∈ H.ρ.faceVerts (H.ρ.face (Rl.Df i)) → w ∈ H.ρ.faceVerts (H.ρ.face (Rl.Df j)) →
        w = Rl.psi ((m.faces.getD i []).getD k 0) ∨
          w = Rl.psi ((m.faces.getD i []).getD ((k + 1) % (m.faces.getD i []).length) 0) := by
  have hne := face_ne Rl hi hj hij
  obtain ⟨e, heA, heB⟩ := hadj
  obtain ⟨d, rfl, hdA, hdB⟩ := H.ρ.exists_dart_of_common_edge hne heA heB
  -- a common vertex: the head of `d`
  have hs : d.snd = H.ρ.fvert d 1 := by
    have := H.ρ.snd_fdart d 0
    rwa [H.ρ.fdart_zero d] at this
  have hxA : d.snd ∈ H.ρ.faceVerts (H.ρ.face (Rl.Df i)) := by
    rw [hdA, hs]
    exact H.ρ.fvert_mem_faceVerts_ex d 1
  have hxB : d.snd ∈ H.ρ.faceVerts (H.ρ.face (Rl.Df j)) := by
    rw [hdB]
    exact H.ρ.fst_mem_faceVerts d.symm
  obtain ⟨k, mm, hk, hm, h1, h2, hall⟩ := HK.S2.pair_cross H hne (Rl.hnorm i hi) (Rl.Df i) (Rl.Df j) rfl rfl hxA hxB
  have hli := Rl.hlen i hi
  have hlj := Rl.hlen j hj
  rw [hli] at hk
  rw [hlj] at hm
  rw [hli, wrapN_eq hk] at h1 hall
  rw [hlj, wrapN_eq hm] at h2 hall
  have hk1 : (k + 1) % (m.faces.getD i []).length < (m.faces.getD i []).length := Nat.mod_lt _ (by omega)
  have hm1 : (mm + 1) % (m.faces.getD j []).length < (m.faces.getD j []).length := Nat.mod_lt _ (by omega)
  refine ⟨k, mm, hk, hm, ?_, ?_, ?_⟩
  · rw [psi_at Rl hi hk, psi_at Rl hj hm1, h2]
  · rw [psi_at Rl hi hk1, psi_at Rl hj hm, h1]
  · intro w hwA hwB
    obtain ⟨p, hp, hpw⟩ := (H.ρ.mem_faceVerts_iff_exists (Rl.Df i) w).1 hwA
    obtain ⟨q, hq, hqw⟩ := (H.ρ.mem_faceVerts_iff_exists (Rl.Df j) w).1 hwB
    rw [hli] at hp
    rw [hlj] at hq
    rcases hall p q hp hq (hpw.trans hqw.symm) with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · left
      rw [psi_at Rl hi hk, hpw]
    · right
      rw [psi_at Rl hi hk1, hpw]

end Erdos64.Planar.L9

end

#print axioms Erdos64.Planar.L9.true_chord
