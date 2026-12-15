/-
Erdős Problem 64 for cubic planar graphs: LcSound, two model faces meet in at most two vertices (agent R3P,
2026-12-11), from HK's `pair_cross` (two distinct normal faces with a common vertex share one edge, and their common
vertices are the ends of that edge).
-/
module

public import Erdos64.Planar.L9.LcGraph
public import Erdos64.Planar.HK.Cycles

/-!
# Common vertices of two model faces

`common_two`: if two distinct model faces have two distinct common vertices `u`, `v`, every common vertex is `u`
or `v`.
-/

@[expose] public section

namespace Erdos64.Planar.L9

open SimpleGraph Erdos64.Planar

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {H : HK.HKData G} {m : LModel}

/-- **Two distinct model faces meet in at most two vertices.** -/
theorem common_two (Rl : LmReal H m) {i j : ℕ} (hi : i < m.faces.length) (hj : j < m.faces.length) (hij : i ≠ j)
    {u v w : V} (hu1 : u ∈ H.ρ.faceVerts (H.ρ.face (Rl.Df i))) (hu2 : u ∈ H.ρ.faceVerts (H.ρ.face (Rl.Df j)))
    (hv1 : v ∈ H.ρ.faceVerts (H.ρ.face (Rl.Df i))) (hv2 : v ∈ H.ρ.faceVerts (H.ρ.face (Rl.Df j)))
    (huv : u ≠ v) (hw1 : w ∈ H.ρ.faceVerts (H.ρ.face (Rl.Df i)))
    (hw2 : w ∈ H.ρ.faceVerts (H.ρ.face (Rl.Df j))) : w = u ∨ w = v := by
  obtain ⟨k, m', hk, hm, -, -, hall⟩ := HK.S2.pair_cross H (face_ne Rl hi hj hij) (Rl.hnorm i hi) (Rl.Df i)
    (Rl.Df j) rfl rfl hu1 hu2
  -- every common vertex is one of the two ends `fvert (Df i) k`, `fvert (Df i) (wrapN _ k)`
  have hend : ∀ z, z ∈ H.ρ.faceVerts (H.ρ.face (Rl.Df i)) → z ∈ H.ρ.faceVerts (H.ρ.face (Rl.Df j)) →
      z = H.ρ.fvert (Rl.Df i) k ∨ z = H.ρ.fvert (Rl.Df i) (HK.S2.wrapN (H.ρ.faceLen (H.ρ.face (Rl.Df i))) k) := by
    intro z hz1 hz2
    obtain ⟨p, hp, hpz⟩ := (H.ρ.mem_faceVerts_iff_exists (Rl.Df i) z).1 hz1
    obtain ⟨q, hq, hqz⟩ := (H.ρ.mem_faceVerts_iff_exists (Rl.Df j) z).1 hz2
    rcases hall p q hp hq (hpz.trans hqz.symm) with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact Or.inl hpz.symm
    · exact Or.inr hpz.symm
  rcases hend u hu1 hu2 with eu | eu <;> rcases hend v hv1 hv2 with ev | ev <;>
    rcases hend w hw1 hw2 with ew | ew
  all_goals first
    | exact absurd (eu.trans ev.symm) huv
    | exact Or.inl (ew.trans eu.symm)
    | exact Or.inr (ew.trans ev.symm)

end Erdos64.Planar.L9

end

#print axioms Erdos64.Planar.L9.common_two
