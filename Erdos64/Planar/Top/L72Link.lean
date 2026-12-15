/-
Erdős Problem 64 for cubic planar graphs: a link through a spoke needs both faces of the spoke to be 6-faces
(agent L72, 2026-12-02).
-/
module

public import Erdos64.Planar.Top.L72Pair

/-!
# The link bound `lnkRow2`

The sender of a link at the spoke `x.symm` (`lnk H x`) is the face of `e = rot (rot x)`, a dart at the far end
`x.fst` of the spoke. Its neighbours across its first and its last edge at that vertex are the two faces that
contain the spoke: `nz e 0 = |face x|` (`S12.nz_rot_rot_zero`) and `nz e len = |face x.symm|` when the sender has
length `len + 1` (`nz_sender_last`). All three link patterns (Rules 7(b), 8, 11) need both to be 6-faces. So:

* `lnk_spoke_right`: a link into the vertex `j` of a face through its spoke is zero unless the face across the
  edge `j` is a 6-face (`S12.lnk_spoke_succ` is the same with the edge `j - 1`).
* At a cluster `c` of `f`: `lnk_zero_after` (the face across the edge after the path vertex `i`),
  `lnk_zero_before` (the face across the edge before the path vertex `i + 1`), `lnk_zero_before0` (the face across
  the edge of `f` before the path, at the first path vertex).
-/

@[expose] public section

namespace Erdos64.Planar.Top.L72

open SimpleGraph Finset HK.S5 HK.S3

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The last neighbour of the sender face of the spoke `x.symm` is the face of `x.symm`. -/
theorem nz_sender_last (H : HK.HKData G) (x : G.Dart) (len : ℕ)
    (hlen : H.ρ.faceLen (H.ρ.face (H.ρ.rot (H.ρ.rot x))) = len + 1) :
    nz H (H.ρ.rot (H.ρ.rot x)) len = H.ρ.faceLen (H.ρ.face x.symm) := by
  have hp : H.ρ.facePerm (H.ρ.fdart (H.ρ.rot (H.ρ.rot x)) len) = H.ρ.rot (H.ρ.rot x) := by
    rw [← H.ρ.fdart_succ]
    have h2 := H.ρ.fdart_faceLen (H.ρ.rot (H.ρ.rot x))
    rw [hlen] at h2
    exact h2
  rw [H.ρ.facePerm_apply] at hp
  have hq : (H.ρ.fdart (H.ρ.rot (H.ρ.rot x)) len).symm = H.ρ.rot x := by
    have h3 := congrArg (fun y => H.ρ.rot (H.ρ.rot y)) hp
    simp only [H.ρ.rot_rot_rot H.cubic] at h3
    exact h3
  unfold nz RotationSystem.nbr
  rw [hq, H.ρ.face_rot]

/-- **lnkRow2 (the face after the spoke).** A link into the vertex `j` of the face of `d` through its spoke is
zero unless the face across the edge `j` is a 6-face. -/
theorem lnk_spoke_right (H : HK.HKData G) (d : G.Dart) (j : ℕ)
    (h6 : H.ρ.faceLen (H.ρ.nbr d j) ≠ 6) : lnk H (H.ρ.spoke d j).symm = 0 := by
  by_contra hx
  obtain ⟨-, hcase⟩ := m3b_lnk_cases H _ hx
  have key : ∀ len, H.ρ.faceLen (H.ρ.face (H.ρ.rot (H.ρ.rot (H.ρ.spoke d j).symm))) = len + 1 →
      nz H (H.ρ.rot (H.ρ.rot (H.ρ.spoke d j).symm)) len ≠ 6 := by
    intro len hlen
    rw [nz_sender_last H _ len hlen, SimpleGraph.Dart.symm_symm, H.ρ.face_spoke]
    exact h6
  rcases hcase with h | h | h
  · exact key 2 (by rw [h.1]) h.2.2.2
  · exact key 2 (by rw [h.1]) h.2.2.2
  · exact key 4 (by rw [h.1]) (h.2 4 (by norm_num))

/-- At a cluster: no link at the path vertex `i` unless the face across the edge after it is a 6-face. -/
theorem lnk_zero_after {H : HK.HKData G} {F : H.ρ.Face} (c : Cluster H F) (i : ℕ)
    (h6 : H.ρ.faceLen (H.ρ.nbr c.d₀ i) ≠ 6) : lnk H (H.ρ.spoke c.d₀ i).symm = 0 :=
  lnk_spoke_right H c.d₀ i h6

/-- At a cluster: no link at the path vertex `j + 1` unless the face across the edge `j` is a 6-face. -/
theorem lnk_zero_before {H : HK.HKData G} {F : H.ρ.Face} (c : Cluster H F) (j : ℕ)
    (h6 : H.ρ.faceLen (H.ρ.nbr c.d₀ j) ≠ 6) : lnk H (H.ρ.spoke c.d₀ (j + 1)).symm = 0 :=
  S12.lnk_spoke_succ H c.d₀ j h6

/-- At a cluster: no link at the first path vertex unless the face across the edge before the path is a
6-face. -/
theorem lnk_zero_before0 {H : HK.HKData G} {F : H.ρ.Face} (c : Cluster H F) (hn : 1 ≤ H.ρ.faceLen F)
    (h6 : H.ρ.faceLen (H.ρ.nbr c.d₀ (H.ρ.faceLen F - 1)) ≠ 6) : lnk H (H.ρ.spoke c.d₀ 0).symm = 0 := by
  have hsp : H.ρ.spoke c.d₀ 0 = H.ρ.spoke (H.ρ.fdart c.d₀ (H.ρ.faceLen F - 1)) (0 + 1) := by
    unfold RotationSystem.spoke
    rw [fdart_pre c hn 0]
  rw [hsp]
  exact S12.lnk_spoke_succ H (H.ρ.fdart c.d₀ (H.ρ.faceLen F - 1)) 0 h6

end Erdos64.Planar.Top.L72

end

#print axioms Erdos64.Planar.Top.L72.nz_sender_last
#print axioms Erdos64.Planar.Top.L72.lnk_spoke_right
#print axioms Erdos64.Planar.Top.L72.lnk_zero_before0
