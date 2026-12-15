/-
Erdős Problem 64 for cubic planar graphs: Lemma 5.2 for `3`-faces, input N3 (`hl1–hl3`).
-/
module

public import Erdos64.Planar.HK.S5.Three6
public import Erdos64.Planar.HK.S5.Sole

/-!
# Lemma 5.2 for `3`-faces: the link inputs of a `(6,9,6)` sender

For a `3`-face `f = face d` with neighbour lengths `(6, 9, 6)` at positions `0, 1, 2`, the link leg
`lnk (spoke d 0)` is `2/3` when the receiver `R = face (rot (rot (spoke d 0).symm))` has length at
least `7` and is `Semi` to `f`.

The receiver is the third face at the far end `x = (spoke d 0).snd`. The base `fdart d 2` is a
`Conf9` base: its labelled vertex `W 4` is `x`, and its `Dm` faces are `nbr d 2`, `nbr d 0`,
`nbr d 1`. Then `item211_strong` excludes the lengths `5` and `6`, `item23_three` excludes `3`,
and `U7` excludes `4`. `three_faces_false` and the corner distinctness give `Semi`.
-/

@[expose] public section

namespace Erdos64.Planar.HK.S5

open SimpleGraph Finset Erdos64.Planar.HK.S2.S669

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

open scoped Classical

/-- The face of the reversed spoke at position `j` of a `3`-face is the neighbour `nbr d (j+2)`. -/
theorem three_face_spoke_symm (H : HK.HKData G) (d : G.Dart)
    (h3 : H.ρ.faceLen (H.ρ.face d) = 3) (j : ℕ) :
    H.ρ.face (H.ρ.spoke d j).symm = H.ρ.nbr d (j + 2) := by
  have h2 : H.ρ.face (H.ρ.rot (H.ρ.rot (H.ρ.fdart d j))) = H.ρ.nbr d (j + 2) := by
    have hj3 : H.ρ.faceLen (H.ρ.face (H.ρ.fdart d j)) = 3 := by
      rw [H.ρ.face_fdart]
      exact h3
    rw [← delta0_nbr_two H (H.ρ.fdart d j) hj3, nbr_fdart]
  rw [← h2, H.ρ.face_rot]
  rfl

/-- The three faces at a corner `a` are pairwise adjacent: the two faces at `rot a` and
`rot (rot a)` share the edge of `rot a`. -/
theorem corner_adj (H : HK.HKData G) (a : G.Dart) :
    H.FaceAdj (H.ρ.face (H.ρ.rot a)) (H.ρ.face (H.ρ.rot (H.ρ.rot a))) := by
  refine ⟨(H.ρ.rot a).edge, H.ρ.edge_mem_faceEdges (H.ρ.rot a), ?_⟩
  have h := H.ρ.edge_mem_faceEdges_symm (H.ρ.rot a)
  rw [← H.ρ.face_rot] at h
  exact h

/-- A face sharing an edge with `face d` is a neighbour of `d`. -/
theorem adj_face_nbr (H : HK.HKData G) (d : G.Dart) (h3 : H.ρ.faceLen (H.ρ.face d) = 3)
    (g : H.ρ.Face) (hgf : g ≠ H.ρ.face d) (hadj : H.FaceAdj (H.ρ.face d) g) :
    ∃ j, j < 3 ∧ g = H.ρ.nbr d j := by
  obtain ⟨e, he1, he2⟩ := hadj
  unfold RotationSystem.faceEdges at he1 he2
  obtain ⟨a, ha, hae⟩ := Finset.mem_image.1 he1
  obtain ⟨b, hb, hbe⟩ := Finset.mem_image.1 he2
  rw [H.ρ.mem_darts] at ha hb
  obtain ⟨j, -, hj⟩ := H.ρ.exists_fdart_eq d ha
  have hab : b = a ∨ b = a.symm := by
    have h : s(b.fst, b.snd) = s(a.fst, a.snd) := hbe.trans hae.symm
    rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl (SimpleGraph.Dart.ext _ _ (Prod.ext h1 h2))
    · exact Or.inr (SimpleGraph.Dart.ext _ _ (Prod.ext h1 h2))
  rcases hab with rfl | rfl
  · exact absurd (hb.symm.trans ha) hgf
  · refine ⟨j % 3, Nat.mod_lt _ (by norm_num), ?_⟩
    rw [← hb, ← hj]
    exact (show H.ρ.face (H.ρ.fdart d j).symm = H.ρ.nbr d j from rfl).trans
      (three_nbr_mod H d h3 j)

/-- The labelled vertex `W 4` of the base `fdart d 2` is the far end of the spoke at `d`. -/
theorem three_W4 (H : HK.HKData G) (d : G.Dart) (h3 : H.ρ.faceLen (H.ρ.face d) = 3) :
    W H (H.ρ.fdart d 2) 4 = (H.ρ.spoke d 0).snd := by
  have hsp : H.ρ.spoke (H.ρ.fdart d 2) 1 = H.ρ.spoke d 0 := by
    unfold RotationSystem.spoke
    rw [fdart_fdart' H d 2 1, show (2 + 1 : ℕ) = 0 + 3 from rfl, three_fdart_period H d h3 0]
  show (H.ρ.spoke (H.ρ.fdart d 2) 1).snd = _
  rw [hsp]

/-- The base `fdart d 2` of a `(6,9,6)` `3`-face is a `Conf9` base. -/
theorem three_conf9 (H : HK.HKData G) (d : G.Dart) (h3 : H.ρ.faceLen (H.ρ.face d) = 3)
    (h0 : nz H d 0 = 6) (h1 : nz H d 1 = 9) (h2 : nz H d 2 = 6) :
    Conf9 H (H.ρ.fdart d 2) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [H.ρ.face_fdart]
    exact h3
  · have e : H.ρ.nbr (H.ρ.fdart d 2) 0 = H.ρ.nbr d 2 := by
      simp only [nbr_fdart, add_zero]
    show H.ρ.faceLen (H.ρ.nbr (H.ρ.fdart d 2) 0) = 6
    rw [e]
    exact h2
  · have e : H.ρ.nbr (H.ρ.fdart d 2) 1 = H.ρ.nbr d 0 := by
      rw [nbr_fdart]
      exact three_nbr_period H d h3 0
    show H.ρ.faceLen (H.ρ.nbr (H.ρ.fdart d 2) 1) = 6
    rw [e]
    exact h0
  · have e : H.ρ.nbr (H.ρ.fdart d 2) 2 = H.ρ.nbr d 1 := by
      rw [nbr_fdart]
      exact three_nbr_period H d h3 1
    show H.ρ.faceLen (H.ρ.nbr (H.ρ.fdart d 2) 2) = 9
    rw [e]
    exact h1

/-- The link leg `lnk (spoke d 0)` of a `(6,9,6)` `3`-face is at least `2/3`. -/
theorem three_lnk_six_nine_six (H : HK.HKData G) (d : G.Dart)
    (h3 : H.ρ.faceLen (H.ρ.face d) = 3) (h0 : nz H d 0 = 6) (h1 : nz H d 1 = 9)
    (h2 : nz H d 2 = 6) : 2 / 3 ≤ lnk H (H.ρ.spoke d 0) := by
  have hS : Conf9 H (H.ρ.fdart d 2) := three_conf9 H d h3 h0 h1 h2
  have hW4 := three_W4 H d h3
  -- the far end of the spoke lies on the receiver
  have hxR : (H.ρ.spoke d 0).snd ∈
      H.ρ.faceVerts (H.ρ.face (H.ρ.rot (H.ρ.rot (H.ρ.spoke d 0).symm))) := by
    have e : (H.ρ.rot (H.ρ.rot (H.ρ.spoke d 0).symm)).fst = (H.ρ.spoke d 0).snd := by
      rw [delta0_rot_fst H, delta0_rot_fst H]
      rfl
    rw [← e]
    exact distinct7_fvert_mem_faceVerts H _ 0
  -- the far end is not on the 3-face
  have hxf : (H.ρ.spoke d 0).snd ∉ H.ρ.faceVerts (H.ρ.face d) := by
    intro hx
    have hx' : (H.ρ.spoke d 0).snd ∈ H.ρ.faceVerts (H.ρ.face (Dm H (H.ρ.fdart d 2) 0)) := by
      show _ ∈ H.ρ.faceVerts (H.ρ.face (H.ρ.fdart d 2))
      rw [H.ρ.face_fdart]
      exact hx
    obtain ⟨c, hc, hcW⟩ := sole_label_face H (H.ρ.fdart d 2) hS 0 _ hx'
    have hc4 : c = 4 := W_injective hS (hcW.trans hW4.symm)
    rw [hc4] at hc
    exact absurd hc (by decide)
  have hRf : H.ρ.face (H.ρ.rot (H.ρ.rot (H.ρ.spoke d 0).symm)) ≠ H.ρ.face d := by
    intro h
    apply hxf
    rw [← h]
    exact hxR
  -- the corners at the far end
  have k1 : H.ρ.face (H.ρ.spoke d 0).symm = H.ρ.nbr d 2 := three_face_spoke_symm H d h3 0
  have k0 : H.ρ.face (H.ρ.rot (H.ρ.spoke d 0).symm) = H.ρ.nbr d 0 := by
    rw [H.ρ.face_rot, Dart.symm_symm]
    exact H.ρ.face_spoke d 0
  have hR2 : H.ρ.face (H.ρ.rot (H.ρ.rot (H.ρ.spoke d 0).symm)) ≠ H.ρ.nbr d 2 := fun h =>
    (faces_at_distinct H (H.ρ.spoke d 0).symm).2.1 (k1.trans h.symm)
  have hR0 : H.ρ.face (H.ρ.rot (H.ρ.rot (H.ρ.spoke d 0).symm)) ≠ H.ρ.nbr d 0 := fun h =>
    (faces_at_distinct H (H.ρ.spoke d 0).symm).2.2 (k0.trans h.symm)
  -- the receiver is not the third neighbour `nbr d 1` (its label `W 4` is not in `Dm 3`)
  have hface3 : H.ρ.face (Dm H (H.ρ.fdart d 2) 3) = H.ρ.nbr d 1 := by
    have e : H.ρ.nbr (H.ρ.fdart d 2) 2 = H.ρ.nbr d 1 := by
      rw [nbr_fdart]
      exact three_nbr_period H d h3 1
    exact (show H.ρ.face (Dm H (H.ρ.fdart d 2) 3) = H.ρ.nbr (H.ρ.fdart d 2) 2 from rfl).trans e
  have hR1 : H.ρ.face (H.ρ.rot (H.ρ.rot (H.ρ.spoke d 0).symm)) ≠ H.ρ.nbr d 1 := by
    intro h
    have hx3 : (H.ρ.spoke d 0).snd ∈ H.ρ.faceVerts (H.ρ.face (Dm H (H.ρ.fdart d 2) 3)) := by
      rw [hface3, ← h]
      exact hxR
    obtain ⟨c, hc, hcW⟩ := sole_label_face H (H.ρ.fdart d 2) hS 3 _ hx3
    have hc4 : c = 4 := W_injective hS (hcW.trans hW4.symm)
    rw [hc4] at hc
    exact absurd hc (by decide)
  -- the six `Dm` faces of the base avoid the receiver
  have hFdm : ∀ m : Fin 4, H.ρ.face (H.ρ.rot (H.ρ.rot (H.ρ.spoke d 0).symm)) ≠
      H.ρ.face (Dm H (H.ρ.fdart d 2) m) := by
    intro m
    fin_cases m
    · show _ ≠ H.ρ.face (H.ρ.fdart d 2)
      rw [H.ρ.face_fdart]
      exact hRf
    · show _ ≠ H.ρ.nbr (H.ρ.fdart d 2) 0
      rw [nbr_fdart]
      exact hR2
    · show _ ≠ H.ρ.nbr (H.ρ.fdart d 2) 1
      rw [nbr_fdart, show H.ρ.nbr d (2 + 1) = H.ρ.nbr d 0 from three_nbr_period H d h3 0]
      exact hR0
    · show _ ≠ H.ρ.nbr (H.ρ.fdart d 2) 2
      rw [nbr_fdart, show H.ρ.nbr d (2 + 2) = H.ρ.nbr d 1 from three_nbr_period H d h3 1]
      exact hR1
  -- the receiver has length at least `7`
  have hR3 : 3 ≤ H.ρ.faceLen (H.ρ.face (H.ρ.rot (H.ρ.rot (H.ρ.spoke d 0).symm))) :=
    H.three_le_faceLen _
  have hR4 : H.ρ.faceLen (H.ρ.face (H.ρ.rot (H.ρ.rot (H.ρ.spoke d 0).symm))) ≠ 4 := fun h =>
    H.faceLen_notMem_U7 _ (by rw [h]; simp [U7])
  have hR3' : H.ρ.faceLen (H.ρ.face (H.ρ.rot (H.ρ.rot (H.ρ.spoke d 0).symm))) ≠ 3 := by
    intro h
    have hfh : H.FaceAdj (H.ρ.nbr d 0) (H.ρ.face (H.ρ.rot (H.ρ.rot (H.ρ.spoke d 0).symm))) := by
      have hc := corner_adj H (H.ρ.spoke d 0).symm
      rw [k0] at hc
      exact hc
    have hfg : H.FaceAdj (H.ρ.nbr d 0) (H.ρ.face d) := H.faceAdj_comm (nbr_adj H d 0).1
    exact hRf (H.item23_three (H.ρ.nbr d 0) (H.ρ.face d) _ h0 h3 h hfg hfh).symm
  have hR56 : H.ρ.faceLen (H.ρ.face (H.ρ.rot (H.ρ.rot (H.ρ.spoke d 0).symm))) ≠ 5 ∧
      H.ρ.faceLen (H.ρ.face (H.ρ.rot (H.ρ.rot (H.ρ.spoke d 0).symm))) ≠ 6 := by
    constructor
    · intro h5
      rcases item211_strong hS hFdm (Or.inl h5) with h | ⟨h9, -, -⟩
      · exact h 4 (by rw [hW4]; exact hxR)
      · omega
    · intro h6
      rcases item211_strong hS hFdm (Or.inr (Or.inl h6)) with h | ⟨h9, -, -⟩
      · exact h 4 (by rw [hW4]; exact hxR)
      · omega
  have hR7 : 7 ≤ H.ρ.faceLen (H.ρ.face (H.ρ.rot (H.ρ.rot (H.ρ.spoke d 0).symm))) := by
    omega
  -- the receiver is semi-adjacent to `f`
  have hSemi : Semi H (H.ρ.face (H.ρ.rot (H.ρ.rot (H.ρ.spoke d 0)))) (H.ρ.face (H.ρ.rot (H.ρ.rot (H.ρ.spoke d 0).symm))) := by
    rw [rot_rot_spoke, H.ρ.face_fdart]
    refine ⟨Ne.symm hRf, fun hadj => ?_⟩
    obtain ⟨j, hj3, hjR⟩ := adj_face_nbr H d h3 _ hRf hadj
    interval_cases j
    · exact hR0 hjR
    · exact hR1 hjR
    · exact hR2 hjR
  unfold lnk
  rw [if_pos hSemi]
  simp [rot_rot_spoke, H.ρ.face_fdart, nz_fdart, h3, h0, h1, h2, hR7]

/-- Input N3, `hl1`. -/
theorem three_hl1 (H : HK.HKData G) (d₀ : G.Dart) (h3 : H.ρ.faceLen (H.ρ.face d₀) = 3) :
    nz H d₀ 0 = 6 → nz H d₀ 1 = 9 → nz H d₀ 2 = 6 → 2 / 3 ≤ lnk H (H.ρ.spoke d₀ 0) :=
  fun h0 h1 h2 => three_lnk_six_nine_six H d₀ h3 h0 h1 h2

/-- Input N3, `hl2`: the base `fdart d₀ 1`. -/
theorem three_hl2 (H : HK.HKData G) (d₀ : G.Dart) (h3 : H.ρ.faceLen (H.ρ.face d₀) = 3) :
    nz H d₀ 1 = 6 → nz H d₀ 2 = 9 → nz H d₀ 0 = 6 → 2 / 3 ≤ lnk H (H.ρ.spoke d₀ 1) := by
  intro h0 h1 h2
  have h3' : H.ρ.faceLen (H.ρ.face (H.ρ.fdart d₀ 1)) = 3 := by
    rw [H.ρ.face_fdart]
    exact h3
  have e0 : nz H (H.ρ.fdart d₀ 1) 0 = 6 := by
    rw [nz_fdart]
    exact h0
  have e1 : nz H (H.ρ.fdart d₀ 1) 1 = 9 := by
    rw [nz_fdart]
    exact h1
  have e2 : nz H (H.ρ.fdart d₀ 1) 2 = 6 := by
    rw [nz_fdart]
    show nz H d₀ 3 = 6
    rw [delta0_nz_three H d₀ h3 0]
    exact h2
  have key := three_lnk_six_nine_six H (H.ρ.fdart d₀ 1) h3' e0 e1 e2
  have hsp : H.ρ.spoke (H.ρ.fdart d₀ 1) 0 = H.ρ.spoke d₀ 1 := by
    unfold RotationSystem.spoke
    rw [H.ρ.fdart_zero]
  rw [hsp] at key
  exact key

/-- Input N3, `hl3`: the base `fdart d₀ 2`. -/
theorem three_hl3 (H : HK.HKData G) (d₀ : G.Dart) (h3 : H.ρ.faceLen (H.ρ.face d₀) = 3) :
    nz H d₀ 2 = 6 → nz H d₀ 0 = 9 → nz H d₀ 1 = 6 → 2 / 3 ≤ lnk H (H.ρ.spoke d₀ 2) := by
  intro h0 h1 h2
  have h3' : H.ρ.faceLen (H.ρ.face (H.ρ.fdart d₀ 2)) = 3 := by
    rw [H.ρ.face_fdart]
    exact h3
  have e0 : nz H (H.ρ.fdart d₀ 2) 0 = 6 := by
    rw [nz_fdart]
    exact h0
  have e1 : nz H (H.ρ.fdart d₀ 2) 1 = 9 := by
    rw [nz_fdart]
    show nz H d₀ 3 = 9
    rw [delta0_nz_three H d₀ h3 0]
    exact h1
  have e2 : nz H (H.ρ.fdart d₀ 2) 2 = 6 := by
    rw [nz_fdart]
    show nz H d₀ 4 = 6
    rw [delta0_nz_three H d₀ h3 1]
    exact h2
  have key := three_lnk_six_nine_six H (H.ρ.fdart d₀ 2) h3' e0 e1 e2
  have hsp : H.ρ.spoke (H.ρ.fdart d₀ 2) 0 = H.ρ.spoke d₀ 2 := by
    unfold RotationSystem.spoke
    rw [H.ρ.fdart_zero]
  rw [hsp] at key
  exact key

end Erdos64.Planar.HK.S5

end
