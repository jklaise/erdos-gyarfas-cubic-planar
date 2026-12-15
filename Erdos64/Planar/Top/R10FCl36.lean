/-
Erdős Problem 64 for cubic planar graphs: the cluster of type `(3,6)` (`hk11`) on a 3-face and a 6-face across two
consecutive edges of `f`, with its start dart (agent R10F, 2026-12-10). The proof of
`HK.S3.exists_cluster_three_five` (`HK/S3/ClusterExample.lean`) with a 6-face: labels of `hk11`: `T = [3,1,0]`,
`F = [3,6,5,4,2,1]`, path `0,1,2`.
-/
module

public import Erdos64.Planar.HK.S3.ClusterExample

@[expose] public section

namespace Erdos64.Planar.Top.R10F.Max17

open SimpleGraph Finset Erdos64.Planar Erdos64.Planar.HK Erdos64.Planar.HK.S3

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **The `(3,6)` cluster at `d₀`**: a 3-face across the edge `0` and a 6-face across the edge `1` of `f` form a cluster
of type `hk11` with start dart `d₀`. -/
theorem r10f_cluster36 (H : HK.HKData G) (d₀ : G.Dart)
    (h3 : H.ρ.faceLen (H.ρ.nbr d₀ 0) = 3) (h6 : H.ρ.faceLen (H.ρ.nbr d₀ 1) = 6) :
    ∃ c : Cluster H (H.ρ.face d₀), c.T = hk11 ∧ c.d₀ = d₀ ∧
      c.faceSet = {H.ρ.nbr d₀ 0, H.ρ.nbr d₀ 1} := by
  obtain ⟨dm, hdm⟩ : ∃ dm : G.Dart, dm = (H.ρ.fdart d₀ 0).symm := ⟨_, rfl⟩
  obtain ⟨dF, hdF⟩ : ∃ dF : G.Dart, dF = (H.ρ.fdart d₀ 1).symm := ⟨_, rfl⟩
  have hfm : H.ρ.nbr d₀ 0 = H.ρ.face dm := by rw [hdm]; rfl
  have hfF : H.ρ.nbr d₀ 1 = H.ρ.face dF := by rw [hdF]; rfl
  rw [hfm] at h3 ⊢
  rw [hfF] at h6 ⊢
  have hlen : H.ρ.faceLen (H.ρ.face dm) = 3 := h3
  have hlenF : H.ρ.faceLen (H.ρ.face dF) = 6 := h6
  have h0 : H.ρ.fvert dm 0 = H.ρ.fvert d₀ 1 := by
    rw [hdm]; exact H.ρ.fvert_symm_zero d₀ 0
  have h1 : H.ρ.fvert dm 1 = H.ρ.fvert d₀ 0 := by
    rw [hdm]; exact H.ρ.fvert_symm_one d₀ 0
  have g0 : H.ρ.fvert dF 0 = H.ρ.fvert d₀ 2 := by
    rw [hdF]; exact H.ρ.fvert_symm_zero d₀ 1
  have g1 : H.ρ.fvert dF 1 = H.ρ.fvert d₀ 1 := by
    rw [hdF]; exact H.ρ.fvert_symm_one d₀ 1
  have hf3 : 3 ≤ H.ρ.faceLen (H.ρ.face d₀) := H.three_le_faceLen _
  have hA01 : H.ρ.fvert d₀ 0 ≠ H.ρ.fvert d₀ 1 :=
    HK.S3.ne_fvert (H := H) d₀ _ rfl (by omega) (by omega) (by norm_num)
  have hA02 : H.ρ.fvert d₀ 0 ≠ H.ρ.fvert d₀ 2 :=
    HK.S3.ne_fvert (H := H) d₀ _ rfl (by omega) (by omega) (by norm_num)
  have hA12 : H.ρ.fvert d₀ 1 ≠ H.ρ.fvert d₀ 2 :=
    HK.S3.ne_fvert (H := H) d₀ _ rfl (by omega) (by omega) (by norm_num)
  have hne : H.ρ.face d₀ ≠ H.ρ.face dm := by
    have h := H.face_ne_face_symm (H.ρ.fdart d₀ 0)
    rw [H.ρ.face_fdart] at h
    rw [hdm]
    exact h
  have hneF : H.ρ.face d₀ ≠ H.ρ.face dF := by
    have h := H.face_ne_face_symm (H.ρ.fdart d₀ 1)
    rw [H.ρ.face_fdart] at h
    rw [hdF]
    exact h
  -- the apex: the third vertex of the 6-face is the third vertex of the 3-face
  have hapex : H.ρ.fvert dF 2 = H.ρ.fvert dm 2 := by
    have e2 : H.ρ.fvert dF 2 = (H.ρ.spoke d₀ 1).snd := by
      rw [hdF]; exact H.ρ.fvert_symm_two d₀ 1
    have hface_e : H.ρ.face (H.ρ.spoke d₀ 1).symm = H.ρ.face dm := by
      rw [hdm]; exact H.ρ.face_spoke_succ_symm d₀ H.cubic 0
    obtain ⟨j, hj, hje⟩ := H.ρ.exists_fdart_eq dm hface_e
    rw [hlen] at hj
    have hsnd : H.ρ.fvert dm (j + 1) = H.ρ.fvert d₀ 1 := by
      have h : (H.ρ.fdart dm j).snd = (H.ρ.spoke d₀ 1).symm.snd :=
        congrArg (fun e : G.Dart => e.snd) hje
      rw [H.ρ.snd_fdart] at h
      rw [h, ← H.ρ.fst_spoke d₀ 1]
      rfl
    have hfst : H.ρ.fvert dm j = (H.ρ.spoke d₀ 1).snd :=
      congrArg (fun e : G.Dart => e.fst) hje
    interval_cases j
    · exact absurd (h1.symm.trans hsnd) hA01
    · exact absurd (hsnd.trans h0.symm)
        (HK.S3.ne_fvert (H := H) dm 3 hlen (by norm_num) (by norm_num) (by norm_num))
    · rw [e2, hfst]
  -- the two neighbour faces: the vertices of a neighbour face on `f` are the ends of its edge
  have hcv0 : ∀ x, x ∈ H.ρ.faceVerts (H.ρ.face d₀) → x ∈ H.ρ.faceVerts (H.ρ.face dm) →
      x = H.ρ.fvert d₀ 0 ∨ x = H.ρ.fvert d₀ 1 := by
    intro x hx hx'
    have hn : H.ρ.face (H.ρ.fdart d₀ 0) ∉ H.exc ∨ H.ρ.face (H.ρ.fdart d₀ 0).symm ∉ H.exc := by
      right
      rw [← hdm]
      exact H.normal_of_faceLen_le (by rw [hlen]; norm_num)
    have hx1 : x ∈ H.ρ.faceVerts (H.ρ.face (H.ρ.fdart d₀ 0)) := by
      rw [H.ρ.face_fdart]; exact hx
    have hx2 : x ∈ H.ρ.faceVerts (H.ρ.face (H.ρ.fdart d₀ 0).symm) := by
      rw [← hdm]; exact hx'
    rcases H.common_vertex_two_faces (H.ρ.fdart d₀ 0) hn hx1 hx2 with h | h
    · exact Or.inl h
    · exact Or.inr (by rw [h]; exact H.ρ.snd_fdart d₀ 0)
  have hcv1 : ∀ x, x ∈ H.ρ.faceVerts (H.ρ.face d₀) → x ∈ H.ρ.faceVerts (H.ρ.face dF) →
      x = H.ρ.fvert d₀ 1 ∨ x = H.ρ.fvert d₀ 2 := by
    intro x hx hx'
    have hn : H.ρ.face (H.ρ.fdart d₀ 1) ∉ H.exc ∨ H.ρ.face (H.ρ.fdart d₀ 1).symm ∉ H.exc := by
      right
      rw [← hdF]
      exact H.normal_of_faceLen_le (by rw [hlenF]; norm_num)
    have hx1 : x ∈ H.ρ.faceVerts (H.ρ.face (H.ρ.fdart d₀ 1)) := by
      rw [H.ρ.face_fdart]; exact hx
    have hx2 : x ∈ H.ρ.faceVerts (H.ρ.face (H.ρ.fdart d₀ 1).symm) := by
      rw [← hdF]; exact hx'
    rcases H.common_vertex_two_faces (H.ρ.fdart d₀ 1) hn hx1 hx2 with h | h
    · exact Or.inl h
    · exact Or.inr (by rw [h]; exact H.ρ.snd_fdart d₀ 1)
  -- the new vertices are off `f`
  have hz_notf : H.ρ.fvert dm 2 ∉ H.ρ.faceVerts (H.ρ.face d₀) := by
    intro hz
    rcases hcv0 _ hz (H.ρ.fvert_mem_faceVerts_ex dm 2) with h | h
    · exact HK.S3.ne_fvert (H := H) dm 3 hlen (by norm_num) (by norm_num) (by norm_num)
        (h.trans h1.symm)
    · exact HK.S3.ne_fvert (H := H) dm 3 hlen (by norm_num) (by norm_num) (by norm_num)
        (h.trans h0.symm)
  have hoffF : ∀ k, 3 ≤ k → k < 6 → H.ρ.fvert dF k ∉ H.ρ.faceVerts (H.ρ.face d₀) := by
    intro k hk3 hk6 hb
    rcases hcv1 _ hb (H.ρ.fvert_mem_faceVerts_ex dF k) with h | h
    · exact HK.S3.ne_fvert (H := H) dF 6 hlenF hk6 (by norm_num) (by omega) (h.trans g1.symm)
    · exact HK.S3.ne_fvert (H := H) dF 6 hlenF hk6 (by norm_num) (by omega) (h.trans g0.symm)
  have hb3_notf := hoffF 3 (by norm_num) (by norm_num)
  have hb4_notf := hoffF 4 (by norm_num) (by norm_num)
  have hb5_notf := hoffF 5 (by norm_num) (by norm_num)
  have ez0 : H.ρ.fvert dm 2 ≠ H.ρ.fvert d₀ 0 :=
    HK.S3.ne_of_not_mem hz_notf (H.ρ.fvert_mem_faceVerts_ex d₀ 0)
  have ez1 : H.ρ.fvert dm 2 ≠ H.ρ.fvert d₀ 1 :=
    HK.S3.ne_of_not_mem hz_notf (H.ρ.fvert_mem_faceVerts_ex d₀ 1)
  have ez2 : H.ρ.fvert dm 2 ≠ H.ρ.fvert d₀ 2 :=
    HK.S3.ne_of_not_mem hz_notf (H.ρ.fvert_mem_faceVerts_ex d₀ 2)
  have eb30 : H.ρ.fvert dF 3 ≠ H.ρ.fvert d₀ 0 :=
    HK.S3.ne_of_not_mem hb3_notf (H.ρ.fvert_mem_faceVerts_ex d₀ 0)
  have eb31 : H.ρ.fvert dF 3 ≠ H.ρ.fvert d₀ 1 :=
    HK.S3.ne_of_not_mem hb3_notf (H.ρ.fvert_mem_faceVerts_ex d₀ 1)
  have eb32 : H.ρ.fvert dF 3 ≠ H.ρ.fvert d₀ 2 :=
    HK.S3.ne_of_not_mem hb3_notf (H.ρ.fvert_mem_faceVerts_ex d₀ 2)
  have eb40 : H.ρ.fvert dF 4 ≠ H.ρ.fvert d₀ 0 :=
    HK.S3.ne_of_not_mem hb4_notf (H.ρ.fvert_mem_faceVerts_ex d₀ 0)
  have eb41 : H.ρ.fvert dF 4 ≠ H.ρ.fvert d₀ 1 :=
    HK.S3.ne_of_not_mem hb4_notf (H.ρ.fvert_mem_faceVerts_ex d₀ 1)
  have eb42 : H.ρ.fvert dF 4 ≠ H.ρ.fvert d₀ 2 :=
    HK.S3.ne_of_not_mem hb4_notf (H.ρ.fvert_mem_faceVerts_ex d₀ 2)
  have eb50 : H.ρ.fvert dF 5 ≠ H.ρ.fvert d₀ 0 :=
    HK.S3.ne_of_not_mem hb5_notf (H.ρ.fvert_mem_faceVerts_ex d₀ 0)
  have eb51 : H.ρ.fvert dF 5 ≠ H.ρ.fvert d₀ 1 :=
    HK.S3.ne_of_not_mem hb5_notf (H.ρ.fvert_mem_faceVerts_ex d₀ 1)
  have eb52 : H.ρ.fvert dF 5 ≠ H.ρ.fvert d₀ 2 :=
    HK.S3.ne_of_not_mem hb5_notf (H.ρ.fvert_mem_faceVerts_ex d₀ 2)
  have ezb3 : H.ρ.fvert dm 2 ≠ H.ρ.fvert dF 3 := fun h =>
    HK.S3.ne_fvert (H := H) dF 6 hlenF (by norm_num) (by norm_num) (by norm_num) (hapex.trans h)
  have ezb4 : H.ρ.fvert dm 2 ≠ H.ρ.fvert dF 4 := fun h =>
    HK.S3.ne_fvert (H := H) dF 6 hlenF (by norm_num) (by norm_num) (by norm_num) (hapex.trans h)
  have ezb5 : H.ρ.fvert dm 2 ≠ H.ρ.fvert dF 5 := fun h =>
    HK.S3.ne_fvert (H := H) dF 6 hlenF (by norm_num) (by norm_num) (by norm_num) (hapex.trans h)
  have eb43 : H.ρ.fvert dF 4 ≠ H.ρ.fvert dF 3 :=
    HK.S3.ne_fvert (H := H) dF 6 hlenF (by norm_num) (by norm_num) (by norm_num)
  have eb53 : H.ρ.fvert dF 5 ≠ H.ρ.fvert dF 3 :=
    HK.S3.ne_fvert (H := H) dF 6 hlenF (by norm_num) (by norm_num) (by norm_num)
  have eb54 : H.ρ.fvert dF 5 ≠ H.ρ.fvert dF 4 :=
    HK.S3.ne_fvert (H := H) dF 6 hlenF (by norm_num) (by norm_num) (by norm_num)
  refine ⟨{ T := hk11
            mem := List.mem_append_left _ (by simp [typeList])
            d₀ := d₀
            face_d₀ := rfl
            φ := ![H.ρ.fvert d₀ 0, H.ρ.fvert d₀ 1, H.ρ.fvert d₀ 2, H.ρ.fvert dm 2,
              H.ρ.fvert dF 5, H.ρ.fvert dF 4, H.ρ.fvert dF 3]
            inj := ?_
            path_eq := ?_
            dart := ![H.ρ.fdart dm 2, H.ρ.fdart dF 2]
            dart_face_ne := ?_
            dart_len := ?_
            dart_vert := ?_ }, rfl, rfl, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;>
      first
      | rfl
      | exact absurd hij hA01
      | exact absurd hij hA01.symm
      | exact absurd hij hA02
      | exact absurd hij hA02.symm
      | exact absurd hij hA12
      | exact absurd hij hA12.symm
      | exact absurd hij ez0
      | exact absurd hij ez0.symm
      | exact absurd hij ez1
      | exact absurd hij ez1.symm
      | exact absurd hij ez2
      | exact absurd hij ez2.symm
      | exact absurd hij eb30
      | exact absurd hij eb30.symm
      | exact absurd hij eb31
      | exact absurd hij eb31.symm
      | exact absurd hij eb32
      | exact absurd hij eb32.symm
      | exact absurd hij eb40
      | exact absurd hij eb40.symm
      | exact absurd hij eb41
      | exact absurd hij eb41.symm
      | exact absurd hij eb42
      | exact absurd hij eb42.symm
      | exact absurd hij eb50
      | exact absurd hij eb50.symm
      | exact absurd hij eb51
      | exact absurd hij eb51.symm
      | exact absurd hij eb52
      | exact absurd hij eb52.symm
      | exact absurd hij ezb3
      | exact absurd hij ezb3.symm
      | exact absurd hij ezb4
      | exact absurd hij ezb4.symm
      | exact absurd hij ezb5
      | exact absurd hij ezb5.symm
      | exact absurd hij eb43
      | exact absurd hij eb43.symm
      | exact absurd hij eb53
      | exact absurd hij eb53.symm
      | exact absurd hij eb54
      | exact absurd hij eb54.symm
  · intro i
    fin_cases i <;> rfl
  · intro m
    fin_cases m
    · change H.ρ.face (H.ρ.fdart dm 2) ≠ H.ρ.face d₀
      rw [H.ρ.face_fdart]
      exact hne.symm
    · change H.ρ.face (H.ρ.fdart dF 2) ≠ H.ρ.face d₀
      rw [H.ρ.face_fdart]
      exact hneF.symm
  · intro m
    fin_cases m
    · change H.ρ.faceLen (H.ρ.face (H.ρ.fdart dm 2)) = _
      rw [H.ρ.face_fdart, hlen]
      rfl
    · change H.ρ.faceLen (H.ρ.face (H.ρ.fdart dF 2)) = _
      rw [H.ρ.face_fdart, hlenF]
      rfl
  · intro m i
    fin_cases m
    · fin_cases i
      · exact H.ρ.fvert_fdart dm 2 0
      · change H.ρ.fvert (H.ρ.fdart dm 2) 1 = H.ρ.fvert d₀ 1
        exact (H.ρ.fvert_fdart dm 2 1).trans ((H.ρ.fvert_add_len dm 3 hlen 0).trans h0)
      · change H.ρ.fvert (H.ρ.fdart dm 2) 2 = H.ρ.fvert d₀ 0
        exact (H.ρ.fvert_fdart dm 2 2).trans ((H.ρ.fvert_add_len dm 3 hlen 1).trans h1)
    · fin_cases i
      · change H.ρ.fvert (H.ρ.fdart dF 2) 0 = H.ρ.fvert dm 2
        exact (H.ρ.fvert_fdart dF 2 0).trans hapex
      · change H.ρ.fvert (H.ρ.fdart dF 2) 1 = H.ρ.fvert dF 3
        exact H.ρ.fvert_fdart dF 2 1
      · change H.ρ.fvert (H.ρ.fdart dF 2) 2 = H.ρ.fvert dF 4
        exact H.ρ.fvert_fdart dF 2 2
      · change H.ρ.fvert (H.ρ.fdart dF 2) 3 = H.ρ.fvert dF 5
        exact H.ρ.fvert_fdart dF 2 3
      · change H.ρ.fvert (H.ρ.fdart dF 2) 4 = H.ρ.fvert d₀ 2
        exact (H.ρ.fvert_fdart dF 2 4).trans ((H.ρ.fvert_add_len dF 6 hlenF 0).trans g0)
      · change H.ρ.fvert (H.ρ.fdart dF 2) 5 = H.ρ.fvert d₀ 1
        exact (H.ρ.fvert_fdart dF 2 5).trans ((H.ρ.fvert_add_len dF 6 hlenF 1).trans g1)
  · ext g
    simp only [Cluster.faceSet, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨m, hm⟩
      fin_cases m
      · exact Or.inl (hm.symm.trans (H.ρ.face_fdart dm 2))
      · exact Or.inr (hm.symm.trans (H.ρ.face_fdart dF 2))
    · rintro (rfl | rfl)
      · refine ⟨⟨0, by decide⟩, ?_⟩
        change H.ρ.face (H.ρ.fdart dm 2) = H.ρ.face dm
        exact H.ρ.face_fdart dm 2
      · refine ⟨⟨1, by decide⟩, ?_⟩
        change H.ρ.face (H.ρ.fdart dF 2) = H.ρ.face dF
        exact H.ρ.face_fdart dF 2

/-- **The `(3,6)` cluster at a dart `d` of the face `f`.** -/
theorem r10f_cluster36_at (H : HK.HKData G) {f : H.ρ.Face} (d : G.Dart) (hd : H.ρ.face d = f)
    (h3 : H.ρ.faceLen (H.ρ.nbr d 0) = 3) (h6 : H.ρ.faceLen (H.ρ.nbr d 1) = 6) :
    ∃ c : Cluster H f, c.T = hk11 ∧ c.d₀ = d ∧ c.faceSet = {H.ρ.nbr d 0, H.ρ.nbr d 1} := by
  subst hd
  exact r10f_cluster36 H d h3 h6

end Erdos64.Planar.Top.R10F.Max17

end

#print axioms Erdos64.Planar.Top.R10F.Max17.r10f_cluster36
#print axioms Erdos64.Planar.Top.R10F.Max17.r10f_cluster36_at
