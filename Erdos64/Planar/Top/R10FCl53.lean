/-
Erdős Problem 64 for cubic planar graphs: the cluster of type `hk02.mirror` (`(3,5)` read backward along `f`) on a
5-face and a 3-face across two consecutive edges of `f`, with its start dart (agent R10F, 2026-12-10). The mirror of
`HK.S3.exists_cluster_three_five` (`HK/S3/ClusterExample.lean`): labels of `hk02.mirror`: `F0 = [0,1,3]` (the 3-face),
`F1 = [1,2,4,5,3]` (the 5-face), path `2,1,0`.
-/
module

public import Erdos64.Planar.HK.S3.ClusterExample

@[expose] public section

namespace Erdos64.Planar.Top.R10F.Max17

open SimpleGraph Finset Erdos64.Planar Erdos64.Planar.HK Erdos64.Planar.HK.S3

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **The `(5,3)` cluster at `d₀`**: a 5-face across the edge `0` and a 3-face across the edge `1` of `f` form a cluster
of type `hk02.mirror` with start dart `d₀`. -/
theorem r10f_cluster53 (H : HK.HKData G) (d₀ : G.Dart)
    (h5 : H.ρ.faceLen (H.ρ.nbr d₀ 0) = 5) (h3 : H.ρ.faceLen (H.ρ.nbr d₀ 1) = 3) :
    ∃ c : Cluster H (H.ρ.face d₀), c.T = hk02.mirror ∧ c.d₀ = d₀ ∧
      c.faceSet = {H.ρ.nbr d₀ 0, H.ρ.nbr d₀ 1} := by
  obtain ⟨dM, hdM⟩ : ∃ dM : G.Dart, dM = (H.ρ.fdart d₀ 0).symm := ⟨_, rfl⟩
  obtain ⟨dT, hdT⟩ : ∃ dT : G.Dart, dT = (H.ρ.fdart d₀ 1).symm := ⟨_, rfl⟩
  have hfM : H.ρ.nbr d₀ 0 = H.ρ.face dM := by rw [hdM]; rfl
  have hfT : H.ρ.nbr d₀ 1 = H.ρ.face dT := by rw [hdT]; rfl
  rw [hfM] at h5 ⊢
  rw [hfT] at h3 ⊢
  have hlenM : H.ρ.faceLen (H.ρ.face dM) = 5 := h5
  have hlenT : H.ρ.faceLen (H.ρ.face dT) = 3 := h3
  have m0 : H.ρ.fvert dM 0 = H.ρ.fvert d₀ 1 := by
    rw [hdM]; exact H.ρ.fvert_symm_zero d₀ 0
  have m1 : H.ρ.fvert dM 1 = H.ρ.fvert d₀ 0 := by
    rw [hdM]; exact H.ρ.fvert_symm_one d₀ 0
  have t0 : H.ρ.fvert dT 0 = H.ρ.fvert d₀ 2 := by
    rw [hdT]; exact H.ρ.fvert_symm_zero d₀ 1
  have t1 : H.ρ.fvert dT 1 = H.ρ.fvert d₀ 1 := by
    rw [hdT]; exact H.ρ.fvert_symm_one d₀ 1
  have hf3 : 3 ≤ H.ρ.faceLen (H.ρ.face d₀) := H.three_le_faceLen _
  have hA01 : H.ρ.fvert d₀ 0 ≠ H.ρ.fvert d₀ 1 :=
    HK.S3.ne_fvert (H := H) d₀ _ rfl (by omega) (by omega) (by norm_num)
  have hA02 : H.ρ.fvert d₀ 0 ≠ H.ρ.fvert d₀ 2 :=
    HK.S3.ne_fvert (H := H) d₀ _ rfl (by omega) (by omega) (by norm_num)
  have hA12 : H.ρ.fvert d₀ 1 ≠ H.ρ.fvert d₀ 2 :=
    HK.S3.ne_fvert (H := H) d₀ _ rfl (by omega) (by omega) (by norm_num)
  have hneM : H.ρ.face d₀ ≠ H.ρ.face dM := by
    have h := H.face_ne_face_symm (H.ρ.fdart d₀ 0)
    rw [H.ρ.face_fdart] at h
    rw [hdM]
    exact h
  have hneT : H.ρ.face d₀ ≠ H.ρ.face dT := by
    have h := H.face_ne_face_symm (H.ρ.fdart d₀ 1)
    rw [H.ρ.face_fdart] at h
    rw [hdT]
    exact h
  -- the apex: the last vertex of the 5-face is the third vertex of the 3-face
  have hapex : H.ρ.fvert dM 4 = H.ρ.fvert dT 2 := by
    have e2 : H.ρ.fvert dT 2 = (H.ρ.spoke d₀ 1).snd := by
      rw [hdT]; exact H.ρ.fvert_symm_two d₀ 1
    have hface_e : H.ρ.face (H.ρ.spoke d₀ 1).symm = H.ρ.face dM := by
      rw [hdM]; exact H.ρ.face_spoke_succ_symm d₀ H.cubic 0
    obtain ⟨j, hj, hje⟩ := H.ρ.exists_fdart_eq dM hface_e
    rw [hlenM] at hj
    have hsnd : H.ρ.fvert dM (j + 1) = H.ρ.fvert d₀ 1 := by
      have h : (H.ρ.fdart dM j).snd = (H.ρ.spoke d₀ 1).symm.snd :=
        congrArg (fun e : G.Dart => e.snd) hje
      rw [H.ρ.snd_fdart] at h
      rw [h, ← H.ρ.fst_spoke d₀ 1]
      rfl
    have hfst : H.ρ.fvert dM j = (H.ρ.spoke d₀ 1).snd :=
      congrArg (fun e : G.Dart => e.fst) hje
    interval_cases j
    · exact absurd (hsnd.trans m0.symm)
        (HK.S3.ne_fvert (H := H) dM 5 hlenM (by norm_num) (by norm_num) (by norm_num))
    · exact absurd (hsnd.trans m0.symm)
        (HK.S3.ne_fvert (H := H) dM 5 hlenM (by norm_num) (by norm_num) (by norm_num))
    · exact absurd (hsnd.trans m0.symm)
        (HK.S3.ne_fvert (H := H) dM 5 hlenM (by norm_num) (by norm_num) (by norm_num))
    · exact absurd (hsnd.trans m0.symm)
        (HK.S3.ne_fvert (H := H) dM 5 hlenM (by norm_num) (by norm_num) (by norm_num))
    · rw [e2]
      exact hfst
  -- the two neighbour faces: the vertices of a neighbour face on `f` are the ends of its edge
  have hcv0 : ∀ x, x ∈ H.ρ.faceVerts (H.ρ.face d₀) → x ∈ H.ρ.faceVerts (H.ρ.face dM) →
      x = H.ρ.fvert d₀ 0 ∨ x = H.ρ.fvert d₀ 1 := by
    intro x hx hx'
    have hn : H.ρ.face (H.ρ.fdart d₀ 0) ∉ H.exc ∨ H.ρ.face (H.ρ.fdart d₀ 0).symm ∉ H.exc := by
      right
      rw [← hdM]
      exact H.normal_of_faceLen_le (by rw [hlenM]; norm_num)
    have hx1 : x ∈ H.ρ.faceVerts (H.ρ.face (H.ρ.fdart d₀ 0)) := by
      rw [H.ρ.face_fdart]; exact hx
    have hx2 : x ∈ H.ρ.faceVerts (H.ρ.face (H.ρ.fdart d₀ 0).symm) := by
      rw [← hdM]; exact hx'
    rcases H.common_vertex_two_faces (H.ρ.fdart d₀ 0) hn hx1 hx2 with h | h
    · exact Or.inl h
    · exact Or.inr (by rw [h]; exact H.ρ.snd_fdart d₀ 0)
  have hcv1 : ∀ x, x ∈ H.ρ.faceVerts (H.ρ.face d₀) → x ∈ H.ρ.faceVerts (H.ρ.face dT) →
      x = H.ρ.fvert d₀ 1 ∨ x = H.ρ.fvert d₀ 2 := by
    intro x hx hx'
    have hn : H.ρ.face (H.ρ.fdart d₀ 1) ∉ H.exc ∨ H.ρ.face (H.ρ.fdart d₀ 1).symm ∉ H.exc := by
      right
      rw [← hdT]
      exact H.normal_of_faceLen_le (by rw [hlenT]; norm_num)
    have hx1 : x ∈ H.ρ.faceVerts (H.ρ.face (H.ρ.fdart d₀ 1)) := by
      rw [H.ρ.face_fdart]; exact hx
    have hx2 : x ∈ H.ρ.faceVerts (H.ρ.face (H.ρ.fdart d₀ 1).symm) := by
      rw [← hdT]; exact hx'
    rcases H.common_vertex_two_faces (H.ρ.fdart d₀ 1) hn hx1 hx2 with h | h
    · exact Or.inl h
    · exact Or.inr (by rw [h]; exact H.ρ.snd_fdart d₀ 1)
  -- the new vertices are off `f`
  have hz_notf : H.ρ.fvert dT 2 ∉ H.ρ.faceVerts (H.ρ.face d₀) := by
    intro hz
    rcases hcv1 _ hz (H.ρ.fvert_mem_faceVerts_ex dT 2) with h | h
    · exact HK.S3.ne_fvert (H := H) dT 3 hlenT (by norm_num) (by norm_num) (by norm_num) (h.trans t1.symm)
    · exact HK.S3.ne_fvert (H := H) dT 3 hlenT (by norm_num) (by norm_num) (by norm_num) (h.trans t0.symm)
  have hb2_notf : H.ρ.fvert dM 2 ∉ H.ρ.faceVerts (H.ρ.face d₀) := by
    intro hb
    rcases hcv0 _ hb (H.ρ.fvert_mem_faceVerts_ex dM 2) with h | h
    · exact HK.S3.ne_fvert (H := H) dM 5 hlenM (by norm_num) (by norm_num) (by norm_num) (h.trans m1.symm)
    · exact HK.S3.ne_fvert (H := H) dM 5 hlenM (by norm_num) (by norm_num) (by norm_num) (h.trans m0.symm)
  have hb3_notf : H.ρ.fvert dM 3 ∉ H.ρ.faceVerts (H.ρ.face d₀) := by
    intro hb
    rcases hcv0 _ hb (H.ρ.fvert_mem_faceVerts_ex dM 3) with h | h
    · exact HK.S3.ne_fvert (H := H) dM 5 hlenM (by norm_num) (by norm_num) (by norm_num) (h.trans m1.symm)
    · exact HK.S3.ne_fvert (H := H) dM 5 hlenM (by norm_num) (by norm_num) (by norm_num) (h.trans m0.symm)
  have ez0 : H.ρ.fvert dT 2 ≠ H.ρ.fvert d₀ 0 :=
    HK.S3.ne_of_not_mem hz_notf (H.ρ.fvert_mem_faceVerts_ex d₀ 0)
  have ez1 : H.ρ.fvert dT 2 ≠ H.ρ.fvert d₀ 1 :=
    HK.S3.ne_of_not_mem hz_notf (H.ρ.fvert_mem_faceVerts_ex d₀ 1)
  have ez2 : H.ρ.fvert dT 2 ≠ H.ρ.fvert d₀ 2 :=
    HK.S3.ne_of_not_mem hz_notf (H.ρ.fvert_mem_faceVerts_ex d₀ 2)
  have eb20 : H.ρ.fvert dM 2 ≠ H.ρ.fvert d₀ 0 :=
    HK.S3.ne_of_not_mem hb2_notf (H.ρ.fvert_mem_faceVerts_ex d₀ 0)
  have eb21 : H.ρ.fvert dM 2 ≠ H.ρ.fvert d₀ 1 :=
    HK.S3.ne_of_not_mem hb2_notf (H.ρ.fvert_mem_faceVerts_ex d₀ 1)
  have eb22 : H.ρ.fvert dM 2 ≠ H.ρ.fvert d₀ 2 :=
    HK.S3.ne_of_not_mem hb2_notf (H.ρ.fvert_mem_faceVerts_ex d₀ 2)
  have eb30 : H.ρ.fvert dM 3 ≠ H.ρ.fvert d₀ 0 :=
    HK.S3.ne_of_not_mem hb3_notf (H.ρ.fvert_mem_faceVerts_ex d₀ 0)
  have eb31 : H.ρ.fvert dM 3 ≠ H.ρ.fvert d₀ 1 :=
    HK.S3.ne_of_not_mem hb3_notf (H.ρ.fvert_mem_faceVerts_ex d₀ 1)
  have eb32 : H.ρ.fvert dM 3 ≠ H.ρ.fvert d₀ 2 :=
    HK.S3.ne_of_not_mem hb3_notf (H.ρ.fvert_mem_faceVerts_ex d₀ 2)
  have ezb2 : H.ρ.fvert dT 2 ≠ H.ρ.fvert dM 2 := fun h =>
    HK.S3.ne_fvert (H := H) dM 5 hlenM (by norm_num) (by norm_num) (by norm_num) (hapex.trans h)
  have ezb3 : H.ρ.fvert dT 2 ≠ H.ρ.fvert dM 3 := fun h =>
    HK.S3.ne_fvert (H := H) dM 5 hlenM (by norm_num) (by norm_num) (by norm_num) (hapex.trans h)
  have eb23 : H.ρ.fvert dM 2 ≠ H.ρ.fvert dM 3 :=
    HK.S3.ne_fvert (H := H) dM 5 hlenM (by norm_num) (by norm_num) (by norm_num)
  refine ⟨{ T := hk02.mirror
            mem := List.mem_append_right _ (List.mem_map_of_mem (by simp [typeList]))
            d₀ := d₀
            face_d₀ := rfl
            φ := ![H.ρ.fvert d₀ 2, H.ρ.fvert d₀ 1, H.ρ.fvert d₀ 0, H.ρ.fvert dT 2,
              H.ρ.fvert dM 2, H.ρ.fvert dM 3]
            inj := ?_
            path_eq := ?_
            dart := ![dT, dM]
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
      | exact absurd hij eb20
      | exact absurd hij eb20.symm
      | exact absurd hij eb21
      | exact absurd hij eb21.symm
      | exact absurd hij eb22
      | exact absurd hij eb22.symm
      | exact absurd hij eb30
      | exact absurd hij eb30.symm
      | exact absurd hij eb31
      | exact absurd hij eb31.symm
      | exact absurd hij eb32
      | exact absurd hij eb32.symm
      | exact absurd hij ezb2
      | exact absurd hij ezb2.symm
      | exact absurd hij ezb3
      | exact absurd hij ezb3.symm
      | exact absurd hij eb23
      | exact absurd hij eb23.symm
  · intro i
    fin_cases i <;> rfl
  · intro m
    fin_cases m
    · exact hneT.symm
    · exact hneM.symm
  · intro m
    fin_cases m
    · exact hlenT
    · exact hlenM
  · intro m i
    fin_cases m
    · fin_cases i
      · exact t0
      · exact t1
      · rfl
    · fin_cases i
      · exact m0
      · exact m1
      · rfl
      · rfl
      · exact hapex
  · ext g
    simp only [Cluster.faceSet, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨m, hm⟩
      fin_cases m
      · exact Or.inr hm.symm
      · exact Or.inl hm.symm
    · rintro (rfl | rfl)
      · exact ⟨⟨1, by decide⟩, rfl⟩
      · exact ⟨⟨0, by decide⟩, rfl⟩

/-- **The `(5,3)` cluster at a dart `d` of the face `f`.** -/
theorem r10f_cluster53_at (H : HK.HKData G) {f : H.ρ.Face} (d : G.Dart) (hd : H.ρ.face d = f)
    (h5 : H.ρ.faceLen (H.ρ.nbr d 0) = 5) (h3 : H.ρ.faceLen (H.ρ.nbr d 1) = 3) :
    ∃ c : Cluster H f, c.T = hk02.mirror ∧ c.d₀ = d ∧ c.faceSet = {H.ρ.nbr d 0, H.ρ.nbr d 1} := by
  subst hd
  exact r10f_cluster53 H d h5 h3

end Erdos64.Planar.Top.R10F.Max17

end

#print axioms Erdos64.Planar.Top.R10F.Max17.r10f_cluster53
#print axioms Erdos64.Planar.Top.R10F.Max17.r10f_cluster53_at
