/-
Erdős Problem 64 for cubic planar graphs: two worked examples of clusters (Track H3I).
-/
module

public import Erdos64.Planar.HK.S3.Cluster

/-!
# Worked examples of clusters

* `exists_cluster_three`: a single 3-face adjacent to `f` across the first edge of `f` is a
  cluster of the type `(3)`.
* `exists_cluster_three_five`: a 3-face and a 5-face adjacent to `f` across the consecutive edges
  `0` and `1` of `f` form a cluster of the type `(3,5)`.

These are tests of the definitions of `Cluster.lean`. The clusters use the normalised data of
`TypeData.lean`: the chain face of the path edge `k` traverses `path[k+1] → path[k]`, so the path
runs forward along `f` from the dart `d₀`. The faces are carried by the darts `fdart dm 2`, with
`dm = (fdart d₀ 0).symm`, and `fdart dF 2`, with `dF = (fdart d₀ 1).symm`. These darts start at
the apex of the 3-face, which is the third vertex of both neighbour faces.
-/

@[expose] public section

namespace Erdos64.Planar

open SimpleGraph Finset

namespace RotationSystem

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  (ρ : RotationSystem G)

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
/-- The `i`-th vertex of the dart `fdart d k` is the `(i + k)`-th vertex of `d`. -/
theorem fvert_fdart (d : G.Dart) (k i : ℕ) : ρ.fvert (ρ.fdart d k) i = ρ.fvert d (i + k) := by
  unfold fvert fdart
  rw [Function.iterate_add_apply]

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
/-- The first vertex of the reverse of the `j`-th dart of `d₀` is the head of that dart. -/
theorem fvert_symm_zero (d₀ : G.Dart) (j : ℕ) :
    ρ.fvert (ρ.fdart d₀ j).symm 0 = ρ.fvert d₀ (j + 1) := by
  rw [← ρ.snd_fdart d₀ j]
  rfl

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
/-- The second vertex of the reverse of the `j`-th dart of `d₀` is the tail of that dart. -/
theorem fvert_symm_one (d₀ : G.Dart) (j : ℕ) :
    ρ.fvert (ρ.fdart d₀ j).symm 1 = ρ.fvert d₀ j := by
  have h1 : ρ.fdart (ρ.fdart d₀ j).symm 1 = ρ.facePerm (ρ.fdart (ρ.fdart d₀ j).symm 0) :=
    ρ.fdart_succ _ 0
  unfold fvert
  rw [h1, ρ.fdart_zero, ρ.fst_facePerm]
  rfl

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
/-- The third vertex of the reverse of the `j`-th dart of `d₀` is the head of the spoke at the
tail of the `j`-th dart (cubic graphs). -/
theorem fvert_symm_two (d₀ : G.Dart) (j : ℕ) :
    ρ.fvert (ρ.fdart d₀ j).symm 2 = (ρ.spoke d₀ j).snd := by
  have h2 : ρ.fdart (ρ.fdart d₀ j).symm 2 =
      ρ.facePerm (ρ.facePerm (ρ.fdart d₀ j).symm) := rfl
  unfold fvert
  rw [h2, ρ.fst_facePerm, ρ.facePerm_apply, Dart.symm_symm]
  rfl

/-- The vertices of a face lie on the face. -/
theorem fvert_mem_faceVerts_ex (d : G.Dart) (i : ℕ) : ρ.fvert d i ∈ ρ.faceVerts (ρ.face d) := by
  have h := ρ.fst_mem_faceVerts (ρ.fdart d i)
  rw [face_fdart] at h
  exact h

omit [DecidableEq V] in
/-- Periodicity: the vertices of a face repeat with the length of the face. -/
theorem fvert_add_len (d : G.Dart) (n : ℕ) (hn : ρ.faceLen (ρ.face d) = n) (j : ℕ) :
    ρ.fvert d (j + n) = ρ.fvert d j := by
  subst hn
  exact ρ.fvert_add_faceLen d j

end RotationSystem

end Erdos64.Planar

namespace Erdos64.Planar.HK.S3

open SimpleGraph Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Two vertices `fvert d i` and `fvert d j` of a face of length `n` are different when the
indices `i`, `j` are below `n` and different: a face visits each vertex at most once. -/
theorem ne_fvert {H : HKData G} (d : G.Dart) (n : Nat) (hn : H.ρ.faceLen (H.ρ.face d) = n)
    {i j : Nat} (hi : i < n) (hj : j < n) (hij : i ≠ j) : H.ρ.fvert d i ≠ H.ρ.fvert d j :=
  fun h => hij (H.ρ.fvert_injOn d (H.faceCycle _) (by rw [hn]; exact hi)
    (by rw [hn]; exact hj) h)

/-- A single 3-face adjacent to `f` across its first edge is a cluster of the type `(3)`. -/
theorem exists_cluster_three (H : HKData G) (d₀ : G.Dart)
    (h3 : H.ρ.faceLen (H.ρ.nbr d₀ 0) = 3) :
    ∃ c : Cluster H (H.ρ.face d₀), c.T = hk01 ∧ c.faceSet = {H.ρ.nbr d₀ 0} := by
  obtain ⟨dm, hdm⟩ : ∃ dm : G.Dart, dm = (H.ρ.fdart d₀ 0).symm := ⟨_, rfl⟩
  have hfm : H.ρ.nbr d₀ 0 = H.ρ.face dm := by rw [hdm]; rfl
  rw [hfm] at h3 ⊢
  have hlen : H.ρ.faceLen (H.ρ.face dm) = 3 := h3
  have h0 : H.ρ.fvert dm 0 = H.ρ.fvert d₀ 1 := by
    rw [hdm]; exact H.ρ.fvert_symm_zero d₀ 0
  have h1 : H.ρ.fvert dm 1 = H.ρ.fvert d₀ 0 := by
    rw [hdm]; exact H.ρ.fvert_symm_one d₀ 0
  have hne : H.ρ.face d₀ ≠ H.ρ.face dm := by
    have h := H.face_ne_face_symm (H.ρ.fdart d₀ 0)
    rw [H.ρ.face_fdart] at h
    rw [hdm]
    exact h
  have hf3 : 3 ≤ H.ρ.faceLen (H.ρ.face d₀) := H.three_le_faceLen _
  have hA : H.ρ.fvert d₀ 0 ≠ H.ρ.fvert d₀ 1 :=
    ne_fvert (H := H) d₀ _ rfl (by omega) (by omega) (by norm_num)
  have hz0 : H.ρ.fvert dm 2 ≠ H.ρ.fvert d₀ 0 := by
    rw [← h1]
    exact ne_fvert (H := H) dm 3 hlen (by norm_num) (by norm_num) (by norm_num)
  have hz1 : H.ρ.fvert dm 2 ≠ H.ρ.fvert d₀ 1 := by
    rw [← h0]
    exact ne_fvert (H := H) dm 3 hlen (by norm_num) (by norm_num) (by norm_num)
  refine ⟨{ T := hk01
            mem := by simp [orientedTypes, typeList]
            d₀ := d₀
            face_d₀ := rfl
            φ := ![H.ρ.fvert d₀ 0, H.ρ.fvert d₀ 1, H.ρ.fvert dm 2]
            inj := ?_
            path_eq := ?_
            dart := fun _ => H.ρ.fdart dm 2
            dart_face_ne := ?_
            dart_len := ?_
            dart_vert := ?_ }, rfl, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;>
      first
      | rfl
      | exact absurd hij hA
      | exact absurd hij hA.symm
      | exact absurd hij hz0
      | exact absurd hij hz0.symm
      | exact absurd hij hz1
      | exact absurd hij hz1.symm
  · intro i
    fin_cases i <;> rfl
  · intro m
    rw [H.ρ.face_fdart]
    exact hne.symm
  · intro m
    rw [H.ρ.face_fdart, hlen]
    fin_cases m
    rfl
  · intro m i
    fin_cases m
    fin_cases i
    · exact H.ρ.fvert_fdart dm 2 0
    · change H.ρ.fvert (H.ρ.fdart dm 2) 1 = H.ρ.fvert d₀ 1
      rw [H.ρ.fvert_fdart]
      exact (H.ρ.fvert_add_len dm 3 hlen 0).trans h0
    · change H.ρ.fvert (H.ρ.fdart dm 2) 2 = H.ρ.fvert d₀ 0
      rw [H.ρ.fvert_fdart]
      exact (H.ρ.fvert_add_len dm 3 hlen 1).trans h1
  · change Finset.univ.image (fun _ : Fin hk01.faces.length => H.ρ.face (H.ρ.fdart dm 2)) =
      {H.ρ.face dm}
    rw [Finset.image_const ⟨⟨0, by decide⟩, Finset.mem_univ _⟩, H.ρ.face_fdart]

omit [Fintype V] [DecidableEq V] in
/-- A vertex outside a finite set `S` is different from every vertex of `S`. -/
theorem ne_of_not_mem {x y : V} {S : Finset V} (hx : x ∉ S) (hy : y ∈ S) : x ≠ y :=
  fun h => hx (h ▸ hy)

/-- A 3-face and a 5-face adjacent to `f` across its consecutive edges `0` and `1` form a cluster
of the type `(3,5)`. -/
theorem exists_cluster_three_five (H : HKData G) (d₀ : G.Dart)
    (h3 : H.ρ.faceLen (H.ρ.nbr d₀ 0) = 3) (h5 : H.ρ.faceLen (H.ρ.nbr d₀ 1) = 5) :
    ∃ c : Cluster H (H.ρ.face d₀), c.T = hk02 ∧
      c.faceSet = {H.ρ.nbr d₀ 0, H.ρ.nbr d₀ 1} := by
  obtain ⟨dm, hdm⟩ : ∃ dm : G.Dart, dm = (H.ρ.fdart d₀ 0).symm := ⟨_, rfl⟩
  obtain ⟨dF, hdF⟩ : ∃ dF : G.Dart, dF = (H.ρ.fdart d₀ 1).symm := ⟨_, rfl⟩
  have hfm : H.ρ.nbr d₀ 0 = H.ρ.face dm := by rw [hdm]; rfl
  have hfF : H.ρ.nbr d₀ 1 = H.ρ.face dF := by rw [hdF]; rfl
  rw [hfm] at h3 ⊢
  rw [hfF] at h5 ⊢
  have hlen : H.ρ.faceLen (H.ρ.face dm) = 3 := h3
  have hlenF : H.ρ.faceLen (H.ρ.face dF) = 5 := h5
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
    ne_fvert (H := H) d₀ _ rfl (by omega) (by omega) (by norm_num)
  have hA02 : H.ρ.fvert d₀ 0 ≠ H.ρ.fvert d₀ 2 :=
    ne_fvert (H := H) d₀ _ rfl (by omega) (by omega) (by norm_num)
  have hA12 : H.ρ.fvert d₀ 1 ≠ H.ρ.fvert d₀ 2 :=
    ne_fvert (H := H) d₀ _ rfl (by omega) (by omega) (by norm_num)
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
  -- the apex: the third vertex of the 5-face is the third vertex of the 3-face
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
        (ne_fvert (H := H) dm 3 hlen (by norm_num) (by norm_num) (by norm_num))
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
  -- the labels of the six vertices are pairwise distinct
  have hz_notf : H.ρ.fvert dm 2 ∉ H.ρ.faceVerts (H.ρ.face d₀) := by
    intro hz
    rcases hcv0 _ hz (H.ρ.fvert_mem_faceVerts_ex dm 2) with h | h
    · exact ne_fvert (H := H) dm 3 hlen (by norm_num) (by norm_num) (by norm_num)
        (h.trans h1.symm)
    · exact ne_fvert (H := H) dm 3 hlen (by norm_num) (by norm_num) (by norm_num)
        (h.trans h0.symm)
  have hb3_notf : H.ρ.fvert dF 3 ∉ H.ρ.faceVerts (H.ρ.face d₀) := by
    intro hb
    rcases hcv1 _ hb (H.ρ.fvert_mem_faceVerts_ex dF 3) with h | h
    · exact ne_fvert (H := H) dF 5 hlenF (by norm_num) (by norm_num) (by norm_num)
        (h.trans g1.symm)
    · exact ne_fvert (H := H) dF 5 hlenF (by norm_num) (by norm_num) (by norm_num)
        (h.trans g0.symm)
  have hb4_notf : H.ρ.fvert dF 4 ∉ H.ρ.faceVerts (H.ρ.face d₀) := by
    intro hb
    rcases hcv1 _ hb (H.ρ.fvert_mem_faceVerts_ex dF 4) with h | h
    · exact ne_fvert (H := H) dF 5 hlenF (by norm_num) (by norm_num) (by norm_num)
        (h.trans g1.symm)
    · exact ne_fvert (H := H) dF 5 hlenF (by norm_num) (by norm_num) (by norm_num)
        (h.trans g0.symm)
  have ez0 : H.ρ.fvert dm 2 ≠ H.ρ.fvert d₀ 0 :=
    ne_of_not_mem hz_notf (H.ρ.fvert_mem_faceVerts_ex d₀ 0)
  have ez1 : H.ρ.fvert dm 2 ≠ H.ρ.fvert d₀ 1 :=
    ne_of_not_mem hz_notf (H.ρ.fvert_mem_faceVerts_ex d₀ 1)
  have ez2 : H.ρ.fvert dm 2 ≠ H.ρ.fvert d₀ 2 :=
    ne_of_not_mem hz_notf (H.ρ.fvert_mem_faceVerts_ex d₀ 2)
  have eb30 : H.ρ.fvert dF 3 ≠ H.ρ.fvert d₀ 0 :=
    ne_of_not_mem hb3_notf (H.ρ.fvert_mem_faceVerts_ex d₀ 0)
  have eb31 : H.ρ.fvert dF 3 ≠ H.ρ.fvert d₀ 1 :=
    ne_of_not_mem hb3_notf (H.ρ.fvert_mem_faceVerts_ex d₀ 1)
  have eb32 : H.ρ.fvert dF 3 ≠ H.ρ.fvert d₀ 2 :=
    ne_of_not_mem hb3_notf (H.ρ.fvert_mem_faceVerts_ex d₀ 2)
  have eb40 : H.ρ.fvert dF 4 ≠ H.ρ.fvert d₀ 0 :=
    ne_of_not_mem hb4_notf (H.ρ.fvert_mem_faceVerts_ex d₀ 0)
  have eb41 : H.ρ.fvert dF 4 ≠ H.ρ.fvert d₀ 1 :=
    ne_of_not_mem hb4_notf (H.ρ.fvert_mem_faceVerts_ex d₀ 1)
  have eb42 : H.ρ.fvert dF 4 ≠ H.ρ.fvert d₀ 2 :=
    ne_of_not_mem hb4_notf (H.ρ.fvert_mem_faceVerts_ex d₀ 2)
  have ezb3 : H.ρ.fvert dm 2 ≠ H.ρ.fvert dF 3 := fun h =>
    ne_fvert (H := H) dF 5 hlenF (by norm_num) (by norm_num) (by norm_num) (hapex.trans h)
  have ezb4 : H.ρ.fvert dm 2 ≠ H.ρ.fvert dF 4 := fun h =>
    ne_fvert (H := H) dF 5 hlenF (by norm_num) (by norm_num) (by norm_num) (hapex.trans h)
  have eb43 : H.ρ.fvert dF 4 ≠ H.ρ.fvert dF 3 :=
    ne_fvert (H := H) dF 5 hlenF (by norm_num) (by norm_num) (by norm_num)
  refine ⟨{ T := hk02
            mem := by simp [orientedTypes, typeList]
            d₀ := d₀
            face_d₀ := rfl
            φ := ![H.ρ.fvert d₀ 0, H.ρ.fvert d₀ 1, H.ρ.fvert d₀ 2, H.ρ.fvert dm 2,
              H.ρ.fvert dF 4, H.ρ.fvert dF 3]
            inj := ?_
            path_eq := ?_
            dart := ![H.ρ.fdart dm 2, H.ρ.fdart dF 2]
            dart_face_ne := ?_
            dart_len := ?_
            dart_vert := ?_ }, rfl, ?_⟩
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
      | exact absurd hij ezb3
      | exact absurd hij ezb3.symm
      | exact absurd hij ezb4
      | exact absurd hij ezb4.symm
      | exact absurd hij eb43
      | exact absurd hij eb43.symm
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
      · change H.ρ.fvert (H.ρ.fdart dF 2) 3 = H.ρ.fvert d₀ 2
        exact (H.ρ.fvert_fdart dF 2 3).trans ((H.ρ.fvert_add_len dF 5 hlenF 0).trans g0)
      · change H.ρ.fvert (H.ρ.fdart dF 2) 4 = H.ρ.fvert d₀ 1
        exact (H.ρ.fvert_fdart dF 2 4).trans ((H.ρ.fvert_add_len dF 5 hlenF 1).trans g1)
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

end Erdos64.Planar.HK.S3
