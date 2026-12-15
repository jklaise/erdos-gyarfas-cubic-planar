/-
Erdős Problem 64 for cubic planar graphs: Table 5.4 for key 2 in class form at a face of general length, by the
inclusion-maximality of the clusters of Pi_f (agent T54M, 2026-12-03).
-/
module

public import Erdos64.Planar.Top.T54MAppend
public import Erdos64.Planar.Top.T54MGen

/-!
# Key 2 `(3,5)`: `chf ≤ 8/3` with a 9-flank, `≤ 7/3` otherwise

Let `c ∈ Π_f` have key 2: a 3-face `T` and a 5-face `F` across two consecutive edges of `f`.
* `k2f_rival`, `k2t_rival`: a 3-face `g ≠ T` adjacent to `F` is the end face on the `F` side. Every other edge of `F`
  has an end on `T` (then `g = T`, two 3-faces with a common vertex), or is the edge of `f`, or is the top edge of
  `F`; a 3-face on the top edge would make `{T, F, g}` a cluster of type `(3,5^3)` (key 21) that contains `c`
  (`piF_append_false`), against the maximality of `Π_f`.
* With the window `X ≠ 3` at that end (link attribution with the pairs), `F` has no 3-face other than `T`: Rule
  4(b) and Rule 5(b) are off for `T`; it sends `1/2` (Rule 4(a)) to `f` if its other neighbour has length at least
  `10`, `5/6` if it is a 9-face (Rule 5(a)).
* `k2f_chf`, `k2t_chf`: `chf H c ≤ 8/3` if the face beyond the 3-face end is a 9-face, else `≤ 7/3`, for
  `11 ≤ |f| ≤ 128`, with no hypothesis besides `c ∈ Π_f` (the pairs of `cnsSetB` are PROVED at every length).
-/

@[expose] public section

namespace Erdos64.Planar.Top.T54M

open SimpleGraph Finset HK.S5 HK.S3 Top.Brg L72

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-! ### The extension `(3,5) ⊂ (3,5^3)` (closed facts) -/

theorem k2x_n : hk21.n ≤ hk02.n + 1 := by decide +kernel
theorem k2x_n' : hk02.n ≤ hk21.n := by decide +kernel
theorem k2x_pl : hk21.path.length = hk02.path.length := by decide +kernel
theorem k2x_path : ∀ i < hk02.path.length, pathLab hk21 i = pathLab hk02 i := by decide +kernel
theorem k2x_fl : hk21.faces.length = hk02.faces.length + 1 := by decide +kernel
theorem k2x_flen : ∀ m < hk02.faces.length, faceLenOf hk21 m = faceLenOf hk02 m := by decide +kernel
theorem k2x_lab : ∀ m < hk02.faces.length, ∀ i < faceLenOf hk02 m, labOf hk21 m i = labOf hk02 m i := by
  decide +kernel

theorem k2y_n : hk21.mirror.n ≤ hk02.mirror.n + 1 := by decide +kernel
theorem k2y_n' : hk02.mirror.n ≤ hk21.mirror.n := by decide +kernel
theorem k2y_pl : hk21.mirror.path.length = hk02.mirror.path.length := by decide +kernel
theorem k2y_path : ∀ i < hk02.mirror.path.length, pathLab hk21.mirror i = pathLab hk02.mirror i := by
  decide +kernel
theorem k2y_fl : hk21.mirror.faces.length = hk02.mirror.faces.length + 1 := by decide +kernel
theorem k2y_flen : ∀ m < hk02.mirror.faces.length, faceLenOf hk21.mirror m = faceLenOf hk02.mirror m := by
  decide +kernel
theorem k2y_lab : ∀ m < hk02.mirror.faces.length, ∀ i < faceLenOf hk02.mirror m,
    labOf hk21.mirror m i = labOf hk02.mirror m i := by
  decide +kernel

/-! ### The only possible second 3-face next to the 5-face -/

/-- **Key 2, plain orientation `(3,5)`.** A 3-face `g ≠ T` adjacent to `F` is the face after the path. -/
theorem k2f_rival (H : HK.HKData G) {f : H.ρ.Face} (c : Cluster H f) (hc : c ∈ PiF H f)
    (hT : c.T = Tree.tdxKeyT 2 false) (h11 : 11 ≤ H.ρ.faceLen f) (h128 : H.ρ.faceLen f ≤ 128)
    (g : H.ρ.Face) (hg : H.ρ.faceLen g = 3) (hgT : g ≠ H.ρ.nbr c.d₀ 0)
    (hadj : H.FaceAdj (H.ρ.nbr c.d₀ 1) g) : g = H.ρ.nbr c.d₀ 2 := by
  obtain ⟨T, mem, d₀, face_d₀, φ, inj, path_eq, dart, dart_face_ne, dart_len, dart_vert⟩ := c
  change T = Tree.tdxKeyT 2 false at hT
  rw [show Tree.tdxKeyT 2 false = hk02 from rfl] at hT
  subst hT
  change H.FaceAdj (H.ρ.nbr d₀ 1) g at hadj
  change g ≠ H.ρ.nbr d₀ 0 at hgT
  change g = H.ρ.nbr d₀ 2
  have p1 : φ ⟨1, by decide⟩ = H.ρ.fvert d₀ 1 := path_eq ⟨1, by decide⟩
  have p2 : φ ⟨2, by decide⟩ = H.ρ.fvert d₀ 2 := path_eq ⟨2, by decide⟩
  have lT : H.ρ.faceLen (H.ρ.face (dart ⟨0, by decide⟩)) = 3 := dart_len ⟨0, by decide⟩
  have lF : H.ρ.faceLen (H.ρ.face (dart ⟨1, by decide⟩)) = 5 := dart_len ⟨1, by decide⟩
  have t0 : H.ρ.fvert (dart ⟨0, by decide⟩) 0 = φ ⟨3, by decide⟩ := dart_vert ⟨0, by decide⟩ ⟨0, by decide⟩
  have t1 : H.ρ.fvert (dart ⟨0, by decide⟩) 1 = φ ⟨1, by decide⟩ := dart_vert ⟨0, by decide⟩ ⟨1, by decide⟩
  have t2 : H.ρ.fvert (dart ⟨0, by decide⟩) 2 = φ ⟨0, by decide⟩ := dart_vert ⟨0, by decide⟩ ⟨2, by decide⟩
  have q0 : H.ρ.fvert (dart ⟨1, by decide⟩) 0 = φ ⟨3, by decide⟩ := dart_vert ⟨1, by decide⟩ ⟨0, by decide⟩
  have q1 : H.ρ.fvert (dart ⟨1, by decide⟩) 1 = φ ⟨5, by decide⟩ := dart_vert ⟨1, by decide⟩ ⟨1, by decide⟩
  have q2 : H.ρ.fvert (dart ⟨1, by decide⟩) 2 = φ ⟨4, by decide⟩ := dart_vert ⟨1, by decide⟩ ⟨2, by decide⟩
  have q3 : H.ρ.fvert (dart ⟨1, by decide⟩) 3 = φ ⟨2, by decide⟩ := dart_vert ⟨1, by decide⟩ ⟨3, by decide⟩
  have q4 : H.ρ.fvert (dart ⟨1, by decide⟩) 4 = φ ⟨1, by decide⟩ := dart_vert ⟨1, by decide⟩ ⟨4, by decide⟩
  have eT : H.ρ.face (dart ⟨0, by decide⟩) = H.ρ.nbr d₀ 0 :=
    S12.row_face_nbr ⟨hk02, mem, d₀, face_d₀, φ, inj, path_eq, dart, dart_face_ne, dart_len, dart_vert⟩
      (⟨0, by decide⟩ : Fin hk02.faces.length) (⟨1, by decide⟩ : Fin (hk02.faces.get ⟨0, by decide⟩).length)
      (⟨2, by decide⟩ : Fin (hk02.faces.get ⟨0, by decide⟩).length) rfl
      (⟨0, by decide⟩ : Fin hk02.path.length) (⟨1, by decide⟩ : Fin hk02.path.length) rfl rfl rfl
  have eF : H.ρ.face (dart ⟨1, by decide⟩) = H.ρ.nbr d₀ 1 :=
    S12.row_face_nbr ⟨hk02, mem, d₀, face_d₀, φ, inj, path_eq, dart, dart_face_ne, dart_len, dart_vert⟩
      (⟨1, by decide⟩ : Fin hk02.faces.length) (⟨3, by decide⟩ : Fin (hk02.faces.get ⟨1, by decide⟩).length)
      (⟨4, by decide⟩ : Fin (hk02.faces.get ⟨1, by decide⟩).length) rfl
      (⟨1, by decide⟩ : Fin hk02.path.length) (⟨2, by decide⟩ : Fin hk02.path.length) rfl rfl rfl
  -- a 3-face with a vertex of `T` is `T`
  have triT : ∀ u, u ∈ H.ρ.faceVerts g → u ∈ H.ρ.faceVerts (H.ρ.face (dart ⟨0, by decide⟩)) → False := by
    intro u hu hu'
    exact hgT ((S12.tri_eq_of_common H g _ hg lT u hu hu').trans eT)
  have m1T : φ ⟨1, by decide⟩ ∈ H.ρ.faceVerts (H.ρ.face (dart ⟨0, by decide⟩)) := by
    rw [← t1]; exact H.ρ.fvert_mem_faceVerts_ex _ 1
  have m3T : φ ⟨3, by decide⟩ ∈ H.ρ.faceVerts (H.ρ.face (dart ⟨0, by decide⟩)) := by
    rw [← t0]; exact H.ρ.fvert_mem_faceVerts_ex _ 0
  have m0T : φ ⟨0, by decide⟩ ∈ H.ρ.faceVerts (H.ρ.face (dart ⟨0, by decide⟩)) := by
    rw [← t2]; exact H.ρ.fvert_mem_faceVerts_ex _ 2
  -- the edge of `F` shared with `g`
  rw [← eF] at hadj
  obtain ⟨e, he1, he2⟩ := hadj
  obtain ⟨j, hj, rfl⟩ := (H.ρ.mem_faceEdges_iff_exists (dart ⟨1, by decide⟩) e).1 he1
  rw [lF] at hj
  have hgj : g = H.ρ.nbr (dart ⟨1, by decide⟩) j := by
    rcases (H.ρ.mem_faceEdges_iff (H.ρ.fdart (dart ⟨1, by decide⟩) j) g).1 he2 with h | h
    · exfalso
      rw [H.ρ.face_fdart] at h
      rw [h, lF] at hg
      norm_num at hg
    · exact h
  interval_cases j
  · -- the edge from the apex of `T`
    exfalso
    refine triT (φ ⟨3, by decide⟩) ?_ m3T
    rw [hgj, ← q0]
    exact S12.fvert_mem_nbr H _ 0
  · -- the top edge of `F`: a 3-face there gives a cluster of type `(3,5^3)` containing `c`
    exfalso
    have hcap : H.ρ.faceLen (H.ρ.face (H.ρ.fdart (dart ⟨1, by decide⟩) 1).symm) = 3 := by
      rw [← hg, hgj]; rfl
    have s0 : H.ρ.fvert (H.ρ.fdart (dart ⟨1, by decide⟩) 1).symm 0 = φ ⟨4, by decide⟩ := by
      rw [H.ρ.fvert_symm_zero, q2]
    have s1 : H.ρ.fvert (H.ρ.fdart (dart ⟨1, by decide⟩) 1).symm 1 = φ ⟨5, by decide⟩ := by
      rw [H.ρ.fvert_symm_one, q1]
    have xne2 : ∀ a : ℕ, a < 2 → H.ρ.fvert (H.ρ.fdart (dart ⟨1, by decide⟩) 1).symm a ≠
        H.ρ.fvert (H.ρ.fdart (dart ⟨1, by decide⟩) 1).symm 2 :=
      fun a ha => ne_fvert (H := H) _ 3 hcap (by omega) (by norm_num) (by omega)
    -- the cap is not `T`
    have capT : H.ρ.face (H.ρ.fdart (dart ⟨1, by decide⟩) 1).symm ≠ H.ρ.face (dart ⟨0, by decide⟩) := by
      intro he
      have hm : φ ⟨4, by decide⟩ ∈ H.ρ.faceVerts (H.ρ.face (dart ⟨0, by decide⟩)) := by
        rw [← he, ← s0]; exact H.ρ.fvert_mem_faceVerts_ex _ 0
      obtain ⟨i, hi, hie⟩ := (H.ρ.mem_faceVerts_iff_exists _ _).1 hm
      rw [lT] at hi
      interval_cases i
      · exact absurd (inj (t0.symm.trans hie)) (by decide)
      · exact absurd (inj (t1.symm.trans hie)) (by decide)
      · exact absurd (inj (t2.symm.trans hie)) (by decide)
    -- the new vertex differs from the six vertices of `c`
    have hx : ∀ v : Fin hk02.n, φ v ≠ H.ρ.fvert (H.ρ.fdart (dart ⟨1, by decide⟩) 1).symm 2 := by
      have onT : ∀ v : Fin hk02.n, φ v ∈ H.ρ.faceVerts (H.ρ.face (dart ⟨0, by decide⟩)) →
          φ v ≠ H.ρ.fvert (H.ρ.fdart (dart ⟨1, by decide⟩) 1).symm 2 := by
        intro v hv he
        have hcx : φ v ∈ H.ρ.faceVerts (H.ρ.face (H.ρ.fdart (dart ⟨1, by decide⟩) 1).symm) := by
          rw [he]; exact H.ρ.fvert_mem_faceVerts_ex _ 2
        exact capT (S12.tri_eq_of_common H _ _ hcap lT _ hcx hv)
      intro v
      fin_cases v
      · exact onT _ m0T
      · exact onT _ m1T
      · -- the vertex `2` lies on `F` and on `f` only
        intro he
        have hF : φ ⟨2, by decide⟩ ∈ H.ρ.faceVerts (H.ρ.face (H.ρ.fdart (dart ⟨1, by decide⟩) 1)) := by
          rw [H.ρ.face_fdart, ← q3]; exact H.ρ.fvert_mem_faceVerts_ex _ 3
        have hW : φ ⟨2, by decide⟩ ∈ H.ρ.faceVerts (H.ρ.face (H.ρ.fdart (dart ⟨1, by decide⟩) 1).symm) := by
          rw [he]; exact H.ρ.fvert_mem_faceVerts_ex _ 2
        have hn : H.ρ.face (H.ρ.fdart (dart ⟨1, by decide⟩) 1) ∉ H.exc ∨
            H.ρ.face (H.ρ.fdart (dart ⟨1, by decide⟩) 1).symm ∉ H.exc := by
          left; rw [H.ρ.face_fdart]; exact H.normal_of_faceLen_le (by rw [lF]; norm_num)
        rcases H.common_vertex_two_faces _ hn hF hW with h | h
        · exact absurd (inj (h.trans q1)) (by decide)
        · exact absurd (inj (h.trans ((H.ρ.snd_fdart _ 1).trans q2))) (by decide)
      · exact onT _ m3T
      · intro he; exact xne2 0 (by norm_num) (s0.trans he)
      · intro he; exact xne2 1 (by norm_num) (s1.trans he)
    refine piF_append_false H ⟨hk02, mem, d₀, face_d₀, φ, inj, path_eq, dart, dart_face_ne, dart_len, dart_vert⟩
      hc hk21 (by simp [orientedTypes, typeList]) k2x_n k2x_n' k2x_pl k2x_path k2x_fl k2x_flen k2x_lab
      (H.ρ.fvert (H.ρ.fdart (dart ⟨1, by decide⟩) 1).symm 2) (fun _ => hx)
      (H.ρ.fdart (H.ρ.fdart (dart ⟨1, by decide⟩) 1).symm 1) ?_ ?_ ?_ ?_
    · rw [H.ρ.face_fdart]
      intro he
      have h' := congrArg H.ρ.faceLen he
      rw [hcap] at h'
      omega
    · rw [H.ρ.face_fdart, hcap]; rfl
    · intro i hi
      have hi3 : i < 3 := hi
      interval_cases i
      · rw [H.ρ.fvert_fdart, s1]; rfl
      · rw [H.ρ.fvert_fdart]; rfl
      · rw [H.ρ.fvert_fdart, show 2 + 1 = 0 + 3 from rfl, H.ρ.fvert_add_len _ 3 hcap, s0]; rfl
    · rw [Cluster.mem_faceSet_iff]
      rintro ⟨⟨mv, hmv⟩, hm⟩
      rw [H.ρ.face_fdart] at hm
      have hmv2 : mv < 2 := hmv
      interval_cases mv
      · exact capT hm.symm
      · exact H.face_ne_face_symm (H.ρ.fdart (dart ⟨1, by decide⟩) 1) (by rw [H.ρ.face_fdart]; exact hm)
  · -- the edge into the last path vertex: `g` is the face after the path
    have hD : (H.ρ.fdart (dart ⟨1, by decide⟩) 2).symm.fst = (H.ρ.fdart d₀ 2).fst := by
      show (H.ρ.fdart (dart ⟨1, by decide⟩) 2).snd = H.ρ.fvert d₀ 2
      rw [H.ρ.snd_fdart, q3, p2]
    rcases HK.S3.Tree.rot_star3 H.ρ H.cubic (H.ρ.fdart d₀ 2) _ hD with h | h | h
    · exfalso
      have hgf : g = f := by
        rw [hgj]
        show H.ρ.face (H.ρ.fdart (dart ⟨1, by decide⟩) 2).symm = f
        rw [h, H.ρ.face_fdart, face_d₀]
      rw [hgf] at hg
      omega
    · rw [hgj]
      show H.ρ.face (H.ρ.fdart (dart ⟨1, by decide⟩) 2).symm = _
      rw [h]
      exact H.ρ.face_spoke d₀ 2
    · exfalso
      have hgF : g = H.ρ.face (dart ⟨1, by decide⟩) := by
        rw [hgj]
        show H.ρ.face (H.ρ.fdart (dart ⟨1, by decide⟩) 2).symm = _
        rw [h, S12.rot_rot_fdart_succ H d₀ 1, eF]
        rfl
      rw [hgF, lF] at hg
      norm_num at hg
  · -- the edge of `f`
    exfalso
    refine triT (φ ⟨1, by decide⟩) ?_ m1T
    rw [hgj, ← q4]
    exact S12.fvert_succ_mem_nbr H _ 3
  · -- the edge into the apex of `T`
    exfalso
    refine triT (φ ⟨1, by decide⟩) ?_ m1T
    rw [hgj, ← q4]
    exact S12.fvert_mem_nbr H _ 4

/-- **Key 2, mirror orientation `(5,3)`.** A 3-face `g ≠ T` adjacent to `F` is the face before the path. -/
theorem k2t_rival (H : HK.HKData G) {f : H.ρ.Face} (c : Cluster H f) (hc : c ∈ PiF H f)
    (hT : c.T = Tree.tdxKeyT 2 true) (h11 : 11 ≤ H.ρ.faceLen f) (h128 : H.ρ.faceLen f ≤ 128)
    (g : H.ρ.Face) (hg : H.ρ.faceLen g = 3) (hgT : g ≠ H.ρ.nbr c.d₀ 1)
    (hadj : H.FaceAdj (H.ρ.nbr c.d₀ 0) g) : g = H.ρ.nbr c.d₀ (H.ρ.faceLen f - 1) := by
  have hn1 : 1 ≤ H.ρ.faceLen f := by omega
  have hpre1 : H.ρ.fdart (H.ρ.fdart c.d₀ (H.ρ.faceLen f - 1)) (0 + 1) = H.ρ.fdart c.d₀ 0 := fdart_pre c hn1 0
  obtain ⟨T, mem, d₀, face_d₀, φ, inj, path_eq, dart, dart_face_ne, dart_len, dart_vert⟩ := c
  change T = Tree.tdxKeyT 2 true at hT
  rw [show Tree.tdxKeyT 2 true = hk02.mirror from rfl] at hT
  subst hT
  change H.FaceAdj (H.ρ.nbr d₀ 0) g at hadj
  change g ≠ H.ρ.nbr d₀ 1 at hgT
  change g = H.ρ.nbr d₀ (H.ρ.faceLen f - 1)
  change H.ρ.fdart (H.ρ.fdart d₀ (H.ρ.faceLen f - 1)) (0 + 1) = H.ρ.fdart d₀ 0 at hpre1
  have p2 : φ ⟨2, by decide⟩ = H.ρ.fvert d₀ 0 := path_eq ⟨0, by decide⟩
  have lT : H.ρ.faceLen (H.ρ.face (dart ⟨0, by decide⟩)) = 3 := dart_len ⟨0, by decide⟩
  have lF : H.ρ.faceLen (H.ρ.face (dart ⟨1, by decide⟩)) = 5 := dart_len ⟨1, by decide⟩
  have t0 : H.ρ.fvert (dart ⟨0, by decide⟩) 0 = φ ⟨0, by decide⟩ := dart_vert ⟨0, by decide⟩ ⟨0, by decide⟩
  have t1 : H.ρ.fvert (dart ⟨0, by decide⟩) 1 = φ ⟨1, by decide⟩ := dart_vert ⟨0, by decide⟩ ⟨1, by decide⟩
  have t2 : H.ρ.fvert (dart ⟨0, by decide⟩) 2 = φ ⟨3, by decide⟩ := dart_vert ⟨0, by decide⟩ ⟨2, by decide⟩
  have q0 : H.ρ.fvert (dart ⟨1, by decide⟩) 0 = φ ⟨1, by decide⟩ := dart_vert ⟨1, by decide⟩ ⟨0, by decide⟩
  have q1 : H.ρ.fvert (dart ⟨1, by decide⟩) 1 = φ ⟨2, by decide⟩ := dart_vert ⟨1, by decide⟩ ⟨1, by decide⟩
  have q2 : H.ρ.fvert (dart ⟨1, by decide⟩) 2 = φ ⟨4, by decide⟩ := dart_vert ⟨1, by decide⟩ ⟨2, by decide⟩
  have q3 : H.ρ.fvert (dart ⟨1, by decide⟩) 3 = φ ⟨5, by decide⟩ := dart_vert ⟨1, by decide⟩ ⟨3, by decide⟩
  have q4 : H.ρ.fvert (dart ⟨1, by decide⟩) 4 = φ ⟨3, by decide⟩ := dart_vert ⟨1, by decide⟩ ⟨4, by decide⟩
  have eT : H.ρ.face (dart ⟨0, by decide⟩) = H.ρ.nbr d₀ 1 :=
    S12.row_face_nbr ⟨hk02.mirror, mem, d₀, face_d₀, φ, inj, path_eq, dart, dart_face_ne, dart_len, dart_vert⟩
      (⟨0, by decide⟩ : Fin hk02.mirror.faces.length)
      (⟨0, by decide⟩ : Fin (hk02.mirror.faces.get ⟨0, by decide⟩).length)
      (⟨1, by decide⟩ : Fin (hk02.mirror.faces.get ⟨0, by decide⟩).length) rfl
      (⟨1, by decide⟩ : Fin hk02.mirror.path.length) (⟨2, by decide⟩ : Fin hk02.mirror.path.length) rfl rfl rfl
  have eF : H.ρ.face (dart ⟨1, by decide⟩) = H.ρ.nbr d₀ 0 :=
    S12.row_face_nbr ⟨hk02.mirror, mem, d₀, face_d₀, φ, inj, path_eq, dart, dart_face_ne, dart_len, dart_vert⟩
      (⟨1, by decide⟩ : Fin hk02.mirror.faces.length)
      (⟨0, by decide⟩ : Fin (hk02.mirror.faces.get ⟨1, by decide⟩).length)
      (⟨1, by decide⟩ : Fin (hk02.mirror.faces.get ⟨1, by decide⟩).length) rfl
      (⟨0, by decide⟩ : Fin hk02.mirror.path.length) (⟨1, by decide⟩ : Fin hk02.mirror.path.length) rfl rfl rfl
  have triT : ∀ u, u ∈ H.ρ.faceVerts g → u ∈ H.ρ.faceVerts (H.ρ.face (dart ⟨0, by decide⟩)) → False := by
    intro u hu hu'
    exact hgT ((S12.tri_eq_of_common H g _ hg lT u hu hu').trans eT)
  have m0T : φ ⟨0, by decide⟩ ∈ H.ρ.faceVerts (H.ρ.face (dart ⟨0, by decide⟩)) := by
    rw [← t0]; exact H.ρ.fvert_mem_faceVerts_ex _ 0
  have m1T : φ ⟨1, by decide⟩ ∈ H.ρ.faceVerts (H.ρ.face (dart ⟨0, by decide⟩)) := by
    rw [← t1]; exact H.ρ.fvert_mem_faceVerts_ex _ 1
  have m3T : φ ⟨3, by decide⟩ ∈ H.ρ.faceVerts (H.ρ.face (dart ⟨0, by decide⟩)) := by
    rw [← t2]; exact H.ρ.fvert_mem_faceVerts_ex _ 2
  rw [← eF] at hadj
  obtain ⟨e, he1, he2⟩ := hadj
  obtain ⟨j, hj, rfl⟩ := (H.ρ.mem_faceEdges_iff_exists (dart ⟨1, by decide⟩) e).1 he1
  rw [lF] at hj
  have hgj : g = H.ρ.nbr (dart ⟨1, by decide⟩) j := by
    rcases (H.ρ.mem_faceEdges_iff (H.ρ.fdart (dart ⟨1, by decide⟩) j) g).1 he2 with h | h
    · exfalso
      rw [H.ρ.face_fdart] at h
      rw [h, lF] at hg
      norm_num at hg
    · exact h
  interval_cases j
  · -- the edge of `f`
    exfalso
    refine triT (φ ⟨1, by decide⟩) ?_ m1T
    rw [hgj, ← q0]
    exact S12.fvert_mem_nbr H _ 0
  · -- the edge from the first path vertex: `g` is the face before the path
    have hD : (H.ρ.fdart (dart ⟨1, by decide⟩) 1).fst = (H.ρ.fdart d₀ 0).fst := by
      show H.ρ.fvert (dart ⟨1, by decide⟩) 1 = H.ρ.fvert d₀ 0
      rw [q1, p2]
    rcases HK.S3.Tree.rot_star3 H.ρ H.cubic (H.ρ.fdart d₀ 0) _ hD with h | h | h
    · exfalso
      have h' := congrArg H.ρ.face h
      rw [H.ρ.face_fdart, H.ρ.face_fdart, face_d₀] at h'
      have h'' := congrArg H.ρ.faceLen h'
      rw [lF] at h''
      omega
    · rw [hgj]
      show H.ρ.face (H.ρ.fdart (dart ⟨1, by decide⟩) 1).symm = _
      rw [← H.ρ.face_rot, h, ← hpre1, S12.rot_rot_fdart_succ H _ 0]
      rfl
    · exfalso
      have hgf : g = f := by
        rw [hgj]
        show H.ρ.face (H.ρ.fdart (dart ⟨1, by decide⟩) 1).symm = f
        rw [← H.ρ.face_rot, h, H.ρ.rot_rot_rot H.cubic, H.ρ.face_fdart, face_d₀]
      rw [hgf] at hg
      omega
  · -- the top edge of `F`: a 3-face there gives a cluster of type `(5^3,3)` containing `c`
    exfalso
    have hcap : H.ρ.faceLen (H.ρ.face (H.ρ.fdart (dart ⟨1, by decide⟩) 2).symm) = 3 := by
      rw [← hg, hgj]; rfl
    have s0 : H.ρ.fvert (H.ρ.fdart (dart ⟨1, by decide⟩) 2).symm 0 = φ ⟨5, by decide⟩ := by
      rw [H.ρ.fvert_symm_zero, q3]
    have s1 : H.ρ.fvert (H.ρ.fdart (dart ⟨1, by decide⟩) 2).symm 1 = φ ⟨4, by decide⟩ := by
      rw [H.ρ.fvert_symm_one, q2]
    have xne2 : ∀ a : ℕ, a < 2 → H.ρ.fvert (H.ρ.fdart (dart ⟨1, by decide⟩) 2).symm a ≠
        H.ρ.fvert (H.ρ.fdart (dart ⟨1, by decide⟩) 2).symm 2 :=
      fun a ha => ne_fvert (H := H) _ 3 hcap (by omega) (by norm_num) (by omega)
    have capT : H.ρ.face (H.ρ.fdart (dart ⟨1, by decide⟩) 2).symm ≠ H.ρ.face (dart ⟨0, by decide⟩) := by
      intro he
      have hm : φ ⟨5, by decide⟩ ∈ H.ρ.faceVerts (H.ρ.face (dart ⟨0, by decide⟩)) := by
        rw [← he, ← s0]; exact H.ρ.fvert_mem_faceVerts_ex _ 0
      obtain ⟨i, hi, hie⟩ := (H.ρ.mem_faceVerts_iff_exists _ _).1 hm
      rw [lT] at hi
      interval_cases i
      · exact absurd (inj (t0.symm.trans hie)) (by decide)
      · exact absurd (inj (t1.symm.trans hie)) (by decide)
      · exact absurd (inj (t2.symm.trans hie)) (by decide)
    have hx : ∀ v : Fin hk02.mirror.n, φ v ≠ H.ρ.fvert (H.ρ.fdart (dart ⟨1, by decide⟩) 2).symm 2 := by
      have onT : ∀ v : Fin hk02.mirror.n, φ v ∈ H.ρ.faceVerts (H.ρ.face (dart ⟨0, by decide⟩)) →
          φ v ≠ H.ρ.fvert (H.ρ.fdart (dart ⟨1, by decide⟩) 2).symm 2 := by
        intro v hv he
        have hcx : φ v ∈ H.ρ.faceVerts (H.ρ.face (H.ρ.fdart (dart ⟨1, by decide⟩) 2).symm) := by
          rw [he]; exact H.ρ.fvert_mem_faceVerts_ex _ 2
        exact capT (S12.tri_eq_of_common H _ _ hcap lT _ hcx hv)
      intro v
      fin_cases v
      · exact onT _ m0T
      · exact onT _ m1T
      · intro he
        have hF : φ ⟨2, by decide⟩ ∈ H.ρ.faceVerts (H.ρ.face (H.ρ.fdart (dart ⟨1, by decide⟩) 2)) := by
          rw [H.ρ.face_fdart, ← q1]; exact H.ρ.fvert_mem_faceVerts_ex _ 1
        have hW : φ ⟨2, by decide⟩ ∈ H.ρ.faceVerts (H.ρ.face (H.ρ.fdart (dart ⟨1, by decide⟩) 2).symm) := by
          rw [he]; exact H.ρ.fvert_mem_faceVerts_ex _ 2
        have hn : H.ρ.face (H.ρ.fdart (dart ⟨1, by decide⟩) 2) ∉ H.exc ∨
            H.ρ.face (H.ρ.fdart (dart ⟨1, by decide⟩) 2).symm ∉ H.exc := by
          left; rw [H.ρ.face_fdart]; exact H.normal_of_faceLen_le (by rw [lF]; norm_num)
        rcases H.common_vertex_two_faces _ hn hF hW with h | h
        · exact absurd (inj (h.trans q2)) (by decide)
        · exact absurd (inj (h.trans ((H.ρ.snd_fdart _ 2).trans q3))) (by decide)
      · exact onT _ m3T
      · intro he; exact xne2 1 (by norm_num) (s1.trans he)
      · intro he; exact xne2 0 (by norm_num) (s0.trans he)
    refine piF_append_false H
      ⟨hk02.mirror, mem, d₀, face_d₀, φ, inj, path_eq, dart, dart_face_ne, dart_len, dart_vert⟩
      hc hk21.mirror (List.mem_append.2 (Or.inr (List.mem_map.2 ⟨hk21, by simp [typeList], rfl⟩)))
      k2y_n k2y_n' k2y_pl k2y_path k2y_fl k2y_flen k2y_lab
      (H.ρ.fvert (H.ρ.fdart (dart ⟨1, by decide⟩) 2).symm 2) (fun _ => hx)
      (H.ρ.fdart (H.ρ.fdart (dart ⟨1, by decide⟩) 2).symm 1) ?_ ?_ ?_ ?_
    · rw [H.ρ.face_fdart]
      intro he
      have h' := congrArg H.ρ.faceLen he
      rw [hcap] at h'
      omega
    · rw [H.ρ.face_fdart, hcap]; rfl
    · intro i hi
      have hi3 : i < 3 := hi
      interval_cases i
      · rw [H.ρ.fvert_fdart, s1]; rfl
      · rw [H.ρ.fvert_fdart]; rfl
      · rw [H.ρ.fvert_fdart, show 2 + 1 = 0 + 3 from rfl, H.ρ.fvert_add_len _ 3 hcap, s0]; rfl
    · rw [Cluster.mem_faceSet_iff]
      rintro ⟨⟨mv, hmv⟩, hm⟩
      rw [H.ρ.face_fdart] at hm
      have hmv2 : mv < 2 := hmv
      interval_cases mv
      · exact capT hm.symm
      · exact H.face_ne_face_symm (H.ρ.fdart (dart ⟨1, by decide⟩) 2) (by rw [H.ρ.face_fdart]; exact hm)
  · -- the edge into the apex of `T`
    exfalso
    refine triT (φ ⟨3, by decide⟩) ?_ m3T
    rw [hgj, ← q4]
    exact S12.fvert_succ_mem_nbr H _ 3
  · -- the edge from the apex of `T`
    exfalso
    refine triT (φ ⟨3, by decide⟩) ?_ m3T
    rw [hgj, ← q4]
    exact S12.fvert_mem_nbr H _ 4

/-! ### Rule 4(a) and Rule 5(a) -/

/-- The bound of a 3-face whose 5-neighbour has no other 3-face: Rule 4(a) `1/2` next to a face of length at least
`10`, Rule 5(a) `5/6` next to a 9-face. -/
def T3NR (q r : ℕ) : ℚ := if (q = 5 ∧ 10 ≤ r) ∨ (r = 5 ∧ 10 ≤ q) then 1 / 2 else T3W5 q r

theorem T3_le_NR (p q r : ℕ) (P5 : Prop) (hp : 11 ≤ p) (hP : ¬ P5) :
    T3 p q r (1 / 2) P5 ≤ T3NR (cl q) (cl r) := by
  unfold T3NR
  by_cases h : (cl q = 5 ∧ 10 ≤ cl r) ∨ (cl r = 5 ∧ 10 ≤ cl q)
  · rw [if_pos h]
    have h' : (q = 5 ∧ 10 ≤ r) ∨ (r = 5 ∧ 10 ≤ q) := by unfold cl at h; omega
    exact le_of_eq (T3_eq_v4 p q r _ P5 hp h')
  · rw [if_neg h]
    exact T3_le_W5 p q r _ P5 hp (by norm_num) hP

/-- The arithmetic of the class bound (`decide`). -/
theorem k2_arith : ∀ a < 9, a + 3 ≠ 5 → a + 3 ≠ 6 →
    ownBd 3 (a + 3) + 1 + 1 / 3 + T3NR (a + 3) 5 ≤ (if a + 3 = 9 then 8 / 3 else 7 / 3 : ℚ) ∧
    ownBd (a + 3) 3 + 1 + 1 / 3 + T3NR 5 (a + 3) ≤ (if a + 3 = 9 then 8 / 3 else 7 / 3 : ℚ) := by
  decide +kernel

end Erdos64.Planar.Top.T54M

end

#print axioms Erdos64.Planar.Top.T54M.k2f_rival
#print axioms Erdos64.Planar.Top.T54M.k2t_rival
#print axioms Erdos64.Planar.Top.T54M.T3_le_NR
#print axioms Erdos64.Planar.Top.T54M.k2_arith
