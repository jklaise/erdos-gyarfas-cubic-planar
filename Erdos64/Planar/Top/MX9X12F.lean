/-
Erdős Problem 64 for cubic planar graphs: the extension `hk11 ⊂ hk12` as a cluster (agent MAX9, 2026-12-11). A
key-11 cluster (plain, `(3,6)`) with a 5-face after its path lies in a cluster of type `hk12` `(3,6,5)` with the same
start dart; its face set contains the face set of the key-11 cluster and the 5-face. No hypothesis `c ∈ Π_f`
(`cluster_rel`, the route of R10F's `R10FX15Cl`). Used for the MAX records (5, 5) and, with `x08t_cl`, (3, 1) and
(4, 1) in the backward orientation.
-/
module

public import Erdos64.Planar.Top.T54MExt
public import Erdos64.Planar.Top.T54MK10E
public import Erdos64.Planar.Top.T54MK16

/-!
# `hk11 ⊂ hk12` (a 5-face after the path)

Labels of `hk11`: `F0 = [3,1,0]`, `F1 = [3,6,5,4,2,1]`, path `0,1,2`. The face `X` after the path runs
`q → 2 → 4 → x → y` (`E = (fdart f 2)⁻¹`, then `(fdart F1 3)⁻¹`). Labels of `hk12`: `F0 = [4,1,0]`,
`F1 = [4,7,6,5,2,1]`, `F2 = [5,9,8,3,2]` (`X` read from position 2), path `0,1,2,3` (`3 = q`). The old vertices
`0, 1, 3, 5, 6` are not on `X`: `1` by the edge `1 2` (faces `f`, `F1`); `0` lies on `f` with `2` and is not adjacent
to `2` (neighbours `q, 4, 1`); `3, 6, 5` lie on `F1` with `2` and are not adjacent to `2` (`q` is not on `F1`: the
faces `f`, `F1` of the path edge `1 2` meet only in `1, 2`).
-/

@[expose] public section

namespace Erdos64.Planar.Top.R10F.Max9

open SimpleGraph Finset HK.S5 HK.S3 Erdos64.Planar.Top.Brg Erdos64.Planar.Top.L72 Erdos64.Planar.Top.T54M

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **`hk11 ⊂ hk12`, as a cluster**: a key-11 cluster (plain) with a 5-face after its path. -/
theorem x12_cl (H : HK.HKData G) {f : H.ρ.Face} (c : Cluster H f)
    (h11 : 11 ≤ H.ρ.faceLen f) (hT : c.T = Tree.tdxKeyT 11 false)
    (hX5 : H.ρ.faceLen (H.ρ.nbr c.d₀ 2) = 5) :
    ∃ c' : Cluster H f, c'.T = Tree.tdxKeyT 12 false ∧ c'.d₀ = c.d₀ ∧ c.faceSet ⊆ c'.faceSet ∧
      H.ρ.nbr c.d₀ 2 ∈ c'.faceSet := by
  have hl : c.T.faces.length = 2 := by rw [hT]; decide
  have hpl : c.T.path.length = 3 := by rw [hT]; decide
  have hn7 : c.T.n = 7 := by rw [hT]; decide
  have m0 : 0 < c.T.faces.length := by omega
  have m1 : 1 < c.T.faces.length := by omega
  have L0 : (c.T.faces.getD 0 []).length = 3 := by rw [hT]; decide
  have L1 : (c.T.faces.getD 1 []).length = 6 := by rw [hT]; decide
  have l1 : H.ρ.faceLen (H.ρ.face (c.dart ⟨1, m1⟩)) = 6 := by rw [L72.face_len_tv c 1 m1, L1]
  -- darts of the type faces
  have hP0 : H.ρ.fdart (c.dart ⟨0, m0⟩) 1 = (H.ρ.fdart c.d₀ 0).symm :=
    L72.path_dart_symm c 0 m0 1 0 (by omega) (by rw [hT]; decide) (by rw [hT]; decide)
  have hP1 : H.ρ.fdart (c.dart ⟨1, m1⟩) 4 = (H.ρ.fdart c.d₀ 1).symm :=
    L72.path_dart_symm c 1 m1 4 1 (by omega) (by rw [hT]; decide) (by rw [hT]; decide)
  -- the rotation at the path end 2
  have ra : H.ρ.rot (H.ρ.fdart (c.dart ⟨1, m1⟩) 4) = H.ρ.fdart c.d₀ 2 := by
    have h := k10e_rot_fdart_symm H c.d₀ 1
    rw [← hP1] at h
    exact h
  have rb : H.ρ.rot (H.ρ.fdart (c.dart ⟨1, m1⟩) 3).symm = H.ρ.fdart (c.dart ⟨1, m1⟩) 4 :=
    k10e_rot_fdart_symm H _ 3
  have e0 : H.ρ.rot (H.ρ.fdart c.d₀ 2) = (H.ρ.fdart (c.dart ⟨1, m1⟩) 3).symm := by
    rw [← ra, ← rb, H.ρ.rot_rot_rot H.cubic]
  have e1 : H.ρ.rot (H.ρ.rot (H.ρ.fdart c.d₀ 2)) = H.ρ.fdart (c.dart ⟨1, m1⟩) 4 := by
    rw [e0, rb]
  -- the walk along `X` from `E = q → 2`
  have s0 : H.ρ.facePerm (H.ρ.fdart c.d₀ 2).symm = (H.ρ.fdart (c.dart ⟨1, m1⟩) 3).symm := by
    rw [H.ρ.facePerm_apply, SimpleGraph.Dart.symm_symm, e0]
  have f1 : H.ρ.fdart (H.ρ.fdart c.d₀ 2).symm (0 + 1) = (H.ρ.fdart (c.dart ⟨1, m1⟩) 3).symm := by
    rw [H.ρ.fdart_succ _ 0, H.ρ.fdart_zero (H.ρ.fdart c.d₀ 2).symm, s0]
  have hE5 : H.ρ.faceLen (H.ρ.face (H.ρ.fdart c.d₀ 2).symm) = 5 := hX5
  have hEn : H.ρ.face (H.ρ.fdart c.d₀ 2).symm ∉ H.exc := H.normal_of_faceLen_le (by rw [hE5]; norm_num)
  -- the vertices `0, 1, 2` of `X`
  have v0 : H.ρ.fvert (H.ρ.fdart c.d₀ 2).symm 0 = H.ρ.fvert c.d₀ 3 := H.ρ.fvert_symm_zero _ 2
  have v1 : H.ρ.fvert (H.ρ.fdart c.d₀ 2).symm 1 = H.ρ.fvert c.d₀ 2 := H.ρ.fvert_symm_one _ 2
  have v2 : H.ρ.fvert (H.ρ.fdart c.d₀ 2).symm 2 = H.ρ.fvert (c.dart ⟨1, m1⟩) 3 := by
    have h := H.ρ.snd_fdart (H.ρ.fdart c.d₀ 2).symm (0 + 1)
    rw [f1] at h
    exact h.symm
  have hmemE : ∀ j, H.ρ.fvert (H.ρ.fdart c.d₀ 2).symm j ∈ H.ρ.faceVerts (H.ρ.face (H.ρ.fdart c.d₀ 2).symm) :=
    fun j => H.ρ.fvert_mem_faceVerts_ex _ j
  have hEf : H.ρ.face (H.ρ.fdart c.d₀ 2).symm ≠ f := by
    intro h
    have h' := congrArg H.ρ.faceLen h
    rw [hE5] at h'
    omega
  have hEF1 : H.ρ.face (H.ρ.fdart c.d₀ 2).symm ≠ H.ρ.face (c.dart ⟨1, m1⟩) := by
    intro h
    have h' := congrArg H.ρ.faceLen h
    rw [hE5, l1] at h'
    omega
  -- `f` and `F1`
  have hfL : H.ρ.faceLen (H.ρ.face c.d₀) = H.ρ.faceLen f := by rw [c.face_d₀]
  have hmemf : ∀ j, H.ρ.fvert c.d₀ j ∈ H.ρ.faceVerts (H.ρ.face c.d₀) := fun j => H.ρ.fvert_mem_faceVerts_ex _ j
  have hF1 : H.ρ.face (c.dart ⟨1, m1⟩) = H.ρ.face (H.ρ.fdart c.d₀ 1).symm := by
    rw [← hP1, H.ρ.face_fdart]
  -- vertex identities
  have eF0 : H.ρ.fvert (c.dart ⟨0, m0⟩) 2 = H.ρ.fvert c.d₀ 0 := by
    have h := H.ρ.snd_fdart (c.dart ⟨0, m0⟩) 1
    rw [hP0] at h
    exact h.symm
  have eF0b : H.ρ.fvert (c.dart ⟨0, m0⟩) 1 = H.ρ.fvert c.d₀ 1 := by
    show (H.ρ.fdart (c.dart ⟨0, m0⟩) 1).fst = _
    rw [hP0]
    exact H.ρ.snd_fdart c.d₀ 0
  have eF1 : H.ρ.fvert (c.dart ⟨1, m1⟩) 4 = H.ρ.fvert c.d₀ 2 := by
    show (H.ρ.fdart (c.dart ⟨1, m1⟩) 4).fst = _
    rw [hP1]
    exact H.ρ.snd_fdart c.d₀ 1
  -- `q` is not on `F1` (the faces `f`, `F1` of the path edge `1 2` meet only in `1, 2`)
  have hqF1 : H.ρ.fvert c.d₀ 3 ∉ H.ρ.faceVerts (H.ρ.face (c.dart ⟨1, m1⟩)) := by
    intro hq
    have hn' : H.ρ.face (H.ρ.fdart c.d₀ 1) ∉ H.exc ∨ H.ρ.face (H.ρ.fdart c.d₀ 1).symm ∉ H.exc := by
      right
      rw [← hF1]
      exact H.normal_of_faceLen_le (by rw [l1]; norm_num)
    have hx1 : H.ρ.fvert c.d₀ 3 ∈ H.ρ.faceVerts (H.ρ.face (H.ρ.fdart c.d₀ 1)) := by
      rw [H.ρ.face_fdart]
      exact hmemf 3
    have hx2 : H.ρ.fvert c.d₀ 3 ∈ H.ρ.faceVerts (H.ρ.face (H.ρ.fdart c.d₀ 1).symm) := by
      rw [← hF1]
      exact hq
    rcases H.common_vertex_two_faces (H.ρ.fdart c.d₀ 1) hn' hx1 hx2 with h | h
    · exact ne_fvert c.d₀ _ hfL (by omega) (by omega) (by omega) h
    · exact ne_fvert c.d₀ _ hfL (by omega) (by omega) (by omega) (h.trans (H.ρ.snd_fdart c.d₀ 1))
  -- the star at the path end 2: neighbours `q`, `4`, `1`
  have nadj2 : ∀ x, x ≠ H.ρ.fvert c.d₀ 3 → x ≠ H.ρ.fvert (c.dart ⟨1, m1⟩) 3 →
      x ≠ H.ρ.fvert (c.dart ⟨1, m1⟩) 5 → ¬ G.Adj x (H.ρ.fvert c.d₀ 2) := by
    intro x h0 h1 h2
    refine not_adj_of_star H (H.ρ.fdart c.d₀ 2) x ?_ ?_ ?_
    · rw [H.ρ.snd_fdart]
      exact h0
    · rw [e0]
      exact h1
    · rw [e1, H.ρ.snd_fdart]
      exact h2
  have hy2 : H.ρ.fvert c.d₀ 2 ∈ H.ρ.faceVerts (H.ρ.face (H.ρ.fdart c.d₀ 2).symm) := by
    have h := hmemE 1
    rw [v1] at h
    exact h
  have hy2F1 : H.ρ.fvert c.d₀ 2 ∈ H.ρ.faceVerts (H.ρ.face (c.dart ⟨1, m1⟩)) := by
    rw [← eF1]
    exact H.ρ.fvert_mem_faceVerts_ex _ _
  -- the old vertices off `X`
  have off1 : H.ρ.fvert c.d₀ 1 ∉ H.ρ.faceVerts (H.ρ.face (H.ρ.fdart c.d₀ 2).symm) :=
    not_mem_of_edge H _ hEn (H.ρ.fdart c.d₀ 1)
      (by rw [H.ρ.snd_fdart]; exact hy2)
      (by rw [H.ρ.face_fdart, c.face_d₀]; exact hEf)
      (by rw [← hF1]; exact hEF1)
  have off0 : H.ρ.fvert c.d₀ 0 ∉ H.ρ.faceVerts (H.ρ.face (H.ρ.fdart c.d₀ 2).symm) := by
    refine not_mem_of_nonadj H _ (H.ρ.face c.d₀) (by rw [c.face_d₀]; exact hEf) hEn (H.ρ.fvert c.d₀ 0)
      (H.ρ.fvert c.d₀ 2) (ne_fvert c.d₀ _ hfL (by omega) (by omega) (by norm_num)) hy2 (hmemf 0) (hmemf 2) ?_
    refine nadj2 _ (ne_fvert c.d₀ _ hfL (by omega) (by omega) (by norm_num)) ?_ ?_
    · rw [← eF0]
      exact fvert_tv_ne c 0 1 m0 m1 2 3 (by omega) (by omega) (by rw [hT]; decide)
    · rw [← eF0]
      exact fvert_tv_ne c 0 1 m0 m1 2 5 (by omega) (by omega) (by rw [hT]; decide)
  have offF : ∀ k, H.ρ.fvert (c.dart ⟨1, m1⟩) k ≠ H.ρ.fvert c.d₀ 2 →
      H.ρ.fvert (c.dart ⟨1, m1⟩) k ≠ H.ρ.fvert (c.dart ⟨1, m1⟩) 3 →
      H.ρ.fvert (c.dart ⟨1, m1⟩) k ≠ H.ρ.fvert (c.dart ⟨1, m1⟩) 5 →
      H.ρ.fvert (c.dart ⟨1, m1⟩) k ∉ H.ρ.faceVerts (H.ρ.face (H.ρ.fdart c.d₀ 2).symm) := by
    intro k hk2 hk3 hk5
    refine not_mem_of_nonadj H _ _ hEF1 hEn (H.ρ.fvert (c.dart ⟨1, m1⟩) k) (H.ρ.fvert c.d₀ 2) hk2 hy2
      (H.ρ.fvert_mem_faceVerts_ex _ _) hy2F1 ?_
    refine nadj2 _ ?_ hk3 hk5
    intro hq
    exact hqF1 (by rw [← hq]; exact H.ρ.fvert_mem_faceVerts_ex _ _)
  have off3 : H.ρ.fvert (c.dart ⟨1, m1⟩) 0 ∉ H.ρ.faceVerts (H.ρ.face (H.ρ.fdart c.d₀ 2).symm) :=
    offF 0 (by rw [← eF1]; exact fvert_tv_ne c 1 1 m1 m1 0 4 (by omega) (by omega) (by rw [hT]; decide))
      (fvert_tv_ne c 1 1 m1 m1 0 3 (by omega) (by omega) (by rw [hT]; decide))
      (fvert_tv_ne c 1 1 m1 m1 0 5 (by omega) (by omega) (by rw [hT]; decide))
  have off6 : H.ρ.fvert (c.dart ⟨1, m1⟩) 1 ∉ H.ρ.faceVerts (H.ρ.face (H.ρ.fdart c.d₀ 2).symm) :=
    offF 1 (by rw [← eF1]; exact fvert_tv_ne c 1 1 m1 m1 1 4 (by omega) (by omega) (by rw [hT]; decide))
      (fvert_tv_ne c 1 1 m1 m1 1 3 (by omega) (by omega) (by rw [hT]; decide))
      (fvert_tv_ne c 1 1 m1 m1 1 5 (by omega) (by omega) (by rw [hT]; decide))
  have off5 : H.ρ.fvert (c.dart ⟨1, m1⟩) 2 ∉ H.ρ.faceVerts (H.ρ.face (H.ρ.fdart c.d₀ 2).symm) :=
    offF 2 (by rw [← eF1]; exact fvert_tv_ne c 1 1 m1 m1 2 4 (by omega) (by omega) (by rw [hT]; decide))
      (fvert_tv_ne c 1 1 m1 m1 2 3 (by omega) (by omega) (by rw [hT]; decide))
      (fvert_tv_ne c 1 1 m1 m1 2 5 (by omega) (by omega) (by rw [hT]; decide))
  -- the new labels `3, 8, 9` of `hk12` at the positions `0, 4, 3` of `X`
  have hpos : ∀ a < (Tree.tdxKeyT 12 false).n,
      c.T.n ≤ [0, 1, 2, 107, 3, 4, 5, 6, 107, 107].getD a c.T.n →
      ([0, 0, 0, 0, 0, 0, 0, 0, 4, 3].getD a 0 = 0 ∨ 3 ≤ [0, 0, 0, 0, 0, 0, 0, 0, 4, 3].getD a 0) ∧
        [0, 0, 0, 0, 0, 0, 0, 0, 4, 3].getD a 0 < 5 := by
    rw [hT]; decide
  have hno : ∀ a < (Tree.tdxKeyT 12 false).n,
      c.T.n ≤ [0, 1, 2, 107, 3, 4, 5, 6, 107, 107].getD a c.T.n → ∀ v : Fin c.T.n,
        c.φ v ≠ H.ρ.fvert (H.ρ.fdart c.d₀ 2).symm ([0, 0, 0, 0, 0, 0, 0, 0, 4, 3].getD a 0) := by
    intro a ha hna v
    obtain ⟨h03, h5⟩ := hpos a ha hna
    obtain ⟨v, hv⟩ := v
    have hv7 : v < 7 := by omega
    have hpE : ∀ j, 1 ≤ j → j < 3 → ∀ k, H.ρ.fvert (H.ρ.fdart c.d₀ 2).symm j = k →
        k ≠ H.ρ.fvert (H.ρ.fdart c.d₀ 2).symm ([0, 0, 0, 0, 0, 0, 0, 0, 4, 3].getD a 0) := by
      intro j hj1 hj3 k hk
      rw [← hk]
      exact ne_fvert _ 5 hE5 (by omega) h5 (by omega)
    have hoff : ∀ k, k ∉ H.ρ.faceVerts (H.ρ.face (H.ρ.fdart c.d₀ 2).symm) →
        k ≠ H.ρ.fvert (H.ρ.fdart c.d₀ 2).symm ([0, 0, 0, 0, 0, 0, 0, 0, 4, 3].getD a 0) :=
      fun k hk h => hk (by rw [h]; exact hmemE _)
    interval_cases v
    · exact hoff _ (by rw [← fvert_tv_nat c 0 m0 2 ⟨0, hv⟩ 0 rfl (by rw [hT]; decide), eF0]; exact off0)
    · exact hoff _ (by rw [← fvert_tv_nat c 0 m0 1 ⟨1, hv⟩ 1 rfl (by rw [hT]; decide), eF0b]; exact off1)
    · exact hpE 1 le_rfl (by norm_num) _
        (v1.trans (eF1.symm.trans (fvert_tv_nat c 1 m1 4 ⟨2, hv⟩ 2 rfl (by rw [hT]; decide))))
    · exact hoff _ (by rw [← fvert_tv_nat c 1 m1 0 ⟨3, hv⟩ 3 rfl (by rw [hT]; decide)]; exact off3)
    · exact hpE 2 (by norm_num) (by norm_num) _
        (v2.trans (fvert_tv_nat c 1 m1 3 ⟨4, hv⟩ 4 rfl (by rw [hT]; decide)))
    · exact hoff _ (by rw [← fvert_tv_nat c 1 m1 2 ⟨5, hv⟩ 5 rfl (by rw [hT]; decide)]; exact off5)
    · exact hoff _ (by rw [← fvert_tv_nat c 1 m1 1 ⟨6, hv⟩ 6 rfl (by rw [hT]; decide)]; exact off6)
  have hm2 : ∀ m' < (Tree.tdxKeyT 12 false).faces.length,
      c.T.faces.length ≤ [0, 1, 103].getD m' c.T.faces.length → m' = 2 := by
    rw [hT]; decide
  have hpath : ∀ i < (Tree.tdxKeyT 12 false).path.length,
      phiI c [0, 1, 2, 107, 3, 4, 5, 6, 107, 107]
        (fun l => H.ρ.fvert (H.ρ.fdart c.d₀ 2).symm ([0, 0, 0, 0, 0, 0, 0, 0, 4, 3].getD l 0))
        (pathLab (Tree.tdxKeyT 12 false) i) = H.ρ.fvert c.d₀ i := by
    refine rel_path_end c _ _ _ ?_ (by rw [hT]; decide) (by rw [hT]; decide)
    rw [hpl, show pathLab (Tree.tdxKeyT 12 false) 3 = 3 from by decide, phiI_new c _ _ 3 (by rw [hT]; decide)]
    exact v0
  obtain ⟨c', hT', hd', hfs⟩ := cluster_rel H c (Tree.tdxKeyT 12 false)
    (tdx_keyT_mem_f (by norm_num) (by norm_num))
    [0, 1, 2, 107, 3, 4, 5, 6, 107, 107] [0, 1, 103] [0, 0, 0]
    (fun l => H.ρ.fvert (H.ρ.fdart c.d₀ 2).symm ([0, 0, 0, 0, 0, 0, 0, 0, 4, 3].getD l 0))
    (fun _ => H.ρ.fdart (H.ρ.fdart c.d₀ 2).symm 2) c.d₀ c.face_d₀ (by rw [hT]; decide)
    (injN_face c _ _ 5 hE5 _ _ (fun a ha hna => (hpos a ha hna).2) (by rw [hT]; decide) hno)
    hpath (by rw [hT]; decide +kernel)
    (fun m' _ _ h => hEf (by
      have h' : H.ρ.face (H.ρ.fdart (H.ρ.fdart c.d₀ 2).symm 2) = f := h
      rwa [H.ρ.face_fdart] at h'))
    (fun m' hm' hn => by
      rw [hm2 m' hm' hn]
      show H.ρ.faceLen (H.ρ.face (H.ρ.fdart (H.ρ.fdart c.d₀ 2).symm 2)) = faceLenOf (Tree.tdxKeyT 12 false) 2
      rw [H.ρ.face_fdart, hE5]
      decide)
    (fun m' hm' hn => by
      rw [hm2 m' hm' hn]
      refine newface_vert c _ _ 5 hE5 _ 2 _ 2 (by rw [hT]; decide) ?_
      intro i hi hold
      have hi5 : i < 5 := by
        have e : faceLenOf (Tree.tdxKeyT 12 false) 2 = 5 := by decide
        omega
      interval_cases i
      · rw [phiI_of_tv c _ _ _ 1 3 m1 (by rw [hT]; decide)]
        exact v2
      · exact absurd hold (by rw [hT]; decide)
      · exact absurd hold (by rw [hT]; decide)
      · exact absurd hold (by rw [hT]; decide)
      · rw [phiI_of_tv c _ _ _ 1 4 m1 (by rw [hT]; decide)]
        exact v1.trans eF1.symm)
  refine ⟨c', hT', hd', rel_faceSet_sub c c' _ [0, 1, 103] [0, 0, 0] _ hfs (by rw [hT]; decide), ?_⟩
  refine (hfs _).2 ⟨2, by decide, ?_⟩
  rw [dartI_new c _ _ _ 2 (by rw [hT]; decide)]
  show H.ρ.face (H.ρ.fdart (H.ρ.fdart c.d₀ 2).symm 2) = H.ρ.face (H.ρ.fdart c.d₀ 2).symm
  rw [H.ρ.face_fdart]

end Erdos64.Planar.Top.R10F.Max9

end

#print axioms Erdos64.Planar.Top.R10F.Max9.x12_cl
