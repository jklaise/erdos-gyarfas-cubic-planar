/-
Erdős Problem 64 for cubic planar graphs: the extension `hk11.mirror ⊂ hk12.mirror` as a cluster (agent MAX9,
2026-12-11). A key-11 cluster (mirror, `(6,3)` along `f`) with a 5-face before its path lies in a cluster of type
`hk12.mirror` `(5,6,3)` that starts one dart earlier; its face set contains the face set of the key-11 cluster and the
5-face. No hypothesis `c ∈ Π_f` (`cluster_rel`). Used for the MAX records (5, 6) and, with `x08f_cl`, (3, 1) and
(4, 1) in the forward orientation.
-/
module

public import Erdos64.Planar.Top.T54MExt
public import Erdos64.Planar.Top.T54MK10E
public import Erdos64.Planar.Top.T54MK16

/-!
# `hk11.mirror ⊂ hk12.mirror` (a 5-face before the path)

Labels of `hk11.mirror`: `F0 = [0,1,3]`, `F1 = [1,2,4,5,6,3]`, path `2,1,0`. The face `X` before the path runs
`2 → p → x → y → 4` (`E = (fdart f (|f|-1))⁻¹`; its last dart is `(fdart F1 1)⁻¹`). Labels of `hk12.mirror`:
`F0 = [0,1,4]`, `F1 = [1,2,5,6,7,4]`, `F2 = [2,3,8,9,5]` (`X` read from position 0), path `3,2,1,0` (`3 = p`). The old
vertices `0, 1, 3, 5, 6` are not on `X`: `1` by the edge `1 2` (faces `F1`, `f`); `0` lies on `f` with `2` and is not
adjacent to `2` (neighbours `1, 4, p`); `3, 5, 6` lie on `F1` with `2` and are not adjacent to `2` (`p` is not on
`F1`: the faces `f`, `F1` of the path edge `2 1` meet only in `2, 1`).
-/

@[expose] public section

namespace Erdos64.Planar.Top.R10F.Max9

open SimpleGraph Finset HK.S5 HK.S3 Erdos64.Planar.Top.Brg Erdos64.Planar.Top.L72 Erdos64.Planar.Top.T54M

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **`hk11.mirror ⊂ hk12.mirror`, as a cluster**: a key-11 cluster (mirror) with a 5-face before its path. -/
theorem x12t_cl (H : HK.HKData G) {f : H.ρ.Face} (c : Cluster H f)
    (h11 : 11 ≤ H.ρ.faceLen f) (hT : c.T = Tree.tdxKeyT 11 true)
    (hX5 : H.ρ.faceLen (H.ρ.nbr c.d₀ (H.ρ.faceLen f - 1)) = 5) :
    ∃ c' : Cluster H f, c'.T = Tree.tdxKeyT 12 true ∧ c'.d₀ = H.ρ.fdart c.d₀ (H.ρ.faceLen f - 1) ∧
      c.faceSet ⊆ c'.faceSet ∧ H.ρ.nbr c.d₀ (H.ρ.faceLen f - 1) ∈ c'.faceSet := by
  have hl : c.T.faces.length = 2 := by rw [hT]; decide
  have hpl : c.T.path.length = 3 := by rw [hT]; decide
  have hn7 : c.T.n = 7 := by rw [hT]; decide
  have m0 : 0 < c.T.faces.length := by omega
  have m1 : 1 < c.T.faces.length := by omega
  have L0 : (c.T.faces.getD 0 []).length = 3 := by rw [hT]; decide
  have L1 : (c.T.faces.getD 1 []).length = 6 := by rw [hT]; decide
  have l1 : H.ρ.faceLen (H.ρ.face (c.dart ⟨1, m1⟩)) = 6 := by rw [L72.face_len_tv c 1 m1, L1]
  -- darts of the type faces
  have hP0 : H.ρ.fdart (c.dart ⟨0, m0⟩) 0 = (H.ρ.fdart c.d₀ 1).symm :=
    L72.path_dart_symm c 0 m0 0 1 (by omega) (by rw [hT]; decide) (by rw [hT]; decide)
  have hP1 : H.ρ.fdart (c.dart ⟨1, m1⟩) 0 = (H.ρ.fdart c.d₀ 0).symm :=
    L72.path_dart_symm c 1 m1 0 0 (by omega) (by rw [hT]; decide) (by rw [hT]; decide)
  -- the dart of `f` before the path
  have hn1 : 1 ≤ H.ρ.faceLen f := by omega
  have hper : H.ρ.fdart c.d₀ (H.ρ.faceLen f - 1 + 1) = c.d₀ := by
    have h := H.ρ.fdart_add_faceLen c.d₀ 0
    rw [c.face_d₀, H.ρ.fdart_zero, Nat.zero_add] at h
    rw [Nat.sub_add_cancel hn1]
    exact h
  have hD : H.ρ.rot (H.ρ.fdart c.d₀ (H.ρ.faceLen f - 1)).symm = c.d₀ := by
    rw [k10e_rot_fdart_symm H, hper]
  -- the rotation at the path start 2: `c.d₀` (to 1), `rot c.d₀` (to 4), `rot (rot c.d₀)` (to `p`)
  have r0 : H.ρ.rot c.d₀ = H.ρ.fdart (c.dart ⟨1, m1⟩) 1 := by
    have h := k10e_rot_fdart_symm H (c.dart ⟨1, m1⟩) 0
    rw [hP1, SimpleGraph.Dart.symm_symm] at h
    exact h
  have rr0 : H.ρ.rot (H.ρ.rot c.d₀) = (H.ρ.fdart c.d₀ (H.ρ.faceLen f - 1)).symm := by
    have h : H.ρ.rot (H.ρ.rot (H.ρ.rot (H.ρ.fdart c.d₀ (H.ρ.faceLen f - 1)).symm)) =
        H.ρ.rot (H.ρ.rot c.d₀) := by rw [hD]
    rw [H.ρ.rot_rot_rot H.cubic] at h
    exact h.symm
  -- the face `X` before the path, from `E = 2 → p`
  have hE5 : H.ρ.faceLen (H.ρ.face (H.ρ.fdart c.d₀ (H.ρ.faceLen f - 1)).symm) = 5 := hX5
  have hEn : H.ρ.face (H.ρ.fdart c.d₀ (H.ρ.faceLen f - 1)).symm ∉ H.exc :=
    H.normal_of_faceLen_le (by rw [hE5]; norm_num)
  have hX4 : H.ρ.fdart (H.ρ.fdart c.d₀ (H.ρ.faceLen f - 1)).symm 4 = (H.ρ.fdart (c.dart ⟨1, m1⟩) 1).symm := by
    have h1 : H.ρ.facePerm (H.ρ.fdart (c.dart ⟨1, m1⟩) 1).symm = (H.ρ.fdart c.d₀ (H.ρ.faceLen f - 1)).symm := by
      rw [H.ρ.facePerm_apply, SimpleGraph.Dart.symm_symm, ← r0, rr0]
    have h5 := H.ρ.fdart_faceLen (H.ρ.fdart c.d₀ (H.ρ.faceLen f - 1)).symm
    rw [hE5, show (5 : ℕ) = 4 + 1 from rfl, H.ρ.fdart_succ] at h5
    exact H.ρ.facePerm.injective (h5.trans h1.symm)
  -- the vertices `0, 1, 4` of `X`
  have v0 : H.ρ.fvert (H.ρ.fdart c.d₀ (H.ρ.faceLen f - 1)).symm 0 = H.ρ.fvert c.d₀ 0 := by
    rw [H.ρ.fvert_symm_zero]
    show (H.ρ.fdart c.d₀ (H.ρ.faceLen f - 1 + 1)).fst = _
    rw [hper]
    rfl
  have v1 : H.ρ.fvert (H.ρ.fdart c.d₀ (H.ρ.faceLen f - 1)).symm 1 = H.ρ.fvert c.d₀ (H.ρ.faceLen f - 1) :=
    H.ρ.fvert_symm_one _ _
  have v4 : H.ρ.fvert (H.ρ.fdart c.d₀ (H.ρ.faceLen f - 1)).symm 4 = H.ρ.fvert (c.dart ⟨1, m1⟩) 2 := by
    show (H.ρ.fdart (H.ρ.fdart c.d₀ (H.ρ.faceLen f - 1)).symm 4).fst = _
    rw [hX4]
    exact H.ρ.snd_fdart _ 1
  have hmemE : ∀ j, H.ρ.fvert (H.ρ.fdart c.d₀ (H.ρ.faceLen f - 1)).symm j ∈
      H.ρ.faceVerts (H.ρ.face (H.ρ.fdart c.d₀ (H.ρ.faceLen f - 1)).symm) :=
    fun j => H.ρ.fvert_mem_faceVerts_ex _ j
  have hEf : H.ρ.face (H.ρ.fdart c.d₀ (H.ρ.faceLen f - 1)).symm ≠ f := by
    intro h
    have h' := congrArg H.ρ.faceLen h
    rw [hE5] at h'
    omega
  have hEF1 : H.ρ.face (H.ρ.fdart c.d₀ (H.ρ.faceLen f - 1)).symm ≠ H.ρ.face (c.dart ⟨1, m1⟩) := by
    intro h
    have h' := congrArg H.ρ.faceLen h
    rw [hE5, l1] at h'
    omega
  -- `f` and `F1`
  have hfL : H.ρ.faceLen (H.ρ.face c.d₀) = H.ρ.faceLen f := by rw [c.face_d₀]
  have hmemf : ∀ j, H.ρ.fvert c.d₀ j ∈ H.ρ.faceVerts (H.ρ.face c.d₀) := fun j => H.ρ.fvert_mem_faceVerts_ex _ j
  have hF1 : H.ρ.face (c.dart ⟨1, m1⟩) = H.ρ.face (H.ρ.fdart c.d₀ 0).symm := by
    rw [← hP1, H.ρ.face_fdart]
  -- vertex identities
  have eF1a : H.ρ.fvert (c.dart ⟨1, m1⟩) 1 = H.ρ.fvert c.d₀ 0 := by
    have h := H.ρ.snd_fdart (c.dart ⟨1, m1⟩) 0
    rw [hP1] at h
    exact h.symm
  have eF1b : H.ρ.fvert (c.dart ⟨1, m1⟩) 0 = H.ρ.fvert c.d₀ 1 := by
    show (H.ρ.fdart (c.dart ⟨1, m1⟩) 0).fst = _
    rw [hP1]
    exact H.ρ.snd_fdart c.d₀ 0
  have eF0 : H.ρ.fvert (c.dart ⟨0, m0⟩) 0 = H.ρ.fvert c.d₀ 2 := by
    show (H.ρ.fdart (c.dart ⟨0, m0⟩) 0).fst = _
    rw [hP0]
    exact H.ρ.snd_fdart c.d₀ 1
  have eF0b : H.ρ.fvert (c.dart ⟨0, m0⟩) 1 = H.ρ.fvert c.d₀ 1 := by
    have h := H.ρ.snd_fdart (c.dart ⟨0, m0⟩) 0
    rw [hP0] at h
    exact h.symm
  -- `p` is not on `F1` (the faces `f`, `F1` of the path edge `2 1` meet only in `2, 1`)
  have hpF1 : H.ρ.fvert c.d₀ (H.ρ.faceLen f - 1) ∉ H.ρ.faceVerts (H.ρ.face (c.dart ⟨1, m1⟩)) := by
    intro hq
    have hn' : H.ρ.face (H.ρ.fdart c.d₀ 0) ∉ H.exc ∨ H.ρ.face (H.ρ.fdart c.d₀ 0).symm ∉ H.exc := by
      right
      rw [← hF1]
      exact H.normal_of_faceLen_le (by rw [l1]; norm_num)
    have hx1 : H.ρ.fvert c.d₀ (H.ρ.faceLen f - 1) ∈ H.ρ.faceVerts (H.ρ.face (H.ρ.fdart c.d₀ 0)) := by
      rw [H.ρ.face_fdart]
      exact hmemf _
    have hx2 : H.ρ.fvert c.d₀ (H.ρ.faceLen f - 1) ∈ H.ρ.faceVerts (H.ρ.face (H.ρ.fdart c.d₀ 0).symm) := by
      rw [← hF1]
      exact hq
    rcases H.common_vertex_two_faces (H.ρ.fdart c.d₀ 0) hn' hx1 hx2 with h | h
    · exact ne_fvert c.d₀ _ hfL (by omega) (by omega) (by omega) h
    · exact ne_fvert c.d₀ _ hfL (by omega) (by omega) (by omega) (h.trans (H.ρ.snd_fdart c.d₀ 0))
  -- the star at the path start 2: neighbours `1`, `4`, `p`
  have nadj : ∀ x, x ≠ H.ρ.fvert c.d₀ 1 → x ≠ H.ρ.fvert (c.dart ⟨1, m1⟩) 2 →
      x ≠ H.ρ.fvert c.d₀ (H.ρ.faceLen f - 1) → ¬ G.Adj x (H.ρ.fvert c.d₀ 0) := by
    intro x h0 h1 h2
    refine not_adj_of_star H c.d₀ x ?_ ?_ ?_
    · rw [show c.d₀.snd = H.ρ.fvert c.d₀ 1 from H.ρ.snd_fdart c.d₀ 0]
      exact h0
    · rw [r0, H.ρ.snd_fdart]
      exact h1
    · rw [rr0]
      exact h2
  have hy0 : H.ρ.fvert c.d₀ 0 ∈ H.ρ.faceVerts (H.ρ.face (H.ρ.fdart c.d₀ (H.ρ.faceLen f - 1)).symm) := by
    have h := hmemE 0
    rw [v0] at h
    exact h
  have hy0F1 : H.ρ.fvert c.d₀ 0 ∈ H.ρ.faceVerts (H.ρ.face (c.dart ⟨1, m1⟩)) := by
    rw [← eF1a]
    exact H.ρ.fvert_mem_faceVerts_ex _ _
  -- the old vertices off `X`
  have off1 : H.ρ.fvert c.d₀ 1 ∉ H.ρ.faceVerts (H.ρ.face (H.ρ.fdart c.d₀ (H.ρ.faceLen f - 1)).symm) := by
    have h : (H.ρ.fdart c.d₀ 0).snd ∉ H.ρ.faceVerts (H.ρ.face (H.ρ.fdart c.d₀ (H.ρ.faceLen f - 1)).symm) :=
      not_mem_of_edge H _ hEn (H.ρ.fdart c.d₀ 0).symm
        (by show H.ρ.fvert c.d₀ 0 ∈ _; exact hy0)
        (by rw [← hF1]; exact hEF1)
        (by rw [SimpleGraph.Dart.symm_symm, H.ρ.face_fdart, c.face_d₀]; exact hEf)
    rw [H.ρ.snd_fdart] at h
    exact h
  have off0 : H.ρ.fvert c.d₀ 2 ∉ H.ρ.faceVerts (H.ρ.face (H.ρ.fdart c.d₀ (H.ρ.faceLen f - 1)).symm) := by
    refine not_mem_of_nonadj H _ (H.ρ.face c.d₀) (by rw [c.face_d₀]; exact hEf) hEn (H.ρ.fvert c.d₀ 2)
      (H.ρ.fvert c.d₀ 0) (ne_fvert c.d₀ _ hfL (by omega) (by omega) (by norm_num)) hy0 (hmemf 2) (hmemf 0) ?_
    refine nadj (H.ρ.fvert c.d₀ 2) (ne_fvert c.d₀ _ hfL (by omega) (by omega) (by norm_num)) ?_
      (ne_fvert c.d₀ _ hfL (by omega) (by omega) (by omega))
    rw [← eF0]
    exact fvert_tv_ne c 0 1 m0 m1 0 2 (by omega) (by omega) (by rw [hT]; decide)
  have offF : ∀ k, H.ρ.fvert (c.dart ⟨1, m1⟩) k ≠ H.ρ.fvert c.d₀ 0 →
      H.ρ.fvert (c.dart ⟨1, m1⟩) k ≠ H.ρ.fvert c.d₀ 1 →
      H.ρ.fvert (c.dart ⟨1, m1⟩) k ≠ H.ρ.fvert (c.dart ⟨1, m1⟩) 2 →
      H.ρ.fvert (c.dart ⟨1, m1⟩) k ∉ H.ρ.faceVerts (H.ρ.face (H.ρ.fdart c.d₀ (H.ρ.faceLen f - 1)).symm) := by
    intro k hk0 hk1 hk2
    refine not_mem_of_nonadj H _ _ hEF1 hEn (H.ρ.fvert (c.dart ⟨1, m1⟩) k) (H.ρ.fvert c.d₀ 0) hk0 hy0
      (H.ρ.fvert_mem_faceVerts_ex _ _) hy0F1 ?_
    refine nadj (H.ρ.fvert (c.dart ⟨1, m1⟩) k) hk1 hk2 ?_
    intro hq
    exact hpF1 (by rw [← hq]; exact H.ρ.fvert_mem_faceVerts_ex _ _)
  have off3 : H.ρ.fvert (c.dart ⟨1, m1⟩) 5 ∉
      H.ρ.faceVerts (H.ρ.face (H.ρ.fdart c.d₀ (H.ρ.faceLen f - 1)).symm) :=
    offF 5 (by rw [← eF1a]; exact fvert_tv_ne c 1 1 m1 m1 5 1 (by omega) (by omega) (by rw [hT]; decide))
      (by rw [← eF1b]; exact fvert_tv_ne c 1 1 m1 m1 5 0 (by omega) (by omega) (by rw [hT]; decide))
      (fvert_tv_ne c 1 1 m1 m1 5 2 (by omega) (by omega) (by rw [hT]; decide))
  have off5 : H.ρ.fvert (c.dart ⟨1, m1⟩) 3 ∉
      H.ρ.faceVerts (H.ρ.face (H.ρ.fdart c.d₀ (H.ρ.faceLen f - 1)).symm) :=
    offF 3 (by rw [← eF1a]; exact fvert_tv_ne c 1 1 m1 m1 3 1 (by omega) (by omega) (by rw [hT]; decide))
      (by rw [← eF1b]; exact fvert_tv_ne c 1 1 m1 m1 3 0 (by omega) (by omega) (by rw [hT]; decide))
      (fvert_tv_ne c 1 1 m1 m1 3 2 (by omega) (by omega) (by rw [hT]; decide))
  have off6 : H.ρ.fvert (c.dart ⟨1, m1⟩) 4 ∉
      H.ρ.faceVerts (H.ρ.face (H.ρ.fdart c.d₀ (H.ρ.faceLen f - 1)).symm) :=
    offF 4 (by rw [← eF1a]; exact fvert_tv_ne c 1 1 m1 m1 4 1 (by omega) (by omega) (by rw [hT]; decide))
      (by rw [← eF1b]; exact fvert_tv_ne c 1 1 m1 m1 4 0 (by omega) (by omega) (by rw [hT]; decide))
      (fvert_tv_ne c 1 1 m1 m1 4 2 (by omega) (by omega) (by rw [hT]; decide))
  -- the new labels `3, 8, 9` of `hk12.mirror` at the positions `1, 2, 3` of `X`
  have hpos : ∀ a < (Tree.tdxKeyT 12 true).n,
      c.T.n ≤ [0, 1, 2, 107, 3, 4, 5, 6, 107, 107].getD a c.T.n →
      1 ≤ [0, 0, 0, 1, 0, 0, 0, 0, 2, 3].getD a 0 ∧ [0, 0, 0, 1, 0, 0, 0, 0, 2, 3].getD a 0 < 4 := by
    rw [hT]; decide
  have hno : ∀ a < (Tree.tdxKeyT 12 true).n,
      c.T.n ≤ [0, 1, 2, 107, 3, 4, 5, 6, 107, 107].getD a c.T.n → ∀ v : Fin c.T.n,
        c.φ v ≠ H.ρ.fvert (H.ρ.fdart c.d₀ (H.ρ.faceLen f - 1)).symm
          ([0, 0, 0, 1, 0, 0, 0, 0, 2, 3].getD a 0) := by
    intro a ha hna v
    obtain ⟨h1, h4⟩ := hpos a ha hna
    obtain ⟨v, hv⟩ := v
    have hv7 : v < 7 := by omega
    have hpE : ∀ j, (j = 0 ∨ j = 4) → ∀ k, H.ρ.fvert (H.ρ.fdart c.d₀ (H.ρ.faceLen f - 1)).symm j = k →
        k ≠ H.ρ.fvert (H.ρ.fdart c.d₀ (H.ρ.faceLen f - 1)).symm ([0, 0, 0, 1, 0, 0, 0, 0, 2, 3].getD a 0) := by
      intro j hj k hk
      rw [← hk]
      exact ne_fvert _ 5 hE5 (by omega) (by omega) (by omega)
    have hoff : ∀ k, k ∉ H.ρ.faceVerts (H.ρ.face (H.ρ.fdart c.d₀ (H.ρ.faceLen f - 1)).symm) →
        k ≠ H.ρ.fvert (H.ρ.fdart c.d₀ (H.ρ.faceLen f - 1)).symm ([0, 0, 0, 1, 0, 0, 0, 0, 2, 3].getD a 0) :=
      fun k hk h => hk (by rw [h]; exact hmemE _)
    interval_cases v
    · exact hoff _ (by rw [← fvert_tv_nat c 0 m0 0 ⟨0, hv⟩ 0 rfl (by rw [hT]; decide), eF0]; exact off0)
    · exact hoff _ (by rw [← fvert_tv_nat c 0 m0 1 ⟨1, hv⟩ 1 rfl (by rw [hT]; decide), eF0b]; exact off1)
    · exact hpE 0 (Or.inl rfl) _
        (v0.trans (eF1a.symm.trans (fvert_tv_nat c 1 m1 1 ⟨2, hv⟩ 2 rfl (by rw [hT]; decide))))
    · exact hoff _ (by rw [← fvert_tv_nat c 1 m1 5 ⟨3, hv⟩ 3 rfl (by rw [hT]; decide)]; exact off3)
    · exact hpE 4 (Or.inr rfl) _ (v4.trans (fvert_tv_nat c 1 m1 2 ⟨4, hv⟩ 4 rfl (by rw [hT]; decide)))
    · exact hoff _ (by rw [← fvert_tv_nat c 1 m1 3 ⟨5, hv⟩ 5 rfl (by rw [hT]; decide)]; exact off5)
    · exact hoff _ (by rw [← fvert_tv_nat c 1 m1 4 ⟨6, hv⟩ 6 rfl (by rw [hT]; decide)]; exact off6)
  have hm2 : ∀ m' < (Tree.tdxKeyT 12 true).faces.length,
      c.T.faces.length ≤ [0, 1, 103].getD m' c.T.faces.length → m' = 2 := by
    rw [hT]; decide
  have hpath : ∀ i < (Tree.tdxKeyT 12 true).path.length,
      phiI c [0, 1, 2, 107, 3, 4, 5, 6, 107, 107]
        (fun l => H.ρ.fvert (H.ρ.fdart c.d₀ (H.ρ.faceLen f - 1)).symm ([0, 0, 0, 1, 0, 0, 0, 0, 2, 3].getD l 0))
        (pathLab (Tree.tdxKeyT 12 true) i) = H.ρ.fvert (H.ρ.fdart c.d₀ (H.ρ.faceLen f - 1)) i := by
    refine rel_path_start c hn1 _ _ _ ?_ (by rw [hT]; decide)
    rw [show pathLab (Tree.tdxKeyT 12 true) 0 = 3 from by decide, phiI_new c _ _ 3 (by rw [hT]; decide)]
    exact v1
  obtain ⟨c', hT', hd', hfs⟩ := cluster_rel H c (Tree.tdxKeyT 12 true)
    (tdx_keyT_mem_t (by norm_num) (by norm_num))
    [0, 1, 2, 107, 3, 4, 5, 6, 107, 107] [0, 1, 103] [0, 0, 0]
    (fun l => H.ρ.fvert (H.ρ.fdart c.d₀ (H.ρ.faceLen f - 1)).symm ([0, 0, 0, 1, 0, 0, 0, 0, 2, 3].getD l 0))
    (fun _ => H.ρ.fdart (H.ρ.fdart c.d₀ (H.ρ.faceLen f - 1)).symm 0) (H.ρ.fdart c.d₀ (H.ρ.faceLen f - 1))
    (by rw [H.ρ.face_fdart, c.face_d₀]) (by rw [hT]; decide)
    (injN_face c _ _ 5 hE5 _ _ (fun a ha hna => by have := (hpos a ha hna).2; omega) (by rw [hT]; decide) hno)
    hpath (by rw [hT]; decide +kernel)
    (fun m' _ _ h => hEf (by
      have h' : H.ρ.face (H.ρ.fdart (H.ρ.fdart c.d₀ (H.ρ.faceLen f - 1)).symm 0) = f := h
      rwa [H.ρ.face_fdart] at h'))
    (fun m' hm' hn => by
      rw [hm2 m' hm' hn]
      show H.ρ.faceLen (H.ρ.face (H.ρ.fdart (H.ρ.fdart c.d₀ (H.ρ.faceLen f - 1)).symm 0)) =
        faceLenOf (Tree.tdxKeyT 12 true) 2
      rw [H.ρ.face_fdart, hE5]
      decide)
    (fun m' hm' hn => by
      rw [hm2 m' hm' hn]
      refine newface_vert c _ _ 5 hE5 _ 0 _ 2 (by rw [hT]; decide) ?_
      intro i hi hold
      have hi5 : i < 5 := by
        have e : faceLenOf (Tree.tdxKeyT 12 true) 2 = 5 := by decide
        omega
      interval_cases i
      · rw [phiI_of_tv c _ _ _ 1 1 m1 (by rw [hT]; decide)]
        exact v0.trans eF1a.symm
      · exact absurd hold (by rw [hT]; decide)
      · exact absurd hold (by rw [hT]; decide)
      · exact absurd hold (by rw [hT]; decide)
      · rw [phiI_of_tv c _ _ _ 1 2 m1 (by rw [hT]; decide)]
        exact v4)
  refine ⟨c', hT', hd', rel_faceSet_sub c c' _ [0, 1, 103] [0, 0, 0] _ hfs (by rw [hT]; decide), ?_⟩
  refine (hfs _).2 ⟨2, by decide, ?_⟩
  rw [dartI_new c _ _ _ 2 (by rw [hT]; decide)]
  show H.ρ.face (H.ρ.fdart (H.ρ.fdart c.d₀ (H.ρ.faceLen f - 1)).symm 0) =
    H.ρ.face (H.ρ.fdart c.d₀ (H.ρ.faceLen f - 1)).symm
  rfl

end Erdos64.Planar.Top.R10F.Max9

end

#print axioms Erdos64.Planar.Top.R10F.Max9.x12t_cl
