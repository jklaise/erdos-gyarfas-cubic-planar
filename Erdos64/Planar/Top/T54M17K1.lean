/-
Erdős Problem 64 for cubic planar graphs: a key-1 cluster of `Π_f` has no 5-face flank (agent T54M, 2026-12-10).
-/
module

public import Erdos64.Planar.Top.T54MExt
public import Erdos64.Planar.Top.T54MK10E
public import Erdos64.Planar.Top.T54MK16

/-!
# Key 1: no 5-face flank (`k1_no5`)

Labels of `hk01`: `F0 = [2,1,0]` (apex `2`), path `0,1`. The flanks are the faces across the edges of `f` before and
after the path.
* Flank after the path (`nbr c.d₀ 1`) of length 5: the cluster plus this face is a cluster of type `hk02` (`(3,5)`,
  `F0 = [3,1,0]`, `F1 = [3,5,4,2,1]`, path `0,1,2`) with the same `d₀` (`k1f_after`).
* Flank before the path (`nbr c.d₀ (|f| - 1)`) of length 5: the cluster plus this face is a cluster of type
  `hk02.mirror` (`F0 = [0,1,3]`, `F1 = [1,2,4,5,3]`, path `2,1,0`) with `d₀` one step back (`k1f_before`).
Both contradict `c ∈ Π_f` (`rel_ext_false`). Of the old vertices, only the end of the path that is not on the 5-face
is off it (`not_mem_of_edge`: its edge to the other path vertex lies on `f` and on the 3-face). The mirror
orientation of key 1 is a relabelling of the plain one (`k1_iso`, by `rel_iso`).
-/

@[expose] public section

namespace Erdos64.Planar.Top.T54M

open SimpleGraph Finset HK.S5 HK.S3 Top.Brg L72

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **Key 1 (plain): the flank after the path is not a 5-face.** -/
theorem k1f_after (H : HK.HKData G) {f : H.ρ.Face} (c : Cluster H f) (hc : c ∈ PiF H f)
    (h11 : 11 ≤ H.ρ.faceLen f) (hT : c.T = Tree.tdxKeyT 1 false) :
    H.ρ.faceLen (H.ρ.nbr c.d₀ 1) ≠ 5 := by
  intro hX5
  have hl : c.T.faces.length = 1 := by rw [hT]; decide
  have hpl : c.T.path.length = 2 := by rw [hT]; decide
  have hn3 : c.T.n = 3 := by rw [hT]; decide
  have m0 : 0 < c.T.faces.length := by omega
  have L0 : (c.T.faces.getD 0 []).length = 3 := by rw [hT]; decide
  have l0 : H.ρ.faceLen (H.ρ.face (c.dart ⟨0, m0⟩)) = 3 := by rw [L72.face_len_tv c 0 m0, L0]
  -- the dart of the 3-face on the path edge
  have hP : H.ρ.fdart (c.dart ⟨0, m0⟩) 1 = (H.ρ.fdart c.d₀ 0).symm :=
    L72.path_dart_symm c 0 m0 1 0 (by omega) (by rw [hT]; decide) (by rw [hT]; decide)
  have vt1 : H.ρ.fvert (c.dart ⟨0, m0⟩) 1 = H.ρ.fvert c.d₀ 1 := by
    show (H.ρ.fdart (c.dart ⟨0, m0⟩) 1).fst = _
    rw [hP]
    exact H.ρ.snd_fdart c.d₀ 0
  have vt2 : H.ρ.fvert (c.dart ⟨0, m0⟩) 2 = H.ρ.fvert c.d₀ 0 := by
    have h := H.ρ.snd_fdart (c.dart ⟨0, m0⟩) 1
    rw [hP] at h
    exact h.symm
  -- the rotation at the path vertex 1
  have ra : H.ρ.rot (H.ρ.fdart c.d₀ 0).symm = H.ρ.fdart c.d₀ 1 := k10e_rot_fdart_symm H c.d₀ 0
  have rb : H.ρ.rot (H.ρ.fdart (c.dart ⟨0, m0⟩) 0).symm = H.ρ.fdart (c.dart ⟨0, m0⟩) 1 :=
    k10e_rot_fdart_symm H _ 0
  have e0 : H.ρ.rot (H.ρ.fdart c.d₀ 1) = (H.ρ.fdart (c.dart ⟨0, m0⟩) 0).symm := by
    rw [← ra, ← hP, ← rb, H.ρ.rot_rot_rot H.cubic]
  -- the walk along the 5-face `X` from `E = p2 → p1`
  have s0 : H.ρ.facePerm (H.ρ.fdart c.d₀ 1).symm = (H.ρ.fdart (c.dart ⟨0, m0⟩) 0).symm := by
    rw [H.ρ.facePerm_apply, SimpleGraph.Dart.symm_symm, e0]
  have f1 : H.ρ.fdart (H.ρ.fdart c.d₀ 1).symm (0 + 1) = (H.ρ.fdart (c.dart ⟨0, m0⟩) 0).symm := by
    rw [H.ρ.fdart_succ _ 0, H.ρ.fdart_zero (H.ρ.fdart c.d₀ 1).symm, s0]
  have hE5 : H.ρ.faceLen (H.ρ.face (H.ρ.fdart c.d₀ 1).symm) = 5 := hX5
  have hEn : H.ρ.face (H.ρ.fdart c.d₀ 1).symm ∉ H.exc := H.normal_of_faceLen_le (by rw [hE5]; norm_num)
  have v0 : H.ρ.fvert (H.ρ.fdart c.d₀ 1).symm 0 = H.ρ.fvert c.d₀ 2 := H.ρ.fvert_symm_zero c.d₀ 1
  have v1 : H.ρ.fvert (H.ρ.fdart c.d₀ 1).symm 1 = H.ρ.fvert c.d₀ 1 := H.ρ.fvert_symm_one c.d₀ 1
  have v2 : H.ρ.fvert (H.ρ.fdart c.d₀ 1).symm 2 = H.ρ.fvert (c.dart ⟨0, m0⟩) 0 := by
    have h := H.ρ.snd_fdart (H.ρ.fdart c.d₀ 1).symm (0 + 1)
    rw [f1] at h
    exact h.symm
  have hmemE : ∀ j, H.ρ.fvert (H.ρ.fdart c.d₀ 1).symm j ∈ H.ρ.faceVerts (H.ρ.face (H.ρ.fdart c.d₀ 1).symm) :=
    fun j => H.ρ.fvert_mem_faceVerts_ex _ j
  have hEf : H.ρ.face (H.ρ.fdart c.d₀ 1).symm ≠ f := by
    intro h
    have h' := congrArg H.ρ.faceLen h
    rw [hE5] at h'
    omega
  -- the path vertex 0 is not on `X` (the edge `0 1` lies on `f` and on the 3-face)
  have off0 : H.ρ.fvert c.d₀ 0 ∉ H.ρ.faceVerts (H.ρ.face (H.ρ.fdart c.d₀ 1).symm) := by
    refine not_mem_of_edge H _ hEn (H.ρ.fdart c.d₀ 0) ?_ ?_ ?_
    · have h := hmemE 1
      rw [v1] at h
      rw [H.ρ.snd_fdart]
      exact h
    · rw [H.ρ.face_fdart, c.face_d₀]
      exact hEf
    · rw [← hP, H.ρ.face_fdart]
      intro h
      have h' := congrArg H.ρ.faceLen h
      rw [hE5, l0] at h'
      omega
  -- the extension to `hk02`
  have hpos : ∀ a < (Tree.tdxKeyT 2 false).n, c.T.n ≤ [0, 1, 100, 2, 100, 100].getD a c.T.n →
      ([0, 0, 0, 0, 4, 3].getD a 0 = 0 ∨ 3 ≤ [0, 0, 0, 0, 4, 3].getD a 0) ∧ [0, 0, 0, 0, 4, 3].getD a 0 < 5 := by
    rw [hT]; decide
  have hno : ∀ a < (Tree.tdxKeyT 2 false).n, c.T.n ≤ [0, 1, 100, 2, 100, 100].getD a c.T.n → ∀ v : Fin c.T.n,
      c.φ v ≠ H.ρ.fvert (H.ρ.fdart c.d₀ 1).symm ([0, 0, 0, 0, 4, 3].getD a 0) := by
    intro a ha hna v
    obtain ⟨h03, h5⟩ := hpos a ha hna
    obtain ⟨v, hv⟩ := v
    have hv3 : v < 3 := by omega
    have hpE : ∀ j, 1 ≤ j → j < 3 → ∀ k, H.ρ.fvert (H.ρ.fdart c.d₀ 1).symm j = k →
        k ≠ H.ρ.fvert (H.ρ.fdart c.d₀ 1).symm ([0, 0, 0, 0, 4, 3].getD a 0) := by
      intro j hj1 hj3 k hk
      rw [← hk]
      exact ne_fvert _ 5 hE5 (by omega) h5 (by omega)
    have hoff : ∀ k, k ∉ H.ρ.faceVerts (H.ρ.face (H.ρ.fdart c.d₀ 1).symm) →
        k ≠ H.ρ.fvert (H.ρ.fdart c.d₀ 1).symm ([0, 0, 0, 0, 4, 3].getD a 0) :=
      fun k hk h => hk (by rw [h]; exact hmemE _)
    interval_cases v
    · exact hoff _ (by rw [← fvert_tv_nat c 0 m0 2 ⟨0, hv⟩ 0 rfl (by rw [hT]; decide), vt2]; exact off0)
    · exact hpE 1 le_rfl (by norm_num) _
        (v1.trans (vt1.symm.trans (fvert_tv_nat c 0 m0 1 ⟨1, hv⟩ 1 rfl (by rw [hT]; decide))))
    · exact hpE 2 (by norm_num) (by norm_num) _
        (v2.trans (fvert_tv_nat c 0 m0 0 ⟨2, hv⟩ 2 rfl (by rw [hT]; decide)))
  have hm1 : ∀ m' < (Tree.tdxKeyT 2 false).faces.length,
      c.T.faces.length ≤ [0, 1].getD m' c.T.faces.length → m' = 1 := by
    rw [hT]; decide
  refine rel_ext_false H c hc (Tree.tdxKeyT 2 false) (tdx_keyT_mem_f (by norm_num) (by norm_num))
    [0, 1, 100, 2, 100, 100] [0, 1] [0, 0]
    (fun l => H.ρ.fvert (H.ρ.fdart c.d₀ 1).symm ([0, 0, 0, 0, 4, 3].getD l 0))
    (fun _ => H.ρ.fdart (H.ρ.fdart c.d₀ 1).symm 2) c.d₀ c.face_d₀ (by rw [hT]; decide)
    (injN_face c _ _ 5 hE5 _ _ (fun a ha hna => (hpos a ha hna).2) (by rw [hT]; decide) hno)
    (rel_path_end c _ _ _ ?_ (by rw [hT]; decide) (by rw [hT]; decide)) (by rw [hT]; decide +kernel)
    (fun m' _ _ h => hEf (by
      have h' : H.ρ.face (H.ρ.fdart (H.ρ.fdart c.d₀ 1).symm 2) = f := h
      rwa [H.ρ.face_fdart] at h'))
    (fun m' hm' hn => by
      rw [hm1 m' hm' hn]
      show H.ρ.faceLen (H.ρ.face (H.ρ.fdart (H.ρ.fdart c.d₀ 1).symm 2)) = faceLenOf (Tree.tdxKeyT 2 false) 1
      rw [H.ρ.face_fdart, hE5]
      decide)
    (fun m' hm' hn => by
      rw [hm1 m' hm' hn]
      refine newface_vert c _ _ 5 hE5 _ 2 _ 1 (by rw [hT]; decide) ?_
      intro i hi hold
      have hi5 : i < 5 := by
        have e : faceLenOf (Tree.tdxKeyT 2 false) 1 = 5 := by decide
        omega
      interval_cases i
      · rw [phiI_of_tv c _ _ _ 0 0 m0 (by rw [hT]; decide)]
        exact v2
      · exact absurd hold (by rw [hT]; decide)
      · exact absurd hold (by rw [hT]; decide)
      · exact absurd hold (by rw [hT]; decide)
      · rw [phiI_of_tv c _ _ _ 0 1 m0 (by rw [hT]; decide)]
        exact v1.trans vt1.symm)
    (by rw [hT]; decide) 1 (by decide) (by rw [hT]; decide)
    (not_mem_faceSet_len c (H.ρ.face (H.ρ.fdart (H.ρ.fdart c.d₀ 1).symm 2))
      (by rw [H.ρ.face_fdart, hE5, hT]; decide))
  -- the last path vertex of `hk02` is the vertex of `f` after the path
  rw [hpl, show pathLab (Tree.tdxKeyT 2 false) 2 = 2 from by decide, phiI_new c _ _ 2 (by rw [hT]; decide)]
  exact v0

/-- **Key 1 (plain): the flank before the path is not a 5-face.** -/
theorem k1f_before (H : HK.HKData G) {f : H.ρ.Face} (c : Cluster H f) (hc : c ∈ PiF H f)
    (h11 : 11 ≤ H.ρ.faceLen f) (hT : c.T = Tree.tdxKeyT 1 false) :
    H.ρ.faceLen (H.ρ.nbr c.d₀ (H.ρ.faceLen f - 1)) ≠ 5 := by
  intro hX5
  have hl : c.T.faces.length = 1 := by rw [hT]; decide
  have hpl : c.T.path.length = 2 := by rw [hT]; decide
  have hn3 : c.T.n = 3 := by rw [hT]; decide
  have m0 : 0 < c.T.faces.length := by omega
  have L0 : (c.T.faces.getD 0 []).length = 3 := by rw [hT]; decide
  have l0 : H.ρ.faceLen (H.ρ.face (c.dart ⟨0, m0⟩)) = 3 := by rw [L72.face_len_tv c 0 m0, L0]
  -- the dart of the 3-face on the path edge
  have hP : H.ρ.fdart (c.dart ⟨0, m0⟩) 1 = (H.ρ.fdart c.d₀ 0).symm :=
    L72.path_dart_symm c 0 m0 1 0 (by omega) (by rw [hT]; decide) (by rw [hT]; decide)
  -- the dart of `f` before the path
  have hn1 : 1 ≤ H.ρ.faceLen f := by omega
  have hper : H.ρ.fdart c.d₀ (H.ρ.faceLen f - 1 + 1) = c.d₀ := by
    have h := H.ρ.fdart_add_faceLen c.d₀ 0
    rw [c.face_d₀, H.ρ.fdart_zero, Nat.zero_add] at h
    rw [Nat.sub_add_cancel hn1]
    exact h
  have hD : H.ρ.rot (H.ρ.fdart c.d₀ (H.ρ.faceLen f - 1)).symm = c.d₀ := by
    rw [k10e_rot_fdart_symm H, hper]
  -- the rotation at the path vertex 0
  have r0 : H.ρ.rot c.d₀ = H.ρ.fdart (c.dart ⟨0, m0⟩) 2 := by
    have h := k10e_rot_fdart_symm H (c.dart ⟨0, m0⟩) 1
    rw [hP, SimpleGraph.Dart.symm_symm] at h
    exact h
  have e1 : H.ρ.rot (H.ρ.fdart (c.dart ⟨0, m0⟩) 2) = (H.ρ.fdart c.d₀ (H.ρ.faceLen f - 1)).symm := by
    have h : H.ρ.rot (H.ρ.rot (H.ρ.rot (H.ρ.fdart c.d₀ (H.ρ.faceLen f - 1)).symm)) =
        H.ρ.rot (H.ρ.fdart (c.dart ⟨0, m0⟩) 2) := by
      rw [hD, r0]
    rw [H.ρ.rot_rot_rot H.cubic] at h
    exact h.symm
  -- the walk along the 5-face `X` from `x = apex → p0`
  have s1 : H.ρ.facePerm (H.ρ.fdart (c.dart ⟨0, m0⟩) 2).symm =
      (H.ρ.fdart c.d₀ (H.ρ.faceLen f - 1)).symm := by
    rw [H.ρ.facePerm_apply, SimpleGraph.Dart.symm_symm, e1]
  have f1 : H.ρ.fdart (H.ρ.fdart (c.dart ⟨0, m0⟩) 2).symm (0 + 1) =
      (H.ρ.fdart c.d₀ (H.ρ.faceLen f - 1)).symm := by
    rw [H.ρ.fdart_succ _ 0, H.ρ.fdart_zero (H.ρ.fdart (c.dart ⟨0, m0⟩) 2).symm, s1]
  have hXx : H.ρ.nbr c.d₀ (H.ρ.faceLen f - 1) = H.ρ.face (H.ρ.fdart (c.dart ⟨0, m0⟩) 2).symm := by
    show H.ρ.face (H.ρ.fdart c.d₀ (H.ρ.faceLen f - 1)).symm = _
    rw [← s1, H.ρ.face_facePerm]
  have hx5 : H.ρ.faceLen (H.ρ.face (H.ρ.fdart (c.dart ⟨0, m0⟩) 2).symm) = 5 := by
    rw [← hXx]
    exact hX5
  have hxn : H.ρ.face (H.ρ.fdart (c.dart ⟨0, m0⟩) 2).symm ∉ H.exc :=
    H.normal_of_faceLen_le (by rw [hx5]; norm_num)
  have w0 : H.ρ.fvert (H.ρ.fdart (c.dart ⟨0, m0⟩) 2).symm 0 = H.ρ.fvert (c.dart ⟨0, m0⟩) 0 := by
    rw [H.ρ.fvert_symm_zero]
    have h := H.ρ.fvert_add_faceLen (c.dart ⟨0, m0⟩) 0
    rw [l0, Nat.zero_add] at h
    exact h
  have w1 : H.ρ.fvert (H.ρ.fdart (c.dart ⟨0, m0⟩) 2).symm 1 = H.ρ.fvert (c.dart ⟨0, m0⟩) 2 :=
    H.ρ.fvert_symm_one _ 2
  have w2 : H.ρ.fvert (H.ρ.fdart (c.dart ⟨0, m0⟩) 2).symm 2 = H.ρ.fvert c.d₀ (H.ρ.faceLen f - 1) := by
    have h := H.ρ.snd_fdart (H.ρ.fdart (c.dart ⟨0, m0⟩) 2).symm (0 + 1)
    rw [f1] at h
    exact h.symm
  have hmemx : ∀ j, H.ρ.fvert (H.ρ.fdart (c.dart ⟨0, m0⟩) 2).symm j ∈
      H.ρ.faceVerts (H.ρ.face (H.ρ.fdart (c.dart ⟨0, m0⟩) 2).symm) := fun j => H.ρ.fvert_mem_faceVerts_ex _ j
  have hxf : H.ρ.face (H.ρ.fdart (c.dart ⟨0, m0⟩) 2).symm ≠ f := by
    intro h
    have h' := congrArg H.ρ.faceLen h
    rw [hx5] at h'
    omega
  -- the path vertex 1 is not on `X` (the edge `1 0` lies on the 3-face and on `f`)
  have off1 : H.ρ.fvert (c.dart ⟨0, m0⟩) 1 ∉ H.ρ.faceVerts (H.ρ.face (H.ρ.fdart (c.dart ⟨0, m0⟩) 2).symm) := by
    refine not_mem_of_edge H _ hxn (H.ρ.fdart (c.dart ⟨0, m0⟩) 1) ?_ ?_ ?_
    · have h := hmemx 1
      rw [w1] at h
      rw [H.ρ.snd_fdart]
      exact h
    · rw [H.ρ.face_fdart]
      intro h
      have h' := congrArg H.ρ.faceLen h
      rw [hx5, l0] at h'
      omega
    · rw [hP, SimpleGraph.Dart.symm_symm, H.ρ.face_fdart, c.face_d₀]
      exact hxf
  -- the extension to `hk02.mirror`
  have hpos : ∀ a < (Tree.tdxKeyT 2 true).n, c.T.n ≤ [1, 0, 100, 2, 100, 100].getD a c.T.n →
      2 ≤ [0, 0, 2, 0, 3, 4].getD a 0 ∧ [0, 0, 2, 0, 3, 4].getD a 0 < 5 := by
    rw [hT]; decide
  have hno : ∀ a < (Tree.tdxKeyT 2 true).n, c.T.n ≤ [1, 0, 100, 2, 100, 100].getD a c.T.n → ∀ v : Fin c.T.n,
      c.φ v ≠ H.ρ.fvert (H.ρ.fdart (c.dart ⟨0, m0⟩) 2).symm ([0, 0, 2, 0, 3, 4].getD a 0) := by
    intro a ha hna v
    obtain ⟨h2, h5⟩ := hpos a ha hna
    obtain ⟨v, hv⟩ := v
    have hv3 : v < 3 := by omega
    have hpX : ∀ j, j < 2 → ∀ k, H.ρ.fvert (H.ρ.fdart (c.dart ⟨0, m0⟩) 2).symm j = k →
        k ≠ H.ρ.fvert (H.ρ.fdart (c.dart ⟨0, m0⟩) 2).symm ([0, 0, 2, 0, 3, 4].getD a 0) := by
      intro j hj k hk
      rw [← hk]
      exact ne_fvert _ 5 hx5 (by omega) h5 (by omega)
    have hoff : ∀ k, k ∉ H.ρ.faceVerts (H.ρ.face (H.ρ.fdart (c.dart ⟨0, m0⟩) 2).symm) →
        k ≠ H.ρ.fvert (H.ρ.fdart (c.dart ⟨0, m0⟩) 2).symm ([0, 0, 2, 0, 3, 4].getD a 0) :=
      fun k hk h => hk (by rw [h]; exact hmemx _)
    interval_cases v
    · exact hpX 1 (by norm_num) _ (w1.trans (fvert_tv_nat c 0 m0 2 ⟨0, hv⟩ 0 rfl (by rw [hT]; decide)))
    · exact hoff _ (by rw [← fvert_tv_nat c 0 m0 1 ⟨1, hv⟩ 1 rfl (by rw [hT]; decide)]; exact off1)
    · exact hpX 0 (by norm_num) _ (w0.trans (fvert_tv_nat c 0 m0 0 ⟨2, hv⟩ 2 rfl (by rw [hT]; decide)))
  have hm1 : ∀ m' < (Tree.tdxKeyT 2 true).faces.length,
      c.T.faces.length ≤ [0, 1].getD m' c.T.faces.length → m' = 1 := by
    rw [hT]; decide
  refine rel_ext_false H c hc (Tree.tdxKeyT 2 true) (tdx_keyT_mem_t (by norm_num) (by norm_num))
    [1, 0, 100, 2, 100, 100] [0, 1] [1, 0]
    (fun l => H.ρ.fvert (H.ρ.fdart (c.dart ⟨0, m0⟩) 2).symm ([0, 0, 2, 0, 3, 4].getD l 0))
    (fun _ => H.ρ.fdart (H.ρ.fdart (c.dart ⟨0, m0⟩) 2).symm 1) (H.ρ.fdart c.d₀ (H.ρ.faceLen f - 1))
    (by rw [H.ρ.face_fdart, c.face_d₀]) (by rw [hT]; decide)
    (injN_face c _ _ 5 hx5 _ _ (fun a ha hna => (hpos a ha hna).2) (by rw [hT]; decide) hno)
    (rel_path_start c hn1 _ _ _ ?_ (by rw [hT]; decide)) (by rw [hT]; decide +kernel)
    (fun m' _ _ h => hxf (by
      have h' : H.ρ.face (H.ρ.fdart (H.ρ.fdart (c.dart ⟨0, m0⟩) 2).symm 1) = f := h
      rwa [H.ρ.face_fdart] at h'))
    (fun m' hm' hn => by
      rw [hm1 m' hm' hn]
      show H.ρ.faceLen (H.ρ.face (H.ρ.fdart (H.ρ.fdart (c.dart ⟨0, m0⟩) 2).symm 1)) =
        faceLenOf (Tree.tdxKeyT 2 true) 1
      rw [H.ρ.face_fdart, hx5]
      decide)
    (fun m' hm' hn => by
      rw [hm1 m' hm' hn]
      refine newface_vert c _ _ 5 hx5 _ 1 _ 1 (by rw [hT]; decide) ?_
      intro i hi hold
      have hi5 : i < 5 := by
        have e : faceLenOf (Tree.tdxKeyT 2 true) 1 = 5 := by decide
        omega
      interval_cases i
      · rw [phiI_of_tv c _ _ _ 0 2 m0 (by rw [hT]; decide)]
        exact w1
      · exact absurd hold (by rw [hT]; decide)
      · exact absurd hold (by rw [hT]; decide)
      · exact absurd hold (by rw [hT]; decide)
      · rw [phiI_of_tv c _ _ _ 0 0 m0 (by rw [hT]; decide)]
        exact w0)
    (by rw [hT]; decide) 1 (by decide) (by rw [hT]; decide)
    (not_mem_faceSet_len c (H.ρ.face (H.ρ.fdart (H.ρ.fdart (c.dart ⟨0, m0⟩) 2).symm 1))
      (by rw [H.ρ.face_fdart, hx5, hT]; decide))
  -- the first path vertex of `hk02.mirror` is the vertex of `f` before the path
  rw [show pathLab (Tree.tdxKeyT 2 true) 0 = 2 from by decide, phiI_new c _ _ 2 (by rw [hT]; decide)]
  exact w2

/-- The mirror orientation of key 1 is a relabelling of the plain orientation (same face, same `d₀`). -/
theorem k1_iso (H : HK.HKData G) {f : H.ρ.Face} (c : Cluster H f) (hc : c ∈ PiF H f)
    (hT : c.T = Tree.tdxKeyT 1 true) :
    ∃ c' : Cluster H f, c'.T = Tree.tdxKeyT 1 false ∧ c'.d₀ = c.d₀ ∧ c' ∈ PiF H f :=
  rel_iso H c hc (Tree.tdxKeyT 1 false) (tdx_keyT_mem_f (by norm_num) (by norm_num)) [1, 0, 2] [0] [2]
    (by rw [hT]; decide) (by rw [hT]; decide) (by rw [hT]; decide) (by rw [hT]; decide)
    (by rw [hT]; decide +kernel) (by rw [hT]; decide)

/-- **Key 1: no 5-face flank.** A key-1 cluster of `Π_f` (`|f| ≥ 11`) has no 5-face across the edge of `f` before
or after its path. -/
theorem k1_no5 (H : HK.HKData G) {f : H.ρ.Face} (c : Cluster H f) (hc : c ∈ PiF H f)
    (h11 : 11 ≤ H.ρ.faceLen f) (m : Bool) (hT : c.T = Tree.tdxKeyT 1 m) :
    H.ρ.faceLen (H.ρ.nbr c.d₀ (H.ρ.faceLen f - 1)) ≠ 5 ∧ H.ρ.faceLen (H.ρ.nbr c.d₀ 1) ≠ 5 := by
  cases m with
  | false => exact ⟨k1f_before H c hc h11 hT, k1f_after H c hc h11 hT⟩
  | true =>
    obtain ⟨c', hT', hd, hc'⟩ := k1_iso H c hc hT
    rw [← hd]
    exact ⟨k1f_before H c' hc' h11 hT', k1f_after H c' hc' h11 hT'⟩

end Erdos64.Planar.Top.T54M

end

#print axioms Erdos64.Planar.Top.T54M.k1f_after
#print axioms Erdos64.Planar.Top.T54M.k1f_before
#print axioms Erdos64.Planar.Top.T54M.k1_iso
#print axioms Erdos64.Planar.Top.T54M.k1_no5
