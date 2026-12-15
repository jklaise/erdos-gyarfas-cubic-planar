/-
Erdős Problem 64 for cubic planar graphs: key 10 with Rule 4(b) and Rule 5(b) off at its end 3-row (local), at
every length `≥ 11` (agent T54M, 2026-12-03).
-/
module

public import Erdos64.Planar.Top.T54MV22
public import Erdos64.Planar.Top.T54MDriveY

/-!
# Key 10, the local part

Key 10 is `(6,3,6,5,3)`. At the end 3-row `T` (plain: row 4, `[12,5,4]`; mirror: row 0, `[4,5,12]`) the 5-neighbour
is the type face `R3` (`[10,13,12,4,3]`). A 3-face `g ≠ T` next to `R3` lies across one of its five edges: the
edge of `f` (no), the edge shared with `T` (`g = T`), the edge through the apex of `T` (then `g` meets `T`, so
`g = T`), the edge shared with the 6-row `R2` (no), or the edge `10 13`; there a 3-face makes the vertex sum
`5 + 3 + 6 = 6 + 2^3` at the type vertex 10 (`item22_two`). So Rule 4(b) is off (`k10f_r4`, `k10t_r4`); Rule 5(b) is
off by `k10f_r5`, `k10t_r5` (`T54MV22`). The driver Y then gives `chf ≤ 17/3` (`t54m_key10X`) and `chf ≤ 16/3` when the
face beyond the end 3-row is not a 9-face (`t54m_key10f_cls`, `t54m_key10t_cls`).
-/

@[expose] public section

namespace Erdos64.Planar.Top.T54M

open SimpleGraph Finset HK.S5 HK.S3 Top.Brg L72

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **Key 10, plain: Rule 4(b) is off at the row 4** when its neighbours are `(5, ≥ 10)`. -/
theorem k10f_r4 (H : HK.HKData G) {f : H.ρ.Face} (c : Cluster H f) (h11 : 11 ≤ H.ρ.faceLen f)
    (hT : c.T = Tree.tdxKeyT 10 false)
    (hcnd : (nz H (H.ρ.fdart c.d₀ 4).symm 1 = 5 ∧ 10 ≤ nz H (H.ρ.fdart c.d₀ 4).symm 2) ∨
      (nz H (H.ρ.fdart c.d₀ 4).symm 2 = 5 ∧ 10 ≤ nz H (H.ρ.fdart c.d₀ 4).symm 1)) :
    ¬ R4bcond H (H.ρ.fdart c.d₀ 4).symm := by
  rintro ⟨p, hp, hp5, g, hg3, hgT, hadj⟩
  have hl : c.T.faces.length = 5 := by rw [hT]; decide
  have hpl : c.T.path.length = 6 := by rw [hT]; decide
  have hLT : (c.T.faces.getD 4 []).length = 3 := by rw [hT]; decide
  have hLA : (c.T.faces.getD 3 []).length = 5 := by rw [hT]; decide
  have hLC : (c.T.faces.getD 2 []).length = 6 := by rw [hT]; decide
  have hrow : H.ρ.fdart (c.dart ⟨4, by omega⟩) 1 = (H.ρ.fdart c.d₀ 4).symm :=
    L72.path_dart_symm c 4 (by omega) 1 4 (by omega) (by rw [hT]; decide) (by rw [hT]; decide)
  have hA2 : H.ρ.fdart (c.dart ⟨3, by omega⟩) 2 = (H.ρ.fdart (c.dart ⟨4, by omega⟩) (1 + 1)).symm :=
    L72.tdart_symm c 3 4 (by omega) (by omega) 2 (1 + 1) (by omega) (by rw [hT]; decide) (by rw [hT]; decide)
  have hA3 : H.ρ.fdart (c.dart ⟨3, by omega⟩) 3 = (H.ρ.fdart c.d₀ 3).symm :=
    L72.path_dart_symm c 3 (by omega) 3 3 (by omega) (by rw [hT]; decide) (by rw [hT]; decide)
  have hC : H.ρ.fdart (c.dart ⟨2, by omega⟩) 3 = (H.ρ.fdart (c.dart ⟨3, by omega⟩) 4).symm :=
    L72.tdart_symm c 2 3 (by omega) (by omega) 3 4 (by omega) (by rw [hT]; decide) (by rw [hT]; decide)
  have h3 : H.ρ.faceLen (H.ρ.face (H.ρ.fdart c.d₀ 4).symm) = 3 := by
    rw [← hrow, H.ρ.face_fdart, L72.face_len_tv c 4 (by omega), hLT]
  have he1 : H.ρ.nbr (H.ρ.fdart c.d₀ 4).symm 1 = H.ρ.face (c.dart ⟨3, by omega⟩) := by
    show H.ρ.face (H.ρ.fdart (H.ρ.fdart c.d₀ 4).symm 1).symm = _
    rw [← hrow, HK.S5.fdart_fdart' H, ← hA2, H.ρ.face_fdart]
  have hn0 : nz H (H.ρ.fdart c.d₀ 4).symm 0 = H.ρ.faceLen f := by
    rw [nz_zero, SimpleGraph.Dart.symm_symm, H.ρ.face_fdart, c.face_d₀]
  have hn1 : nz H (H.ρ.fdart c.d₀ 4).symm 1 = 5 := by
    unfold nz
    rw [he1, L72.face_len_tv c 3 (by omega), hLA]
  have hp1 : p = 1 := by
    interval_cases p
    · omega
    · rfl
    · rcases hcnd with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  subst hp1
  rw [he1] at hadj
  obtain ⟨j, hj, hjg⟩ := exists_nbr_of_faceAdj H _ g hadj.1 hadj.2
  rw [L72.face_len_tv c 3 (by omega), hLA] at hj
  interval_cases j
  · -- the edge `10 13`: a 3-face there makes `5 + 3 + 6` at the type vertex 10
    have e5 : H.ρ.fdart (c.dart ⟨3, by omega⟩) (4 + 1) = H.ρ.fdart (c.dart ⟨3, by omega⟩) 0 := by
      have h := H.ρ.fdart_add_faceLen (c.dart ⟨3, by omega⟩) 0
      rw [L72.face_len_tv c 3 (by omega), hLA] at h
      exact h
    have hjg0 : H.ρ.face (H.ρ.fdart (c.dart ⟨3, by omega⟩) 0).symm = g := hjg
    have hv := H.item22_two 3 (by norm_num) (by norm_num) (H.ρ.fdart (c.dart ⟨3, by omega⟩) (4 + 1))
    rw [S12.rot_rot_fdart_succ H _ 4, ← hC, H.ρ.face_rot, e5, hjg0, H.ρ.face_fdart, H.ρ.face_fdart,
      L72.face_len_tv c 3 (by omega), L72.face_len_tv c 2 (by omega), hLA, hLC, hg3] at hv
    exact hv (by norm_num)
  · -- the edge through the apex: `g` meets `T`
    have hap : H.ρ.fvert (c.dart ⟨3, by omega⟩) (1 + 1) ∈ H.ρ.faceVerts g := by
      rw [← hjg, show H.ρ.nbr (c.dart ⟨3, by omega⟩) 1 =
        H.ρ.face (H.ρ.fdart (c.dart ⟨3, by omega⟩) 1).symm from rfl, ← H.ρ.snd_fdart]
      exact H.ρ.fst_mem_faceVerts _
    have hapT : H.ρ.fvert (c.dart ⟨3, by omega⟩) (1 + 1) ∈
        H.ρ.faceVerts (H.ρ.face (H.ρ.fdart c.d₀ 4).symm) := by
      obtain ⟨v, hv⟩ := L72.tv_some c.T 4 0 (by omega)
      have he : tv c.T 3 (1 + 1) = tv c.T 4 0 := by rw [hT]; decide
      rw [L72.fvert_tv c 3 (by omega) (1 + 1) v (he.trans hv), ← L72.fvert_tv c 4 (by omega) 0 v hv, ← hrow,
        H.ρ.face_fdart]
      exact H.ρ.fvert_mem_faceVerts_ex _ _
    exact hgT (S12.tri_eq_of_common H g _ hg3 h3 _ hap hapT)
  · -- the edge shared with `T`
    apply hgT
    rw [← hjg]
    show H.ρ.face (H.ρ.fdart (c.dart ⟨3, by omega⟩) 2).symm = _
    rw [hA2, SimpleGraph.Dart.symm_symm, H.ρ.face_fdart, ← hrow, H.ρ.face_fdart]
  · -- the edge of `f`
    have hgf : g = f := by
      rw [← hjg]
      show H.ρ.face (H.ρ.fdart (c.dart ⟨3, by omega⟩) 3).symm = f
      rw [hA3, SimpleGraph.Dart.symm_symm, H.ρ.face_fdart, c.face_d₀]
    rw [hgf] at hg3
    omega
  · -- the edge shared with the 6-row
    have hgC : g = H.ρ.face (c.dart ⟨2, by omega⟩) := by
      rw [← hjg]
      show H.ρ.face (H.ρ.fdart (c.dart ⟨3, by omega⟩) 4).symm = _
      rw [← hC, H.ρ.face_fdart]
    rw [hgC, L72.face_len_tv c 2 (by omega), hLC] at hg3
    omega

/-- **Key 10, mirror: Rule 4(b) is off at the row 0** when its neighbours are `(5, ≥ 10)`. -/
theorem k10t_r4 (H : HK.HKData G) {f : H.ρ.Face} (c : Cluster H f) (h11 : 11 ≤ H.ρ.faceLen f)
    (hT : c.T = Tree.tdxKeyT 10 true)
    (hcnd : (nz H (H.ρ.fdart c.d₀ 0).symm 1 = 5 ∧ 10 ≤ nz H (H.ρ.fdart c.d₀ 0).symm 2) ∨
      (nz H (H.ρ.fdart c.d₀ 0).symm 2 = 5 ∧ 10 ≤ nz H (H.ρ.fdart c.d₀ 0).symm 1)) :
    ¬ R4bcond H (H.ρ.fdart c.d₀ 0).symm := by
  rintro ⟨p, hp, hp5, g, hg3, hgT, hadj⟩
  have hl : c.T.faces.length = 5 := by rw [hT]; decide
  have hpl : c.T.path.length = 6 := by rw [hT]; decide
  have hLT : (c.T.faces.getD 4 []).length = 3 := by rw [hT]; decide
  have hLB : (c.T.faces.getD 3 []).length = 5 := by rw [hT]; decide
  have hLC : (c.T.faces.getD 2 []).length = 6 := by rw [hT]; decide
  have hrow : H.ρ.fdart (c.dart ⟨4, by omega⟩) 0 = (H.ρ.fdart c.d₀ 0).symm :=
    L72.path_dart_symm c 4 (by omega) 0 0 (by omega) (by rw [hT]; decide) (by rw [hT]; decide)
  have hB1 : H.ρ.fdart (c.dart ⟨3, by omega⟩) 1 = (H.ρ.fdart (c.dart ⟨4, by omega⟩) (0 + 2)).symm :=
    L72.tdart_symm c 3 4 (by omega) (by omega) 1 (0 + 2) (by omega) (by rw [hT]; decide) (by rw [hT]; decide)
  have hB0 : H.ρ.fdart (c.dart ⟨3, by omega⟩) 0 = (H.ρ.fdart c.d₀ 1).symm :=
    L72.path_dart_symm c 3 (by omega) 0 1 (by omega) (by rw [hT]; decide) (by rw [hT]; decide)
  have hC : H.ρ.fdart (c.dart ⟨2, by omega⟩) 1 = (H.ρ.fdart (c.dart ⟨3, by omega⟩) (3 + 1)).symm :=
    L72.tdart_symm c 2 3 (by omega) (by omega) 1 (3 + 1) (by omega) (by rw [hT]; decide) (by rw [hT]; decide)
  have h3 : H.ρ.faceLen (H.ρ.face (H.ρ.fdart c.d₀ 0).symm) = 3 := by
    rw [← hrow, H.ρ.face_fdart, L72.face_len_tv c 4 (by omega), hLT]
  have he2 : H.ρ.nbr (H.ρ.fdart c.d₀ 0).symm 2 = H.ρ.face (c.dart ⟨3, by omega⟩) := by
    show H.ρ.face (H.ρ.fdart (H.ρ.fdart c.d₀ 0).symm 2).symm = _
    rw [← hrow, HK.S5.fdart_fdart' H, ← hB1, H.ρ.face_fdart]
  have hn0 : nz H (H.ρ.fdart c.d₀ 0).symm 0 = H.ρ.faceLen f := by
    rw [nz_zero, SimpleGraph.Dart.symm_symm, H.ρ.face_fdart, c.face_d₀]
  have hn2 : nz H (H.ρ.fdart c.d₀ 0).symm 2 = 5 := by
    unfold nz
    rw [he2, L72.face_len_tv c 3 (by omega), hLB]
  have hp2 : p = 2 := by
    interval_cases p
    · omega
    · rcases hcnd with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
    · rfl
  subst hp2
  rw [he2] at hadj
  obtain ⟨j, hj, hjg⟩ := exists_nbr_of_faceAdj H _ g hadj.1 hadj.2
  rw [L72.face_len_tv c 3 (by omega), hLB] at hj
  interval_cases j
  · -- the edge of `f`
    have hgf : g = f := by
      rw [← hjg]
      show H.ρ.face (H.ρ.fdart (c.dart ⟨3, by omega⟩) 0).symm = f
      rw [hB0, SimpleGraph.Dart.symm_symm, H.ρ.face_fdart, c.face_d₀]
    rw [hgf] at hg3
    omega
  · -- the edge shared with `T`
    apply hgT
    rw [← hjg]
    show H.ρ.face (H.ρ.fdart (c.dart ⟨3, by omega⟩) 1).symm = _
    rw [hB1, SimpleGraph.Dart.symm_symm, H.ρ.face_fdart, ← hrow, H.ρ.face_fdart]
  · -- the edge through the apex: `g` meets `T`
    have hap : H.ρ.fvert (c.dart ⟨3, by omega⟩) 2 ∈ H.ρ.faceVerts g := by
      rw [← hjg, show H.ρ.nbr (c.dart ⟨3, by omega⟩) 2 =
        H.ρ.face (H.ρ.fdart (c.dart ⟨3, by omega⟩) 2).symm from rfl]
      exact H.ρ.snd_mem_faceVerts _
    have hapT : H.ρ.fvert (c.dart ⟨3, by omega⟩) 2 ∈
        H.ρ.faceVerts (H.ρ.face (H.ρ.fdart c.d₀ 0).symm) := by
      obtain ⟨v, hv⟩ := L72.tv_some c.T 4 2 (by omega)
      have he : tv c.T 3 2 = tv c.T 4 2 := by rw [hT]; decide
      rw [L72.fvert_tv c 3 (by omega) 2 v (he.trans hv), ← L72.fvert_tv c 4 (by omega) 2 v hv, ← hrow,
        H.ρ.face_fdart]
      exact H.ρ.fvert_mem_faceVerts_ex _ _
    exact hgT (S12.tri_eq_of_common H g _ hg3 h3 _ hap hapT)
  · -- the edge `13 10`: a 3-face there makes `5 + 6 + 3` at the type vertex 10
    have hjg3 : H.ρ.face (H.ρ.fdart (c.dart ⟨3, by omega⟩) 3).symm = g := hjg
    have hv := H.item22_two 3 (by norm_num) (by norm_num) (H.ρ.fdart (c.dart ⟨3, by omega⟩) (3 + 1))
    rw [S12.rot_rot_fdart_succ H _ 3, H.ρ.face_rot, ← hC, hjg3, H.ρ.face_fdart, H.ρ.face_fdart,
      L72.face_len_tv c 3 (by omega), L72.face_len_tv c 2 (by omega), hLB, hLC, hg3] at hv
    exact hv (by norm_num)
  · -- the edge shared with the 6-row
    have hgC : g = H.ρ.face (c.dart ⟨2, by omega⟩) := by
      rw [← hjg]
      show H.ρ.face (H.ρ.fdart (c.dart ⟨3, by omega⟩) (3 + 1)).symm = _
      rw [← hC, H.ρ.face_fdart]
    rw [hgC, L72.face_len_tv c 2 (by omega), hLC] at hg3
    omega

/-! ### The bounds -/

theorem k10_hw0 : ∀ s, ([false, false, false, false, false] : List Bool).getD s false = false := by
  intro s
  rcases s with _ | _ | _ | _ | _ | s <;> rfl

/-- The driver Y for key 10 with Rule 4(b) and 5(b) off at the end 3-row and the end class `cls`. -/
theorem k10_drive (H : HK.HKData G) (d₀ : G.Dart) (hn : 11 ≤ H.ρ.faceLen (H.ρ.face d₀))
    (c : Cluster H (H.ρ.face d₀)) (hc : c ∈ PiF H (H.ρ.face d₀)) (m : Bool)
    (hT : c.T = Tree.tdxKeyT 10 m) (cls : ℕ → ℕ → Bool) (u : ℚ)
    (hcls : cls (cl (H.ρ.faceLen (H.ρ.nbr c.d₀ (H.ρ.faceLen (H.ρ.face d₀) - 1))))
      (cl (H.ρ.faceLen (H.ρ.nbr c.d₀ (c.T.path.length - 1)))) = true)
    (hff : m = false → FinY [6, 3, 6, 5, 3] [true, true, true, true, true, true] [true, true, true, true, true]
      [false, false, false, false, false] [true, true, false, true, false] [false, true, true, true, false]
      (fun _ => 1) [false, false, false, false, true] [false, false, false, false, true] cls u)
    (hft : m = true → FinY [3, 5, 6, 3, 6] [true, true, true, true, true, true] [true, true, true, true, true]
      [false, false, false, false, false] [false, true, true, true, false] [true, true, false, true, false]
      (fun _ => 1) [true, false, false, false, false] [true, false, false, false, false] cls u) :
    chf H c ≤ u := by
  have hS := pairsB H (H.ρ.faceLen (H.ρ.face d₀))
  have hcov := hcovB (H := H) (f := H.ρ.face d₀) 10 (by norm_num) (by norm_num) (by norm_num)
  have hlc : ∀ i < c.T.path.length, lnk H (H.ρ.spoke c.d₀ i).symm ≤ (fun _ => (1 : ℚ)) i :=
    fun i _ => S1315.lnk_le_one H _
  cases m
  · refine chf_driveY H d₀ hn _ hS c hc 10 false hT hcov [6, 3, 6, 5, 3] [true, true, true, true, true, true]
      [true, true, true, true, true] [false, false, false, false, false] [true, true, false, true, false]
      [false, true, true, true, false] (fun _ => 1) [false, false, false, false, true]
      [false, false, false, false, true] cls u
      (fun ⟨s, hs⟩ => absurd hs (by rw [k10_hw0]; decide)) hlc ?_ ?_ hcls t54mdat_10f (hff rfl)
    · intro j hj h3 h5
      have hj4 : j = 4 := by
        rcases j with _ | _ | _ | _ | _ | j <;> simp at h5 ⊢
      subst hj4
      exact k10f_r5 H c hn hT
    · intro j hj h3 h4 hcnd
      have hj4 : j = 4 := by
        rcases j with _ | _ | _ | _ | _ | j <;> simp at h4 ⊢
      subst hj4
      exact k10f_r4 H c hn hT hcnd
  · refine chf_driveY H d₀ hn _ hS c hc 10 true hT hcov [3, 5, 6, 3, 6] [true, true, true, true, true, true]
      [true, true, true, true, true] [false, false, false, false, false] [false, true, true, true, false]
      [true, true, false, true, false] (fun _ => 1) [true, false, false, false, false]
      [true, false, false, false, false] cls u
      (fun ⟨s, hs⟩ => absurd hs (by rw [k10_hw0]; decide)) hlc ?_ ?_ hcls t54mdat_10t (hft rfl)
    · intro j hj h3 h5
      have hj0 : j = 0 := by
        rcases j with _ | _ | _ | _ | _ | j <;> simp at h5 ⊢
      subst hj0
      exact k10t_r5 H c hn hT
    · intro j hj h3 h4 hcnd
      have hj0 : j = 0 := by
        rcases j with _ | _ | _ | _ | _ | j <;> simp at h4 ⊢
      subst hj0
      exact k10t_r4 H c hn hT hcnd

/-- **Key 10, local part**: `chf ≤ 17/3` at every length `≥ 11`. -/
theorem t54m_key10X (H : HK.HKData G) (d₀ : G.Dart) (hn : 11 ≤ H.ρ.faceLen (H.ρ.face d₀))
    (c : Cluster H (H.ρ.face d₀)) (hc : c ∈ PiF H (H.ρ.face d₀)) (m : Bool)
    (hT : c.T = Tree.tdxKeyT 10 m) : chf H c ≤ 17 / 3 :=
  k10_drive H d₀ hn c hc m hT (fun _ _ => true) (17 / 3) rfl (fun _ => by decide +kernel)
    (fun _ => by decide +kernel)

/-- **Key 10, plain, class form**: `chf ≤ 16/3` if the face after the path is not a 9-face. -/
theorem t54m_key10f_cls (H : HK.HKData G) (d₀ : G.Dart) (hn : 11 ≤ H.ρ.faceLen (H.ρ.face d₀))
    (c : Cluster H (H.ρ.face d₀)) (hc : c ∈ PiF H (H.ρ.face d₀))
    (hT : c.T = Tree.tdxKeyT 10 false) (h9 : H.ρ.faceLen (H.ρ.nbr c.d₀ (c.T.path.length - 1)) ≠ 9) :
    chf H c ≤ 16 / 3 :=
  k10_drive H d₀ hn c hc false hT (fun _ b => decide (b ≠ 9)) (16 / 3)
    (decide_eq_true (cl_ne _ _ (by norm_num) h9)) (fun _ => by decide +kernel) (fun h => absurd h (by decide))

/-- **Key 10, mirror, class form**: `chf ≤ 16/3` if the face before the path is not a 9-face. -/
theorem t54m_key10t_cls (H : HK.HKData G) (d₀ : G.Dart) (hn : 11 ≤ H.ρ.faceLen (H.ρ.face d₀))
    (c : Cluster H (H.ρ.face d₀)) (hc : c ∈ PiF H (H.ρ.face d₀))
    (hT : c.T = Tree.tdxKeyT 10 true)
    (h9 : H.ρ.faceLen (H.ρ.nbr c.d₀ (H.ρ.faceLen (H.ρ.face d₀) - 1)) ≠ 9) :
    chf H c ≤ 16 / 3 :=
  k10_drive H d₀ hn c hc true hT (fun a _ => decide (a ≠ 9)) (16 / 3)
    (decide_eq_true (cl_ne _ _ (by norm_num) h9)) (fun h => absurd h (by decide)) (fun _ => by decide +kernel)

end Erdos64.Planar.Top.T54M

end

#print axioms Erdos64.Planar.Top.T54M.k10f_r4
#print axioms Erdos64.Planar.Top.T54M.k10t_r4
#print axioms Erdos64.Planar.Top.T54M.k10_drive
#print axioms Erdos64.Planar.Top.T54M.t54m_key10X
#print axioms Erdos64.Planar.Top.T54M.t54m_key10f_cls
#print axioms Erdos64.Planar.Top.T54M.t54m_key10t_cls
