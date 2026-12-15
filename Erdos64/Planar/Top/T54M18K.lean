/-
Erdős Problem 64 for cubic planar graphs: the class values of keys 1 and 8 without a 9-face at an end, at every
length `≥ 11` (agent T54M, 2026-12-04).
-/
module

public import Erdos64.Planar.Top.T54M10Keys
public import Erdos64.Planar.Top.T54MV22

/-!
# Keys 1 and 8 without a 9-face at an end

* `k8f_r4off`, `k8t_r4off`: Rule 4(b) is off at the 3-face of key 8 next to its 5-face, at every length `≥ 11`
  (the length-10 proofs `k8f_r4off10`, `k8t_r4off10` with `nz 0 = |f| ≥ 11` in place of `10`): the other
  3-faces next to the 5-face are excluded by `p5_only3_356`, `p5_only3_653`, and the end face is not a 5-face.
* `t54m_key8N`: key 8 with no 9-face at either end: `chf ≤ 4` (driver Y with the Rule-4(b)/5(b)-off flags and the end
  class predicate `a ≠ 9 ∧ b ≠ 9`; COMPUTED s35: the bound is `13/3` only at a 9-face end).
* `t54m_key1N`: key 1 with no 9-face at either end: `chf ≤ 7/5` (driver Y with the same end class predicate;
  COMPUTED s35: `7/5` at the end classes `(10, ≥ 11)`, `4/3` at `(10, 10)` and `(≥ 11, ≥ 11)`).
-/

@[expose] public section

namespace Erdos64.Planar.Top.T54M

open SimpleGraph Finset HK.S5 HK.S3 Top.Brg L72

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem k8f_r4off (H : HK.HKData G) (d₀ : G.Dart) (hn : 11 ≤ H.ρ.faceLen (H.ρ.face d₀))
    (c : Cluster H (H.ρ.face d₀)) (hc : c ∈ PiF H (H.ρ.face d₀)) (hT : c.T = Tree.tdxKeyT 8 false) :
    ¬ R4bcond H (H.ρ.fdart c.d₀ 0).symm := by
  have hn1 : 1 ≤ H.ρ.faceLen (H.ρ.face d₀) := by omega
  have h4 : 4 ≤ H.ρ.faceLen (H.ρ.face d₀) := by omega
  have hpl : c.T.path.length = 5 := by rw [hT]; decide
  have hrow : S1315.rowChkP c.T := by rw [hT]; exact t54mdat_8f.1.2.2.2.1
  have hrs : c.T.rowSizes = [3, 5, 6, 3] := by rw [hT]; decide
  have hS := pairsB H (H.ρ.faceLen (H.ρ.face d₀))
  have hcov := hcovB (H := H) (f := H.ρ.face d₀) 8 (by norm_num) (by norm_num) (by norm_num)
  have hX5 := endX5_start H _ h4 _ hS rfl c hc 8 false hT hcov (by omega)
    (S14.endNoB_spec (show S14.endNoB c.T 5 0 = true by rw [hT]; decide +kernel) ⟨0, by omega⟩ rfl)
  have e1 : H.ρ.faceLen (H.ρ.nbr (H.ρ.fdart c.d₀ (H.ρ.faceLen (H.ρ.face d₀) - 1)) (0 + 1)) = 3 := by
    rw [nbr_pre c hn1 0, S1315.nbr_len_row c hrow 0 (by omega), hrs]; rfl
  have e2 : H.ρ.faceLen (H.ρ.nbr (H.ρ.fdart c.d₀ (H.ρ.faceLen (H.ρ.face d₀) - 1)) (1 + 1)) = 5 := by
    rw [nbr_pre c hn1 1, S1315.nbr_len_row c hrow 1 (by omega), hrs]; rfl
  have e3 : H.ρ.faceLen (H.ρ.nbr (H.ρ.fdart c.d₀ (H.ρ.faceLen (H.ρ.face d₀) - 1)) (2 + 1)) = 6 := by
    rw [nbr_pre c hn1 2, S1315.nbr_len_row c hrow 2 (by omega), hrs]; rfl
  have hf : H.ρ.faceLen (H.ρ.face (H.ρ.fdart c.d₀ (H.ρ.faceLen (H.ρ.face d₀) - 1))) ≠ 3 := by
    rw [face_pre c]; omega
  have hnz0 : nz H (H.ρ.fdart (H.ρ.fdart c.d₀ (H.ρ.faceLen (H.ρ.face d₀) - 1)) (0 + 1)).symm 0 =
      H.ρ.faceLen (H.ρ.face d₀) :=
    (S12.nz_symm_zero H _ (0 + 1)).trans (congrArg H.ρ.faceLen (face_pre c))
  have hnz1 : nz H (H.ρ.fdart (H.ρ.fdart c.d₀ (H.ρ.faceLen (H.ρ.face d₀) - 1)) (0 + 1)).symm 1 =
      H.ρ.faceLen (H.ρ.nbr c.d₀ (H.ρ.faceLen (H.ρ.face d₀) - 1)) := S12.nz_symm_one H _ 0
  have hnb2 : H.ρ.nbr (H.ρ.fdart (H.ρ.fdart c.d₀ (H.ρ.faceLen (H.ρ.face d₀) - 1)) (0 + 1)).symm 2 =
      H.ρ.nbr (H.ρ.fdart c.d₀ (H.ρ.faceLen (H.ρ.face d₀) - 1)) (0 + 1 + 1) :=
    S12.nbr_symm_last H _ (0 + 1) 2 e1
  rw [← fdart_pre c hn1 0]
  rintro ⟨p, hp, hp5, g, hg3, hgT, hadj⟩
  interval_cases p
  · rw [hnz0] at hp5; omega
  · rw [hnz1] at hp5; exact hX5 hp5
  · rw [hnb2] at hadj
    exact hgT (p5_only3_356 H _ hf e1 e2 e3 g hg3 hadj.2)

theorem k8t_r4off (H : HK.HKData G) (d₀ : G.Dart) (hn : 11 ≤ H.ρ.faceLen (H.ρ.face d₀))
    (c : Cluster H (H.ρ.face d₀)) (hc : c ∈ PiF H (H.ρ.face d₀)) (hT : c.T = Tree.tdxKeyT 8 true) :
    ¬ R4bcond H (H.ρ.fdart c.d₀ 3).symm := by
  have h4 : 4 ≤ H.ρ.faceLen (H.ρ.face d₀) := by omega
  have hpl : c.T.path.length = 5 := by rw [hT]; decide
  have hrow : S1315.rowChkP c.T := by rw [hT]; exact t54mdat_8t.1.2.2.2.1
  have hrs : c.T.rowSizes = [3, 6, 5, 3] := by rw [hT]; decide
  have hS := pairsB H (H.ρ.faceLen (H.ρ.face d₀))
  have hcov := hcovB (H := H) (f := H.ρ.face d₀) 8 (by norm_num) (by norm_num) (by norm_num)
  have hXk5' := endX5_end H _ h4 _ hS rfl c hc 8 true hT hcov (by omega)
    (S14.endNoB_spec (show S14.endNoB c.T 5 4 = true by rw [hT]; decide +kernel) ⟨c.T.path.length - 1, by omega⟩
      (show c.T.path.length - 1 = 4 by omega))
  have hXk5 : H.ρ.faceLen (H.ρ.nbr c.d₀ 4) ≠ 5 := by rw [hpl] at hXk5'; exact hXk5'
  have e1 : H.ρ.faceLen (H.ρ.nbr c.d₀ 1) = 6 := by
    rw [S1315.nbr_len_row c hrow 1 (by omega), hrs]; rfl
  have e2 : H.ρ.faceLen (H.ρ.nbr c.d₀ 2) = 5 := by
    rw [S1315.nbr_len_row c hrow 2 (by omega), hrs]; rfl
  have e3 : H.ρ.faceLen (H.ρ.nbr c.d₀ 3) = 3 := by
    rw [S1315.nbr_len_row c hrow 3 (by omega), hrs]; rfl
  have hf : H.ρ.faceLen (H.ρ.face c.d₀) ≠ 3 := by rw [c.face_d₀]; omega
  have hnz0 : nz H (H.ρ.fdart c.d₀ 3).symm 0 = H.ρ.faceLen (H.ρ.face d₀) :=
    (S12.nz_symm_zero H _ 3).trans (congrArg H.ρ.faceLen c.face_d₀)
  have hnb1 : H.ρ.nbr (H.ρ.fdart c.d₀ 3).symm 1 = H.ρ.nbr c.d₀ 2 := S12.nbr_symm_one H c.d₀ 2
  have hnz2 : nz H (H.ρ.fdart c.d₀ 3).symm 2 = H.ρ.faceLen (H.ρ.nbr c.d₀ 4) :=
    S12.nz_symm_last H c.d₀ 3 2 e3
  rintro ⟨p, hp, hp5, g, hg3, hgT, hadj⟩
  interval_cases p
  · rw [hnz0] at hp5; omega
  · rw [hnb1] at hadj
    exact hgT (p5_only3_653 H c.d₀ hf e1 e2 e3 g hg3 hadj.2)
  · rw [hnz2] at hp5; exact hXk5 hp5

/-- **Key 8 with no 9-face at either end**: `chf ≤ 4` at every length `≥ 11`. -/
theorem t54m_key8N (H : HK.HKData G) (d₀ : G.Dart) (hn : 11 ≤ H.ρ.faceLen (H.ρ.face d₀))
    (c : Cluster H (H.ρ.face d₀)) (hc : c ∈ PiF H (H.ρ.face d₀)) (m : Bool) (hT : c.T = Tree.tdxKeyT 8 m)
    (h0 : H.ρ.faceLen (H.ρ.nbr c.d₀ (H.ρ.faceLen (H.ρ.face d₀) - 1)) ≠ 9)
    (hk : H.ρ.faceLen (H.ρ.nbr c.d₀ (c.T.path.length - 1)) ≠ 9) : chf H c ≤ 4 := by
  have hS := pairsB H (H.ρ.faceLen (H.ρ.face d₀))
  have hcov := hcovB (H := H) (f := H.ρ.face d₀) 8 (by norm_num) (by norm_num) (by norm_num)
  have hlc : ∀ i < c.T.path.length, lnk H (H.ρ.spoke c.d₀ i).symm ≤ (fun _ => (1 : ℚ)) i :=
    fun i _ => S1315.lnk_le_one H _
  cases m
  · refine chf_driveYU H d₀ hn _ hS c hc 8 false hT hcov [3, 5, 6, 3] [true, true, true, true, true]
      [true, true, true, true] [false, false, false, false] [false, true, true, true, false]
      [false, true, true, true, false] (fun _ => 1) [true, false, false, false] [true, false, false, false]
      (fun a b => decide (a ≠ 9 ∧ b ≠ 9)) 4 hlc ?_ ?_ ?_ t54mdat_8f (by decide +kernel)
    · intro j hj h3 h5
      have hj1 : j = 0 := by
        rcases j with _ | _ | _ | _ | j <;> simp at h5 ⊢
      subst hj1
      exact k8f_r5 H c hn hT
    · intro j hj h3 h4 _
      have hj1 : j = 0 := by
        rcases j with _ | _ | _ | _ | j <;> simp at h4 ⊢
      subst hj1
      exact k8f_r4off H d₀ hn c hc hT
    · exact decide_eq_true ⟨cl_ne _ _ (by norm_num) h0, cl_ne _ _ (by norm_num) hk⟩
  · refine chf_driveYU H d₀ hn _ hS c hc 8 true hT hcov [3, 6, 5, 3] [true, true, true, true, true]
      [true, true, true, true] [false, false, false, false] [false, true, true, true, false]
      [false, true, true, true, false] (fun _ => 1) [false, false, false, true] [false, false, false, true]
      (fun a b => decide (a ≠ 9 ∧ b ≠ 9)) 4 hlc ?_ ?_ ?_ t54mdat_8t (by decide +kernel)
    · intro j hj h3 h5
      have hj1 : j = 3 := by
        rcases j with _ | _ | _ | _ | j <;> simp at h5 ⊢
      subst hj1
      exact k8t_r5 H c hn hT
    · intro j hj h3 h4 _
      have hj1 : j = 3 := by
        rcases j with _ | _ | _ | _ | j <;> simp at h4 ⊢
      subst hj1
      exact k8t_r4off H d₀ hn c hc hT
    · exact decide_eq_true ⟨cl_ne _ _ (by norm_num) h0, cl_ne _ _ (by norm_num) hk⟩

/-- **Key 1 with no 9-face at either end**: `chf ≤ 7/5` at every length `≥ 11`. -/
theorem t54m_key1N (H : HK.HKData G) (d₀ : G.Dart) (hn : 11 ≤ H.ρ.faceLen (H.ρ.face d₀))
    (c : Cluster H (H.ρ.face d₀)) (hc : c ∈ PiF H (H.ρ.face d₀)) (m : Bool) (hT : c.T = Tree.tdxKeyT 1 m)
    (h0 : H.ρ.faceLen (H.ρ.nbr c.d₀ (H.ρ.faceLen (H.ρ.face d₀) - 1)) ≠ 9)
    (hk : H.ρ.faceLen (H.ρ.nbr c.d₀ (c.T.path.length - 1)) ≠ 9) : chf H c ≤ 7 / 5 := by
  have hS := pairsB H (H.ρ.faceLen (H.ρ.face d₀))
  have hcov := hcovB (H := H) (f := H.ρ.face d₀) 1 (by norm_num) (by norm_num) (by norm_num)
  have hlc : ∀ i < c.T.path.length, lnk H (H.ρ.spoke c.d₀ i).symm ≤ (fun _ => (1 : ℚ)) i :=
    fun i _ => S1315.lnk_le_one H _
  cases m
  · refine chf_driveYU H d₀ hn _ hS c hc 1 false hT hcov [3] [true, true] [true] [false]
      [false, true, true, false, false] [false, true, true, false, false] (fun _ => 1) [] []
      (fun a b => decide (a ≠ 9 ∧ b ≠ 9)) (7 / 5) hlc ?_ ?_ ?_ t54mdat_1f (by decide +kernel)
    · intro j _ _ h5
      exact absurd ((t54u_nil_getD j).symm.trans h5) (by decide)
    · intro j _ _ h4 _
      exact absurd ((t54u_nil_getD j).symm.trans h4) (by decide)
    · exact decide_eq_true ⟨cl_ne _ _ (by norm_num) h0, cl_ne _ _ (by norm_num) hk⟩
  · refine chf_driveYU H d₀ hn _ hS c hc 1 true hT hcov [3] [true, true] [true] [false]
      [false, true, true, false, false] [false, true, true, false, false] (fun _ => 1) [] []
      (fun a b => decide (a ≠ 9 ∧ b ≠ 9)) (7 / 5) hlc ?_ ?_ ?_ t54mdat_1t (by decide +kernel)
    · intro j _ _ h5
      exact absurd ((t54u_nil_getD j).symm.trans h5) (by decide)
    · intro j _ _ h4 _
      exact absurd ((t54u_nil_getD j).symm.trans h4) (by decide)
    · exact decide_eq_true ⟨cl_ne _ _ (by norm_num) h0, cl_ne _ _ (by norm_num) hk⟩

end Erdos64.Planar.Top.T54M

end

#print axioms Erdos64.Planar.Top.T54M.k8f_r4off
#print axioms Erdos64.Planar.Top.T54M.k8t_r4off
#print axioms Erdos64.Planar.Top.T54M.t54m_key8N
#print axioms Erdos64.Planar.Top.T54M.t54m_key1N
