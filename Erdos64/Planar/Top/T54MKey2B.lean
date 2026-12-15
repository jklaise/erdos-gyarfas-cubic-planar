/-
Erdős Problem 64 for cubic planar graphs: the class bound of key 2 at a face of general length (agent T54M,
2026-12-03).
-/
module

public import Erdos64.Planar.Top.T54MKey2

/-!
# Key 2: the class bound

`k2f_chf`, `k2t_chf`: for `c ∈ Π_f` of key 2 at a face of length `11 ≤ n ≤ 128`, `chf H c ≤ 8/3` if the face beyond
the 3-face end is a 9-face, and `≤ 7/3` otherwise. Inputs: the pairs of `cnsSetB` (PROVED at every length,
`pairsB`), the end windows (`endX3`, `endX5`, `W1`), link attribution (all spokes of key 2 are free), and
`k2f_rival`/`k2t_rival` (Rule 4(b) and Rule 5(b) are off). `t54m_key2`: `chf H c ≤ 8/3` in both orientations.
-/

@[expose] public section

namespace Erdos64.Planar.Top.T54M

open SimpleGraph Finset HK.S5 HK.S3 Top.Brg L72

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem k2_own5 : ∀ a < 9, a + 3 ≠ 3 → ownBd (a + 3) 5 ≤ 1 / 3 ∧ ownBd 5 (a + 3) ≤ 1 / 3 := by
  decide +kernel

theorem cl_sub_add (x : ℕ) (hx : 3 ≤ x) : cl x - 3 + 3 = cl x := by unfold cl; omega

theorem cl_lt (x : ℕ) : cl x - 3 < 9 := by unfold cl; omega

theorem cl_ne_of (x v : ℕ) (hv : v ≤ 10) (h : x ≠ v) : cl x ≠ v := by unfold cl; omega

theorem if9_cl (x : ℕ) : (if x = 9 then (8 / 3 : ℚ) else 7 / 3) = (if cl x = 9 then 8 / 3 else 7 / 3) := by
  unfold cl
  split_ifs <;> first | rfl | omega

/-- **Key 2, plain orientation `(3,5)`: the class bound.** -/
theorem k2f_chf (H : HK.HKData G) {f : H.ρ.Face} (n : ℕ) (hL : H.ρ.faceLen f = n) (h11 : 11 ≤ n)
    (h128 : n ≤ 128) (c : Cluster H f) (hc : c ∈ PiF H f) (hT : c.T = Tree.tdxKeyT 2 false) :
    chf H c ≤ if H.ρ.faceLen (H.ρ.nbr c.d₀ (H.ρ.faceLen f - 1)) = 9 then 8 / 3 else 7 / 3 := by
  have h4 : 4 ≤ n := by omega
  have hn1 : 1 ≤ H.ρ.faceLen f := by omega
  obtain ⟨hp3, hr0, hr1⟩ := S12.rows_k2f c hT
  have hS := pairsB H n
  have hcov := hcovB (H := H) (f := f) 2 (by norm_num) (by norm_num) (by norm_num)
  -- the end windows
  have hX5 := endX5_start H n h4 _ hS hL c hc 2 false hT hcov (by omega)
    (S14.endNoB_spec (show S14.endNoB c.T 5 0 = true by rw [hT]; decide +kernel) ⟨0, by omega⟩ rfl)
  have hX6 := w1_startN H n h4 _ hS hL c hc 2 false hT hcov (by omega) hr0
    (S14.endNoB_spec (show S14.endNoB c.T 6 0 = true by rw [hT]; decide +kernel) ⟨0, by omega⟩ rfl)
  have hXk3' := endX3_end H n h4 _ hS hL c hc 2 false hT hcov (by omega)
    (S14.endNoB_spec (show S14.endNoB c.T 3 2 = true by rw [hT]; decide +kernel) ⟨c.T.path.length - 1, by omega⟩
      (show c.T.path.length - 1 = 2 by omega))
  have hXk3 : H.ρ.faceLen (H.ρ.nbr c.d₀ 2) ≠ 3 := by rw [hp3] at hXk3'; exact hXk3'
  -- links: every spoke of key 2 is free
  have hlk : ∀ i < 3, lnk H (H.ρ.spoke c.d₀ i).symm = 0 := by
    intro i hi
    have hsf : S1315.spokeFreeB c.T i = true := by
      rw [hT]
      interval_cases i <;> decide +kernel
    exact S1315.lnk_zero_of_free H c i (by omega)
      (link_attr_k H n h4 _ hS hL c hc 2 false hT hcov i (by omega)) (S1315.spokeFreeB_spec hsf)
  -- the 5-face sends nothing
  have hdF : dir H (H.ρ.fdart c.d₀ 1).symm = 0 := S12.dir5_zero_left H c.d₀ 0 hr1 hr0
  -- own amounts
  obtain ⟨r0, hre0⟩ := own_zero c hn1
  obtain ⟨r1, hre1⟩ := own_succ c 0
  obtain ⟨r2, hre2⟩ := own_succ c 1
  have hre1' : ownAmt H (H.ρ.fdart c.d₀ 1) = ownVal (H.ρ.faceLen f) (H.ρ.faceLen (H.ρ.nbr c.d₀ 1))
      (H.ρ.faceLen (H.ρ.nbr c.d₀ 0)) r1 := hre1
  have hre2' : ownAmt H (H.ρ.fdart c.d₀ 2) = ownVal (H.ρ.faceLen f) (H.ρ.faceLen (H.ρ.nbr c.d₀ 2))
      (H.ρ.faceLen (H.ρ.nbr c.d₀ 1)) r2 := hre2
  have ho0 : ownAmt H (H.ρ.fdart c.d₀ 0) ≤ ownBd 3 (cl (H.ρ.faceLen (H.ρ.nbr c.d₀ (H.ρ.faceLen f - 1)))) := by
    rw [hre0, hr0]
    exact ownVal_le_bd _ _ _ _ (by omega)
  have ho1 : ownAmt H (H.ρ.fdart c.d₀ 1) ≤ 1 := by
    rw [hre1']
    exact S12.ownVal_le_one _ _ _ _
  have ho2 : ownAmt H (H.ρ.fdart c.d₀ 2) ≤ 1 / 3 := by
    rw [hre2', hr1]
    have h1 := ownVal_le_bd (H.ρ.faceLen f) (H.ρ.faceLen (H.ρ.nbr c.d₀ 2)) 5 r2 (by omega)
    have hx3 := H.three_le_faceLen (H.ρ.nbr c.d₀ 2)
    have h2 := (k2_own5 (cl (H.ρ.faceLen (H.ρ.nbr c.d₀ 2)) - 3) (cl_lt _)
      (by rw [cl_sub_add _ hx3]; exact cl_ne_of _ _ (by norm_num) hXk3)).1
    rw [cl_sub_add _ hx3] at h2
    exact h1.trans h2
  -- the 3-face: Rule 4(b) and Rule 5(b) are off
  have hpre0 : H.ρ.nbr (H.ρ.fdart c.d₀ (H.ρ.faceLen f - 1)) (0 + 1) = H.ρ.nbr c.d₀ 0 := nbr_pre c hn1 0
  have hpre1 : H.ρ.nbr (H.ρ.fdart c.d₀ (H.ρ.faceLen f - 1)) (0 + 1 + 1) = H.ρ.nbr c.d₀ 1 := nbr_pre c hn1 1
  have h3P : H.ρ.faceLen (H.ρ.nbr (H.ρ.fdart c.d₀ (H.ρ.faceLen f - 1)) (0 + 1)) = 3 := by rw [hpre0]; exact hr0
  have hnr : ∀ g : H.ρ.Face, H.ρ.faceLen g = 3 → g ≠ H.ρ.nbr c.d₀ 0 →
      ¬ H.FaceAdj (H.ρ.nbr c.d₀ 1) g := by
    intro g hg hgT hadj
    have hg2 := k2f_rival H c hc hT (by omega) (by omega) g hg hgT hadj
    rw [hg2] at hg
    exact hXk3 hg
  have hnz0 : nz H (H.ρ.fdart (H.ρ.fdart c.d₀ (H.ρ.faceLen f - 1)) (0 + 1)).symm 0 = n :=
    (S12.nz_symm_zero H _ (0 + 1)).trans ((congrArg H.ρ.faceLen (face_pre c)).trans hL)
  have hnz1 : nz H (H.ρ.fdart (H.ρ.fdart c.d₀ (H.ρ.faceLen f - 1)) (0 + 1)).symm 1 =
      H.ρ.faceLen (H.ρ.nbr c.d₀ (H.ρ.faceLen f - 1)) := S12.nz_symm_one H _ 0
  have hnb2 : H.ρ.nbr (H.ρ.fdart (H.ρ.fdart c.d₀ (H.ρ.faceLen f - 1)) (0 + 1)).symm 2 = H.ρ.nbr c.d₀ 1 :=
    (S12.nbr_symm_last H _ (0 + 1) 2 h3P).trans hpre1
  have hR4 : ¬ R4bcond H (H.ρ.fdart (H.ρ.fdart c.d₀ (H.ρ.faceLen f - 1)) (0 + 1)).symm := by
    rintro ⟨p, hp, hp5, g, hg3, hgT, hadj⟩
    interval_cases p
    · rw [hnz0] at hp5; omega
    · rw [hnz1] at hp5; exact hX5 hp5
    · rw [hnb2] at hadj
      exact hnr g hg3 (fun h => hgT (h.trans hpre0.symm)) hadj.2
  have hR5 : ¬ R5bcond H (H.ρ.fdart (H.ρ.fdart c.d₀ (H.ρ.faceLen f - 1)) (0 + 1)).symm := by
    rintro ⟨p, q, hp, hq, hp5, hq9, g, hg3, hgT, hadjP, hadjQ⟩
    interval_cases p
    · rw [hnz0] at hp5; omega
    · rw [hnz1] at hp5; exact hX5 hp5
    · rw [hnb2] at hadjP
      exact hnr g hg3 (fun h => hgT (h.trans hpre0.symm)) hadjP.2
  have hdT : dir H (H.ρ.fdart c.d₀ 0).symm ≤
      T3NR (cl (H.ρ.faceLen (H.ρ.nbr c.d₀ (H.ρ.faceLen f - 1)))) 5 := by
    rw [← fdart_pre c hn1 0, dir3_atN H _ 0 h3P, if_neg hR4]
    have h := T3_le_NR (H.ρ.faceLen (H.ρ.face (H.ρ.fdart c.d₀ (H.ρ.faceLen f - 1))))
      (H.ρ.faceLen (H.ρ.nbr (H.ρ.fdart c.d₀ (H.ρ.faceLen f - 1)) 0))
      (H.ρ.faceLen (H.ρ.nbr (H.ρ.fdart c.d₀ (H.ρ.faceLen f - 1)) (0 + 1 + 1))) _
      (by rw [face_pre c, hL]; exact h11) hR5
    have e5 : cl (H.ρ.faceLen (H.ρ.nbr (H.ρ.fdart c.d₀ (H.ρ.faceLen f - 1)) (0 + 1 + 1))) = 5 := by
      rw [hpre1, hr1]
      rfl
    rw [e5] at h
    exact h
  -- the sum
  have hx0 := H.three_le_faceLen (H.ρ.nbr c.d₀ (H.ρ.faceLen f - 1))
  have hA := (k2_arith (cl (H.ρ.faceLen (H.ρ.nbr c.d₀ (H.ρ.faceLen f - 1))) - 3) (cl_lt _)
    (by rw [cl_sub_add _ hx0]; exact cl_ne_of _ _ (by norm_num) hX5)
    (by rw [cl_sub_add _ hx0]; exact cl_ne_of _ _ (by norm_num) hX6)).1
  rw [cl_sub_add _ hx0] at hA
  rw [if9_cl]
  unfold chf
  rw [hp3]
  simp only [show (3 : ℕ) - 1 = 2 from rfl, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    hlk 0 (by norm_num), hlk 1 (by norm_num), hlk 2 (by norm_num), add_zero, hdF]
  linarith

/-- **Key 2, mirror orientation `(5,3)`: the class bound.** -/
theorem k2t_chf (H : HK.HKData G) {f : H.ρ.Face} (n : ℕ) (hL : H.ρ.faceLen f = n) (h11 : 11 ≤ n)
    (h128 : n ≤ 128) (c : Cluster H f) (hc : c ∈ PiF H f) (hT : c.T = Tree.tdxKeyT 2 true) :
    chf H c ≤ if H.ρ.faceLen (H.ρ.nbr c.d₀ 2) = 9 then 8 / 3 else 7 / 3 := by
  have h4 : 4 ≤ n := by omega
  have hn1 : 1 ≤ H.ρ.faceLen f := by omega
  obtain ⟨hp3, hr0, hr1⟩ := S12.rows_k2t c hT
  have hS := pairsB H n
  have hcov := hcovB (H := H) (f := f) 2 (by norm_num) (by norm_num) (by norm_num)
  -- the end windows
  have hX3 := endX3_start H n h4 _ hS hL c hc 2 true hT hcov (by omega)
    (S14.endNoB_spec (show S14.endNoB c.T 3 0 = true by rw [hT]; decide +kernel) ⟨0, by omega⟩ rfl)
  have hXk5' := endX5_end H n h4 _ hS hL c hc 2 true hT hcov (by omega)
    (S14.endNoB_spec (show S14.endNoB c.T 5 2 = true by rw [hT]; decide +kernel) ⟨c.T.path.length - 1, by omega⟩
      (show c.T.path.length - 1 = 2 by omega))
  have hXk6' := w1_endN H n h4 _ hS hL c hc 2 true hT hcov (by omega)
    (by rw [show c.T.path.length - 2 = 1 by omega]; exact hr1)
    (S14.endNoB_spec (show S14.endNoB c.T 6 2 = true by rw [hT]; decide +kernel) ⟨c.T.path.length - 1, by omega⟩
      (show c.T.path.length - 1 = 2 by omega))
  have hXk5 : H.ρ.faceLen (H.ρ.nbr c.d₀ 2) ≠ 5 := by rw [hp3] at hXk5'; exact hXk5'
  have hXk6 : H.ρ.faceLen (H.ρ.nbr c.d₀ 2) ≠ 6 := by rw [hp3] at hXk6'; exact hXk6'
  -- links
  have hlk : ∀ i < 3, lnk H (H.ρ.spoke c.d₀ i).symm = 0 := by
    intro i hi
    have hsf : S1315.spokeFreeB c.T i = true := by
      rw [hT]
      interval_cases i <;> decide +kernel
    exact S1315.lnk_zero_of_free H c i (by omega)
      (link_attr_k H n h4 _ hS hL c hc 2 true hT hcov i (by omega)) (S1315.spokeFreeB_spec hsf)
  -- the 5-face sends nothing
  have hdF : dir H (H.ρ.fdart c.d₀ 0).symm = 0 := S12.dir5_zero_right H c.d₀ 0 hr0 hr1
  -- own amounts
  obtain ⟨r0, hre0⟩ := own_zero c hn1
  obtain ⟨r1, hre1⟩ := own_succ c 0
  obtain ⟨r2, hre2⟩ := own_succ c 1
  have hre1' : ownAmt H (H.ρ.fdart c.d₀ 1) = ownVal (H.ρ.faceLen f) (H.ρ.faceLen (H.ρ.nbr c.d₀ 1))
      (H.ρ.faceLen (H.ρ.nbr c.d₀ 0)) r1 := hre1
  have hre2' : ownAmt H (H.ρ.fdart c.d₀ 2) = ownVal (H.ρ.faceLen f) (H.ρ.faceLen (H.ρ.nbr c.d₀ 2))
      (H.ρ.faceLen (H.ρ.nbr c.d₀ 1)) r2 := hre2
  have ho0 : ownAmt H (H.ρ.fdart c.d₀ 0) ≤ 1 / 3 := by
    rw [hre0, hr0]
    have h1 := ownVal_le_bd (H.ρ.faceLen f) 5 (H.ρ.faceLen (H.ρ.nbr c.d₀ (H.ρ.faceLen f - 1))) r0 (by omega)
    have hx3 := H.three_le_faceLen (H.ρ.nbr c.d₀ (H.ρ.faceLen f - 1))
    have h2 := (k2_own5 (cl (H.ρ.faceLen (H.ρ.nbr c.d₀ (H.ρ.faceLen f - 1))) - 3) (cl_lt _)
      (by rw [cl_sub_add _ hx3]; exact cl_ne_of _ _ (by norm_num) hX3)).2
    rw [cl_sub_add _ hx3] at h2
    exact h1.trans h2
  have ho1 : ownAmt H (H.ρ.fdart c.d₀ 1) ≤ 1 := by
    rw [hre1']
    exact S12.ownVal_le_one _ _ _ _
  have ho2 : ownAmt H (H.ρ.fdart c.d₀ 2) ≤ ownBd (cl (H.ρ.faceLen (H.ρ.nbr c.d₀ 2))) 3 := by
    rw [hre2', hr1]
    exact ownVal_le_bd _ _ _ _ (by omega)
  -- the 3-face: Rule 4(b) and Rule 5(b) are off
  have h3c : H.ρ.faceLen (H.ρ.nbr c.d₀ (0 + 1)) = 3 := hr1
  have hnr : ∀ g : H.ρ.Face, H.ρ.faceLen g = 3 → g ≠ H.ρ.nbr c.d₀ 1 →
      ¬ H.FaceAdj (H.ρ.nbr c.d₀ 0) g := by
    intro g hg hgT hadj
    have hg2 := k2t_rival H c hc hT (by omega) (by omega) g hg hgT hadj
    rw [hg2] at hg
    exact hX3 hg
  have hnz0 : nz H (H.ρ.fdart c.d₀ (0 + 1)).symm 0 = n :=
    (S12.nz_symm_zero H _ (0 + 1)).trans ((congrArg H.ρ.faceLen c.face_d₀).trans hL)
  have hnz2 : nz H (H.ρ.fdart c.d₀ (0 + 1)).symm 2 = H.ρ.faceLen (H.ρ.nbr c.d₀ 2) :=
    S12.nz_symm_last H c.d₀ (0 + 1) 2 h3c
  have hnb1 : H.ρ.nbr (H.ρ.fdart c.d₀ (0 + 1)).symm 1 = H.ρ.nbr c.d₀ 0 := S12.nbr_symm_one H c.d₀ 0
  have hR4 : ¬ R4bcond H (H.ρ.fdart c.d₀ (0 + 1)).symm := by
    rintro ⟨p, hp, hp5, g, hg3, hgT, hadj⟩
    interval_cases p
    · rw [hnz0] at hp5; omega
    · rw [hnb1] at hadj
      exact hnr g hg3 hgT hadj.2
    · rw [hnz2] at hp5; exact hXk5 hp5
  have hR5 : ¬ R5bcond H (H.ρ.fdart c.d₀ (0 + 1)).symm := by
    rintro ⟨p, q, hp, hq, hp5, hq9, g, hg3, hgT, hadjP, hadjQ⟩
    interval_cases p
    · rw [hnz0] at hp5; omega
    · rw [hnb1] at hadjP
      exact hnr g hg3 hgT hadjP.2
    · rw [hnz2] at hp5; exact hXk5 hp5
  have hdT0 : dir H (H.ρ.fdart c.d₀ (0 + 1)).symm ≤ T3NR 5 (cl (H.ρ.faceLen (H.ρ.nbr c.d₀ 2))) := by
    rw [dir3_atN H c.d₀ 0 h3c, if_neg hR4]
    have h := T3_le_NR (H.ρ.faceLen (H.ρ.face c.d₀)) (H.ρ.faceLen (H.ρ.nbr c.d₀ 0))
      (H.ρ.faceLen (H.ρ.nbr c.d₀ (0 + 1 + 1))) _ (by rw [c.face_d₀, hL]; exact h11) hR5
    have e5 : cl (H.ρ.faceLen (H.ρ.nbr c.d₀ 0)) = 5 := by
      rw [hr0]
      rfl
    rw [e5] at h
    exact h
  have hdT : dir H (H.ρ.fdart c.d₀ 1).symm ≤ T3NR 5 (cl (H.ρ.faceLen (H.ρ.nbr c.d₀ 2))) := hdT0
  -- the sum
  have hxk := H.three_le_faceLen (H.ρ.nbr c.d₀ 2)
  have hA := (k2_arith (cl (H.ρ.faceLen (H.ρ.nbr c.d₀ 2)) - 3) (cl_lt _)
    (by rw [cl_sub_add _ hxk]; exact cl_ne_of _ _ (by norm_num) hXk5)
    (by rw [cl_sub_add _ hxk]; exact cl_ne_of _ _ (by norm_num) hXk6)).2
  rw [cl_sub_add _ hxk] at hA
  rw [if9_cl]
  unfold chf
  rw [hp3]
  simp only [show (3 : ℕ) - 1 = 2 from rfl, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    hlk 0 (by norm_num), hlk 1 (by norm_num), hlk 2 (by norm_num), add_zero, hdF]
  linarith

/-- **Table 5.4 for key 2**: `chf ≤ 8/3` at a face of length `11 ≤ n ≤ 128` (both orientations). -/
theorem t54m_key2 (H : HK.HKData G) {f : H.ρ.Face} (n : ℕ) (hL : H.ρ.faceLen f = n) (h11 : 11 ≤ n)
    (h128 : n ≤ 128) (c : Cluster H f) (hc : c ∈ PiF H f) (m : Bool) (hT : c.T = Tree.tdxKeyT 2 m) :
    chf H c ≤ 8 / 3 := by
  cases m
  · refine (k2f_chf H n hL h11 h128 c hc hT).trans ?_
    split_ifs <;> norm_num
  · refine (k2t_chf H n hL h11 h128 c hc hT).trans ?_
    split_ifs <;> norm_num

end Erdos64.Planar.Top.T54M

end

#print axioms Erdos64.Planar.Top.T54M.k2f_chf
#print axioms Erdos64.Planar.Top.T54M.k2t_chf
#print axioms Erdos64.Planar.Top.T54M.t54m_key2
