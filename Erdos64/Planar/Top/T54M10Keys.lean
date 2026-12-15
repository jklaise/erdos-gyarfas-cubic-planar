/-
Erdős Problem 64 for cubic planar graphs: Table 5.4 at a face of length 10 for the keys allowed at 10 (agent T54M,
2026-12-04).
-/
module

public import Erdos64.Planar.Top.T54M10Drive
public import Erdos64.Planar.Top.T54M10Rival
public import Erdos64.Planar.Top.T54MKeyU
public import Erdos64.Planar.Top.T54MKeysC

/-!
# The keys allowed at length 10

`drive10`: the driver `chf_drive10` with the link cap `1`, the pairs of `cnsSetB` (`pairsB`, every length) and no
Rule-5(b) flags. Per key (both orientations) at a face of length 10, with the finite checks of `T54M10Tab.lean`:
* key 1 `(3)`: `4/3`, and `6/5` when neither end face has length 10;
* key 2 `(3,5)`: `7/3`. Rule 4(b) is off at the 3-face (`k2f_r4off10`, `k2t_r4off10`): by `k2f_rival10`,
  `k2t_rival10` the only other 3-face next to the 5-face would be the end face, and that is not a 3-face;
* key 3 `(5)`: `1`; key 4 `(3,5,3)`: `8/3` (the window at length 10); key 5 `(6,3,6)`: `10/3`;
* key 8 `(3,5,6,3)`: `4`. Rule 4(b) is off at the 3-face next to the 5-face (`k8f_r4off10`, `k8t_r4off10`): by
  `p5_only3_356`, `p5_only3_653` that 3-face is the only 3-face next to the 5-face, and the end face is not a 5-face;
* key 11 `(3,6)`: `2`; key 12 `(3,6,5)`: `8/3`; key 21 `(3,5^3)`: `8/3`; key 26: `2`.
-/

@[expose] public section

namespace Erdos64.Planar.Top.T54M

open SimpleGraph Finset HK.S5 HK.S3 Top.Brg L72

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- A flag list with one flag at `i`: a set flag is at `i`. -/
theorem t10_flag (l : List Bool) (i : ℕ) (hl : ∀ k < l.length, l.getD k false = true → k = i) (j : ℕ)
    (h : l.getD j false = true) : j = i := by
  by_cases hj : j < l.length
  · exact hl j hj h
  · have hn : l[j]? = none := List.getElem?_eq_none (by omega)
    rw [List.getD_eq_getElem?_getD, hn] at h
    exact absurd h Bool.false_ne_true

/-- **The driver at length 10** with the link cap `1`, the pairs of `cnsSetB` and no Rule-5(b) flags. -/
theorem drive10 (H : HK.HKData G) (d₀ : G.Dart) (hn : H.ρ.faceLen (H.ρ.face d₀) = 10)
    (c : Cluster H (H.ρ.face d₀)) (hc : c ∈ PiF H (H.ρ.face d₀)) (k : ℕ) (m : Bool)
    (hT : c.T = Tree.tdxKeyT k m) (hk1 : 1 ≤ k) (hk36 : k ≤ 36) (hk27 : k ≠ 27)
    (rs : List ℕ) (sf o4 wn w0 wk r4 : List Bool) (cls : ℕ → ℕ → Bool) (u : ℚ)
    (hr4 : ∀ j, j + 1 < c.T.path.length → c.T.rowSizes.getD j 0 = 3 → r4.getD j false = true →
      ((nz H (H.ρ.fdart c.d₀ j).symm 1 = 5 ∧ 10 ≤ nz H (H.ρ.fdart c.d₀ j).symm 2) ∨
        (nz H (H.ρ.fdart c.d₀ j).symm 2 = 5 ∧ 10 ≤ nz H (H.ρ.fdart c.d₀ j).symm 1)) →
      ¬ R4bcond H (H.ρ.fdart c.d₀ j).symm)
    (hcls : cls (cl (H.ρ.faceLen (H.ρ.nbr c.d₀ (H.ρ.faceLen (H.ρ.face d₀) - 1))))
      (cl (H.ρ.faceLen (H.ρ.nbr c.d₀ (c.T.path.length - 1)))) = true)
    (hdat : DatW (Tree.tdxKeyT k m) rs sf o4 wn w0 wk)
    (hfin : FinY10 rs sf o4 wn w0 wk (fun _ => 1) [] r4 cls u) : chf H c ≤ u :=
  chf_drive10 H d₀ hn _ (pairsB H _) c hc k m hT (hcovB k hk1 hk36 hk27) rs sf o4 wn w0 wk (fun _ => 1) [] r4
    cls u (fun i _ => S1315.lnk_le_one H _)
    (fun j _ _ h5 => absurd ((t54u_nil_getD j).symm.trans h5) (by decide)) hr4 hcls hdat hfin

/-! ### Rule 4(b) is off at the keys 2 and 8 -/

theorem k2f_r4off10 (H : HK.HKData G) (d₀ : G.Dart) (hn : H.ρ.faceLen (H.ρ.face d₀) = 10)
    (c : Cluster H (H.ρ.face d₀)) (hc : c ∈ PiF H (H.ρ.face d₀)) (hT : c.T = Tree.tdxKeyT 2 false) :
    ¬ R4bcond H (H.ρ.fdart c.d₀ 0).symm := by
  have hn1 : 1 ≤ H.ρ.faceLen (H.ρ.face d₀) := by omega
  have h4 : 4 ≤ H.ρ.faceLen (H.ρ.face d₀) := by omega
  obtain ⟨hp3, hr0, -⟩ := S12.rows_k2f c hT
  have hS := pairsB H (H.ρ.faceLen (H.ρ.face d₀))
  have hcov := hcovB (H := H) (f := H.ρ.face d₀) 2 (by norm_num) (by norm_num) (by norm_num)
  have hX5 := endX5_start H _ h4 _ hS rfl c hc 2 false hT hcov (by omega)
    (S14.endNoB_spec (show S14.endNoB c.T 5 0 = true by rw [hT]; decide +kernel) ⟨0, by omega⟩ rfl)
  have hXk3' := endX3_end H _ h4 _ hS rfl c hc 2 false hT hcov (by omega)
    (S14.endNoB_spec (show S14.endNoB c.T 3 2 = true by rw [hT]; decide +kernel) ⟨c.T.path.length - 1, by omega⟩
      (show c.T.path.length - 1 = 2 by omega))
  have hXk3 : H.ρ.faceLen (H.ρ.nbr c.d₀ 2) ≠ 3 := by rw [hp3] at hXk3'; exact hXk3'
  have hpre0 : H.ρ.nbr (H.ρ.fdart c.d₀ (H.ρ.faceLen (H.ρ.face d₀) - 1)) (0 + 1) = H.ρ.nbr c.d₀ 0 :=
    nbr_pre c hn1 0
  have hpre1 : H.ρ.nbr (H.ρ.fdart c.d₀ (H.ρ.faceLen (H.ρ.face d₀) - 1)) (0 + 1 + 1) = H.ρ.nbr c.d₀ 1 :=
    nbr_pre c hn1 1
  have h3P : H.ρ.faceLen (H.ρ.nbr (H.ρ.fdart c.d₀ (H.ρ.faceLen (H.ρ.face d₀) - 1)) (0 + 1)) = 3 := by
    rw [hpre0]; exact hr0
  have hnz0 : nz H (H.ρ.fdart (H.ρ.fdart c.d₀ (H.ρ.faceLen (H.ρ.face d₀) - 1)) (0 + 1)).symm 0 = 10 :=
    (S12.nz_symm_zero H _ (0 + 1)).trans ((congrArg H.ρ.faceLen (face_pre c)).trans hn)
  have hnz1 : nz H (H.ρ.fdart (H.ρ.fdart c.d₀ (H.ρ.faceLen (H.ρ.face d₀) - 1)) (0 + 1)).symm 1 =
      H.ρ.faceLen (H.ρ.nbr c.d₀ (H.ρ.faceLen (H.ρ.face d₀) - 1)) := S12.nz_symm_one H _ 0
  have hnb2 : H.ρ.nbr (H.ρ.fdart (H.ρ.fdart c.d₀ (H.ρ.faceLen (H.ρ.face d₀) - 1)) (0 + 1)).symm 2 =
      H.ρ.nbr c.d₀ 1 := (S12.nbr_symm_last H _ (0 + 1) 2 h3P).trans hpre1
  rw [← fdart_pre c hn1 0]
  rintro ⟨p, hp, hp5, g, hg3, hgT, hadj⟩
  interval_cases p
  · rw [hnz0] at hp5; omega
  · rw [hnz1] at hp5; exact hX5 hp5
  · rw [hnb2] at hadj
    have hg2 := k2f_rival10 H c hc hT (by omega) g hg3 (fun h => hgT (h.trans hpre0.symm)) hadj.2
    rw [hg2] at hg3
    exact hXk3 hg3

theorem k2t_r4off10 (H : HK.HKData G) (d₀ : G.Dart) (hn : H.ρ.faceLen (H.ρ.face d₀) = 10)
    (c : Cluster H (H.ρ.face d₀)) (hc : c ∈ PiF H (H.ρ.face d₀)) (hT : c.T = Tree.tdxKeyT 2 true) :
    ¬ R4bcond H (H.ρ.fdart c.d₀ 1).symm := by
  have h4 : 4 ≤ H.ρ.faceLen (H.ρ.face d₀) := by omega
  obtain ⟨hp3, -, hr1⟩ := S12.rows_k2t c hT
  have hS := pairsB H (H.ρ.faceLen (H.ρ.face d₀))
  have hcov := hcovB (H := H) (f := H.ρ.face d₀) 2 (by norm_num) (by norm_num) (by norm_num)
  have hX3 := endX3_start H _ h4 _ hS rfl c hc 2 true hT hcov (by omega)
    (S14.endNoB_spec (show S14.endNoB c.T 3 0 = true by rw [hT]; decide +kernel) ⟨0, by omega⟩ rfl)
  have hXk5' := endX5_end H _ h4 _ hS rfl c hc 2 true hT hcov (by omega)
    (S14.endNoB_spec (show S14.endNoB c.T 5 2 = true by rw [hT]; decide +kernel) ⟨c.T.path.length - 1, by omega⟩
      (show c.T.path.length - 1 = 2 by omega))
  have hXk5 : H.ρ.faceLen (H.ρ.nbr c.d₀ 2) ≠ 5 := by rw [hp3] at hXk5'; exact hXk5'
  have h3c : H.ρ.faceLen (H.ρ.nbr c.d₀ (0 + 1)) = 3 := hr1
  have hnz0 : nz H (H.ρ.fdart c.d₀ (0 + 1)).symm 0 = 10 :=
    (S12.nz_symm_zero H _ (0 + 1)).trans ((congrArg H.ρ.faceLen c.face_d₀).trans hn)
  have hnz2 : nz H (H.ρ.fdart c.d₀ (0 + 1)).symm 2 = H.ρ.faceLen (H.ρ.nbr c.d₀ 2) :=
    S12.nz_symm_last H c.d₀ (0 + 1) 2 h3c
  have hnb1 : H.ρ.nbr (H.ρ.fdart c.d₀ (0 + 1)).symm 1 = H.ρ.nbr c.d₀ 0 := S12.nbr_symm_one H c.d₀ 0
  show ¬ R4bcond H (H.ρ.fdart c.d₀ (0 + 1)).symm
  rintro ⟨p, hp, hp5, g, hg3, hgT, hadj⟩
  interval_cases p
  · rw [hnz0] at hp5; omega
  · rw [hnb1] at hadj
    have hg2 := k2t_rival10 H c hc hT (by omega) g hg3 hgT hadj.2
    rw [hg2] at hg3
    exact hX3 hg3
  · rw [hnz2] at hp5; exact hXk5 hp5

theorem k8f_r4off10 (H : HK.HKData G) (d₀ : G.Dart) (hn : H.ρ.faceLen (H.ρ.face d₀) = 10)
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
    rw [face_pre c, hn]; norm_num
  have hnz0 : nz H (H.ρ.fdart (H.ρ.fdart c.d₀ (H.ρ.faceLen (H.ρ.face d₀) - 1)) (0 + 1)).symm 0 = 10 :=
    (S12.nz_symm_zero H _ (0 + 1)).trans ((congrArg H.ρ.faceLen (face_pre c)).trans hn)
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

theorem k8t_r4off10 (H : HK.HKData G) (d₀ : G.Dart) (hn : H.ρ.faceLen (H.ρ.face d₀) = 10)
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
  have hf : H.ρ.faceLen (H.ρ.face c.d₀) ≠ 3 := by rw [c.face_d₀, hn]; norm_num
  have hnz0 : nz H (H.ρ.fdart c.d₀ 3).symm 0 = 10 :=
    (S12.nz_symm_zero H _ 3).trans ((congrArg H.ρ.faceLen c.face_d₀).trans hn)
  have hnb1 : H.ρ.nbr (H.ρ.fdart c.d₀ 3).symm 1 = H.ρ.nbr c.d₀ 2 := S12.nbr_symm_one H c.d₀ 2
  have hnz2 : nz H (H.ρ.fdart c.d₀ 3).symm 2 = H.ρ.faceLen (H.ρ.nbr c.d₀ 4) :=
    S12.nz_symm_last H c.d₀ 3 2 e3
  rintro ⟨p, hp, hp5, g, hg3, hgT, hadj⟩
  interval_cases p
  · rw [hnz0] at hp5; omega
  · rw [hnb1] at hadj
    exact hgT (p5_only3_653 H c.d₀ hf e1 e2 e3 g hg3 hadj.2)
  · rw [hnz2] at hp5; exact hXk5 hp5

/-! ### The key bounds at length 10 -/

theorem t54m10_key1 (H : HK.HKData G) (d₀ : G.Dart) (hn : H.ρ.faceLen (H.ρ.face d₀) = 10)
    (c : Cluster H (H.ρ.face d₀)) (hc : c ∈ PiF H (H.ρ.face d₀)) (m : Bool)
    (hT : c.T = Tree.tdxKeyT 1 m) : chf H c ≤ 4 / 3 := by
  cases m
  · exact drive10 H d₀ hn c hc 1 false hT (by norm_num) (by norm_num) (by norm_num) _ _ _ _ _ _ []
      (fun _ _ => true) (4 / 3) (fun j _ _ h4 => absurd ((t54u_nil_getD j).symm.trans h4) (by decide)) rfl
      t54mdat_1f t54m10_fin_1
  · exact drive10 H d₀ hn c hc 1 true hT (by norm_num) (by norm_num) (by norm_num) _ _ _ _ _ _ []
      (fun _ _ => true) (4 / 3) (fun j _ _ h4 => absurd ((t54u_nil_getD j).symm.trans h4) (by decide)) rfl
      t54mdat_1t t54m10_fin_1

/-- Key 1 when neither end face has length 10: `6/5`. -/
theorem t54m10_key1n (H : HK.HKData G) (d₀ : G.Dart) (hn : H.ρ.faceLen (H.ρ.face d₀) = 10)
    (c : Cluster H (H.ρ.face d₀)) (hc : c ∈ PiF H (H.ρ.face d₀)) (m : Bool)
    (hT : c.T = Tree.tdxKeyT 1 m)
    (h0 : H.ρ.faceLen (H.ρ.nbr c.d₀ (H.ρ.faceLen (H.ρ.face d₀) - 1)) ≠ 10)
    (hk : H.ρ.faceLen (H.ρ.nbr c.d₀ (c.T.path.length - 1)) ≠ 10) : chf H c ≤ 6 / 5 := by
  have hcls : (fun a b : ℕ => decide (a ≠ 10 ∧ b ≠ 10))
      (cl (H.ρ.faceLen (H.ρ.nbr c.d₀ (H.ρ.faceLen (H.ρ.face d₀) - 1))))
      (cl (H.ρ.faceLen (H.ρ.nbr c.d₀ (c.T.path.length - 1)))) = true :=
    decide_eq_true ⟨cl_ne _ _ (by norm_num) h0, cl_ne _ _ (by norm_num) hk⟩
  cases m
  · exact drive10 H d₀ hn c hc 1 false hT (by norm_num) (by norm_num) (by norm_num) _ _ _ _ _ _ []
      (fun a b => decide (a ≠ 10 ∧ b ≠ 10)) (6 / 5)
      (fun j _ _ h4 => absurd ((t54u_nil_getD j).symm.trans h4) (by decide)) hcls t54mdat_1f t54m10_fin_1n
  · exact drive10 H d₀ hn c hc 1 true hT (by norm_num) (by norm_num) (by norm_num) _ _ _ _ _ _ []
      (fun a b => decide (a ≠ 10 ∧ b ≠ 10)) (6 / 5)
      (fun j _ _ h4 => absurd ((t54u_nil_getD j).symm.trans h4) (by decide)) hcls t54mdat_1t t54m10_fin_1n

theorem t54m10_key2 (H : HK.HKData G) (d₀ : G.Dart) (hn : H.ρ.faceLen (H.ρ.face d₀) = 10)
    (c : Cluster H (H.ρ.face d₀)) (hc : c ∈ PiF H (H.ρ.face d₀)) (m : Bool)
    (hT : c.T = Tree.tdxKeyT 2 m) : chf H c ≤ 7 / 3 := by
  cases m
  · exact drive10 H d₀ hn c hc 2 false hT (by norm_num) (by norm_num) (by norm_num) _ _ _ _ _ _ [true]
      (fun _ _ => true) (7 / 3)
      (fun j _ _ h4 _ => by
        have hj := t10_flag [true] 0 (by decide) j h4
        subst hj
        exact k2f_r4off10 H d₀ hn c hc hT) rfl t54mdat_2f t54m10_fin_2f
  · exact drive10 H d₀ hn c hc 2 true hT (by norm_num) (by norm_num) (by norm_num) _ _ _ _ _ _ [false, true]
      (fun _ _ => true) (7 / 3)
      (fun j _ _ h4 _ => by
        have hj := t10_flag [false, true] 1 (by decide) j h4
        subst hj
        exact k2t_r4off10 H d₀ hn c hc hT) rfl t54mdat_2t t54m10_fin_2t

theorem t54m10_key3 (H : HK.HKData G) (d₀ : G.Dart) (hn : H.ρ.faceLen (H.ρ.face d₀) = 10)
    (c : Cluster H (H.ρ.face d₀)) (hc : c ∈ PiF H (H.ρ.face d₀)) (m : Bool)
    (hT : c.T = Tree.tdxKeyT 3 m) : chf H c ≤ 1 := by
  cases m
  · exact drive10 H d₀ hn c hc 3 false hT (by norm_num) (by norm_num) (by norm_num) _ _ _ _ _ _ []
      (fun _ _ => true) 1 (fun j _ _ h4 => absurd ((t54u_nil_getD j).symm.trans h4) (by decide)) rfl
      t54mdat_3f t54m10_fin_3
  · exact drive10 H d₀ hn c hc 3 true hT (by norm_num) (by norm_num) (by norm_num) _ _ _ _ _ _ []
      (fun _ _ => true) 1 (fun j _ _ h4 => absurd ((t54u_nil_getD j).symm.trans h4) (by decide)) rfl
      t54mdat_3t t54m10_fin_3

theorem t54m10_key4 (H : HK.HKData G) (d₀ : G.Dart) (hn : H.ρ.faceLen (H.ρ.face d₀) = 10)
    (c : Cluster H (H.ρ.face d₀)) (hc : c ∈ PiF H (H.ρ.face d₀)) (m : Bool)
    (hT : c.T = Tree.tdxKeyT 4 m) : chf H c ≤ 8 / 3 := by
  cases m
  · exact drive10 H d₀ hn c hc 4 false hT (by norm_num) (by norm_num) (by norm_num) _ _ _ _ _ _ []
      (fun _ _ => true) (8 / 3) (fun j _ _ h4 => absurd ((t54u_nil_getD j).symm.trans h4) (by decide)) rfl
      t54mdat_4f t54m10_fin_4
  · exact drive10 H d₀ hn c hc 4 true hT (by norm_num) (by norm_num) (by norm_num) _ _ _ _ _ _ []
      (fun _ _ => true) (8 / 3) (fun j _ _ h4 => absurd ((t54u_nil_getD j).symm.trans h4) (by decide)) rfl
      t54mdat_4t t54m10_fin_4

theorem t54m10_key5 (H : HK.HKData G) (d₀ : G.Dart) (hn : H.ρ.faceLen (H.ρ.face d₀) = 10)
    (c : Cluster H (H.ρ.face d₀)) (hc : c ∈ PiF H (H.ρ.face d₀)) (m : Bool)
    (hT : c.T = Tree.tdxKeyT 5 m) : chf H c ≤ 10 / 3 := by
  cases m
  · exact drive10 H d₀ hn c hc 5 false hT (by norm_num) (by norm_num) (by norm_num) _ _ _ _ _ _ []
      (fun _ _ => true) (10 / 3) (fun j _ _ h4 => absurd ((t54u_nil_getD j).symm.trans h4) (by decide)) rfl
      t54mdat_5f t54m10_fin_5
  · exact drive10 H d₀ hn c hc 5 true hT (by norm_num) (by norm_num) (by norm_num) _ _ _ _ _ _ []
      (fun _ _ => true) (10 / 3) (fun j _ _ h4 => absurd ((t54u_nil_getD j).symm.trans h4) (by decide)) rfl
      t54mdat_5t t54m10_fin_5

theorem t54m10_key8 (H : HK.HKData G) (d₀ : G.Dart) (hn : H.ρ.faceLen (H.ρ.face d₀) = 10)
    (c : Cluster H (H.ρ.face d₀)) (hc : c ∈ PiF H (H.ρ.face d₀)) (m : Bool)
    (hT : c.T = Tree.tdxKeyT 8 m) : chf H c ≤ 4 := by
  cases m
  · exact drive10 H d₀ hn c hc 8 false hT (by norm_num) (by norm_num) (by norm_num) _ _ _ _ _ _ [true]
      (fun _ _ => true) 4
      (fun j _ _ h4 _ => by
        have hj := t10_flag [true] 0 (by decide) j h4
        subst hj
        exact k8f_r4off10 H d₀ hn c hc hT) rfl t54mdat_8f t54m10_fin_8f
  · exact drive10 H d₀ hn c hc 8 true hT (by norm_num) (by norm_num) (by norm_num) _ _ _ _ _ _
      [false, false, false, true] (fun _ _ => true) 4
      (fun j _ _ h4 _ => by
        have hj := t10_flag [false, false, false, true] 3 (by decide) j h4
        subst hj
        exact k8t_r4off10 H d₀ hn c hc hT) rfl t54mdat_8t t54m10_fin_8t

theorem t54m10_key11 (H : HK.HKData G) (d₀ : G.Dart) (hn : H.ρ.faceLen (H.ρ.face d₀) = 10)
    (c : Cluster H (H.ρ.face d₀)) (hc : c ∈ PiF H (H.ρ.face d₀)) (m : Bool)
    (hT : c.T = Tree.tdxKeyT 11 m) : chf H c ≤ 2 := by
  cases m
  · exact drive10 H d₀ hn c hc 11 false hT (by norm_num) (by norm_num) (by norm_num) _ _ _ _ _ _ []
      (fun _ _ => true) 2 (fun j _ _ h4 => absurd ((t54u_nil_getD j).symm.trans h4) (by decide)) rfl
      t54mdat_11f t54m10_fin_11f
  · exact drive10 H d₀ hn c hc 11 true hT (by norm_num) (by norm_num) (by norm_num) _ _ _ _ _ _ []
      (fun _ _ => true) 2 (fun j _ _ h4 => absurd ((t54u_nil_getD j).symm.trans h4) (by decide)) rfl
      t54mdat_11t t54m10_fin_11t

theorem t54m10_key12 (H : HK.HKData G) (d₀ : G.Dart) (hn : H.ρ.faceLen (H.ρ.face d₀) = 10)
    (c : Cluster H (H.ρ.face d₀)) (hc : c ∈ PiF H (H.ρ.face d₀)) (m : Bool)
    (hT : c.T = Tree.tdxKeyT 12 m) : chf H c ≤ 8 / 3 := by
  cases m
  · exact drive10 H d₀ hn c hc 12 false hT (by norm_num) (by norm_num) (by norm_num) _ _ _ _ _ _ []
      (fun _ _ => true) (8 / 3) (fun j _ _ h4 => absurd ((t54u_nil_getD j).symm.trans h4) (by decide)) rfl
      t54mdat_12f t54m10_fin_12f
  · exact drive10 H d₀ hn c hc 12 true hT (by norm_num) (by norm_num) (by norm_num) _ _ _ _ _ _ []
      (fun _ _ => true) (8 / 3) (fun j _ _ h4 => absurd ((t54u_nil_getD j).symm.trans h4) (by decide)) rfl
      t54mdat_12t t54m10_fin_12t

theorem t54m10_key21 (H : HK.HKData G) (d₀ : G.Dart) (hn : H.ρ.faceLen (H.ρ.face d₀) = 10)
    (c : Cluster H (H.ρ.face d₀)) (hc : c ∈ PiF H (H.ρ.face d₀)) (m : Bool)
    (hT : c.T = Tree.tdxKeyT 21 m) : chf H c ≤ 8 / 3 := by
  cases m
  · exact drive10 H d₀ hn c hc 21 false hT (by norm_num) (by norm_num) (by norm_num) _ _ _ _ _ _ []
      (fun _ _ => true) (8 / 3) (fun j _ _ h4 => absurd ((t54u_nil_getD j).symm.trans h4) (by decide)) rfl
      t54mdat_21f t54m10_fin_21f
  · exact drive10 H d₀ hn c hc 21 true hT (by norm_num) (by norm_num) (by norm_num) _ _ _ _ _ _ []
      (fun _ _ => true) (8 / 3) (fun j _ _ h4 => absurd ((t54u_nil_getD j).symm.trans h4) (by decide)) rfl
      t54mdat_21t t54m10_fin_21t

theorem t54m10_key26 (H : HK.HKData G) (d₀ : G.Dart) (hn : H.ρ.faceLen (H.ρ.face d₀) = 10)
    (c : Cluster H (H.ρ.face d₀)) (hc : c ∈ PiF H (H.ρ.face d₀)) (m : Bool)
    (hT : c.T = Tree.tdxKeyT 26 m) : chf H c ≤ 2 := by
  cases m
  · exact drive10 H d₀ hn c hc 26 false hT (by norm_num) (by norm_num) (by norm_num) _ _ _ _ _ _ []
      (fun _ _ => true) 2 (fun j _ _ h4 => absurd ((t54u_nil_getD j).symm.trans h4) (by decide)) rfl
      t54mdat_26f t54m10_fin_26
  · exact drive10 H d₀ hn c hc 26 true hT (by norm_num) (by norm_num) (by norm_num) _ _ _ _ _ _ []
      (fun _ _ => true) 2 (fun j _ _ h4 => absurd ((t54u_nil_getD j).symm.trans h4) (by decide)) rfl
      t54mdat_26t t54m10_fin_26

end Erdos64.Planar.Top.T54M

end

#print axioms Erdos64.Planar.Top.T54M.t10_flag
#print axioms Erdos64.Planar.Top.T54M.drive10
#print axioms Erdos64.Planar.Top.T54M.k2f_r4off10
#print axioms Erdos64.Planar.Top.T54M.k2t_r4off10
#print axioms Erdos64.Planar.Top.T54M.k8f_r4off10
#print axioms Erdos64.Planar.Top.T54M.k8t_r4off10
#print axioms Erdos64.Planar.Top.T54M.t54m10_key1
#print axioms Erdos64.Planar.Top.T54M.t54m10_key1n
#print axioms Erdos64.Planar.Top.T54M.t54m10_key2
#print axioms Erdos64.Planar.Top.T54M.t54m10_key3
#print axioms Erdos64.Planar.Top.T54M.t54m10_key4
#print axioms Erdos64.Planar.Top.T54M.t54m10_key5
#print axioms Erdos64.Planar.Top.T54M.t54m10_key8
#print axioms Erdos64.Planar.Top.T54M.t54m10_key11
#print axioms Erdos64.Planar.Top.T54M.t54m10_key12
#print axioms Erdos64.Planar.Top.T54M.t54m10_key21
#print axioms Erdos64.Planar.Top.T54M.t54m10_key26
