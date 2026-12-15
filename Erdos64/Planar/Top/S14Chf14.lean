/-
Erdős Problem 64 for cubic planar graphs: the chf table at length 14 for nine keys (agent S14, 2026-12-02).
-/
module

public import Erdos64.Planar.Top.S14Face14
public import Erdos64.Planar.Top.S14OT4
public import Erdos64.Planar.HK.S3.LgiClusterFive

/-!
# The chf table at length 14 for the keys 3, 5, 6, 19, 22, 23, 25, 26, 36

* `face35_attr`: a 3- or 5-face across a dart of `f` whose tail or head is on the path of `c ∈ Π_f` is a face of `c`,
  given the pairs at the length of `f` for the key of `c` (the face is a cluster of type `(3)` or `(5)`; `m2_core`
  puts its `f`-edge on the path of a cluster `Y ∈ Π_f` above it; `brg_bridge_S` gives `F(c) = F(Y)`).
* `endX_ne3_start`, `endX_ne3_end`: so the faces across the `f`-edges just before and after the path of `c` are not
  3-faces when the type has no 3-face through the end vertex (`endChkB`).
* `chf_le_tab14`: then every own amount is read from the rows (`1/3` at the two ends), every 3-row inside the path
  sends `T3 14` of its two neighbouring rows, every OT4-free 5-row sends at most `1/3` (`ot4_dir_le`), and
  `chf ≤ tab14`, a number computed from the type.
* `s14_chf9`: `tab14 ≤ u14` for the nine keys `3, 5, 6, 19, 22, 23, 25, 26, 36` in both orientations.
-/

@[expose] public section

namespace Erdos64.Planar.Top.S14

open SimpleGraph Finset HK.S5 HK.S3 Top.Brg

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-! ### Attribution of a 3- or 5-face at the path -/

/-- **A 3- or 5-face across a dart of `f` that touches the path of `c ∈ Π_f` is a face of `c`.** -/
theorem face35_attr (H : HK.HKData G) (n : ℕ) (h4 : 4 ≤ n) (S : Set (ℕ × ℕ))
    (hS : ∀ p ∈ S, TdxPairAt H n p.1 p.2) {f : H.ρ.Face} (hL : H.ρ.faceLen f = n)
    (c : Cluster H f) (hc : c ∈ PiF H f) (kc : ℕ) (mc : Bool) (hT : c.T = Tree.tdxKeyT kc mc)
    (hcov : ∀ (c' : Cluster H f) (k' : ℕ) (m' : Bool), c'.T = Tree.tdxKeyT k' m' → 1 ≤ k' → k' ≤ 36 →
      Tree.cnsSort kc k' ∈ S)
    (d : G.Dart) (hdf : H.ρ.face d = f)
    (h35 : H.ρ.faceLen (H.ρ.face d.symm) = 3 ∨ H.ρ.faceLen (H.ρ.face d.symm) = 5)
    (hv : d.fst ∈ c.pathVerts ∨ d.snd ∈ c.pathVerts) : H.ρ.face d.symm ∈ c.faceSet := by
  subst hdf
  have hg : ∃ c1 : Cluster H (H.ρ.face d), H.ρ.face d.symm ∈ c1.faceSet := by
    rcases h35 with h3 | h5
    · obtain ⟨c1, -, hfs⟩ := exists_cluster_three H d h3
      exact ⟨c1, by rw [hfs]; exact Finset.mem_singleton_self _⟩
    · obtain ⟨c1, -, -, hfs⟩ := lgi_exists_cluster_five H d h5
      exact ⟨c1, by rw [hfs]; exact Finset.mem_singleton_self _⟩
  obtain ⟨c1, hc1⟩ := hg
  obtain ⟨Y, hY, hsub⟩ := exists_mem_piF H _ c1
  obtain ⟨i, hi, hdi⟩ := Tree.m2_core Y (by omega) rfl (hsub hc1) h35
  have hY0 : d.fst ∈ Y.pathVerts := by
    have e : d.fst = H.ρ.fvert Y.d₀ i := congrArg (fun x : G.Dart => x.fst) hdi
    rw [e]
    exact S12.fvert_mem_pathVerts Y i (by omega)
  have hY1 : d.snd ∈ Y.pathVerts := by
    have e : d.snd = (H.ρ.fdart Y.d₀ i).snd := congrArg (fun x : G.Dart => x.snd) hdi
    rw [e, H.ρ.snd_fdart]
    exact S12.fvert_mem_pathVerts Y (i + 1) hi
  obtain ⟨kY, hk1, hk36, mY, hTY⟩ := Tree.tdx_type_cases Y.T Y.mem
  have hcv := hcov Y kY mY hTY hk1 hk36
  rcases hv with hv | hv
  · rw [brg_bridge_S H n S hS hL c Y hc hY _ hv hY0 kc kY mc mY hT hTY hcv]
    exact hsub hc1
  · rw [brg_bridge_S H n S hS hL c Y hc hY _ hv hY1 kc kY mc mY hT hTY hcv]
    exact hsub hc1

/-- No type face through the vertex `t` has length 3. -/
def no3B (T : ClusterType) (t : Fin T.n) : Bool :=
  (List.finRange T.faces.length).all fun m => !(decide (t ∈ T.faces.get m)) || decide ((T.faces.get m).length ≠ 3)

theorem no3B_spec {T : ClusterType} {t : Fin T.n} (h : no3B T t = true) (m : Fin T.faces.length)
    (ht : t ∈ T.faces.get m) : (T.faces.get m).length ≠ 3 := by
  unfold no3B at h
  simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    decide_eq_true_eq] at h
  rcases h m (List.mem_finRange m) with h | h
  · exact absurd ht h
  · exact h

/-- **The face across a dart of `f` at an end vertex of the path with no type 3-face through it is not a 3-face.** -/
theorem endX_ne3 (H : HK.HKData G) (n : ℕ) (h4 : 4 ≤ n) (S : Set (ℕ × ℕ))
    (hS : ∀ p ∈ S, TdxPairAt H n p.1 p.2) {f : H.ρ.Face} (hL : H.ρ.faceLen f = n)
    (c : Cluster H f) (hc : c ∈ PiF H f) (kc : ℕ) (mc : Bool) (hT : c.T = Tree.tdxKeyT kc mc)
    (hcov : ∀ (c' : Cluster H f) (k' : ℕ) (m' : Bool), c'.T = Tree.tdxKeyT k' m' → 1 ≤ k' → k' ≤ 36 →
      Tree.cnsSort kc k' ∈ S)
    (d : G.Dart) (hdf : H.ρ.face d = f) (j : Fin c.T.path.length)
    (hj : c.φ (c.T.path.get j) = d.fst ∨ c.φ (c.T.path.get j) = d.snd)
    (hno : no3B c.T (c.T.path.get j) = true) : H.ρ.faceLen (H.ρ.face d.symm) ≠ 3 := by
  intro h3
  have hpv : c.φ (c.T.path.get j) ∈ c.pathVerts := List.mem_map.2 ⟨_, List.get_mem _ _, rfl⟩
  have hv : d.fst ∈ c.pathVerts ∨ d.snd ∈ c.pathVerts := by
    rcases hj with h | h
    · left
      rw [← h]
      exact hpv
    · right
      rw [← h]
      exact hpv
  have hX := face35_attr H n h4 S hS hL c hc kc mc hT hcov d hdf (Or.inl h3) hv
  obtain ⟨m, hm⟩ := (c.mem_faceSet_iff _).1 hX
  have hin : c.φ (c.T.path.get j) ∈ H.ρ.faceVerts (H.ρ.face d.symm) := by
    rcases hj with h | h
    · rw [h]
      exact H.ρ.snd_mem_faceVerts d.symm
    · rw [h]
      exact H.ρ.fst_mem_faceVerts d.symm
  have hmem : c.T.path.get j ∈ c.T.faces.get m := by
    rw [c.mem_face_iff m, hm]
    exact hin
  have hlen : (c.T.faces.get m).length = 3 := by
    rw [← c.dart_len m, hm]
    exact h3
  exact no3B_spec hno m hmem hlen

/-! ### Local facts at length 14 -/

/-- The darts of `f` read from the dart before the path. -/
theorem fdart_pre14 {H : HK.HKData G} {F : H.ρ.Face} (c : Cluster H F) (hF : H.ρ.faceLen F = 14) (k : ℕ) :
    H.ρ.fdart (H.ρ.fdart c.d₀ 13) (k + 1) = H.ρ.fdart c.d₀ k := by
  rw [S12.fdart_fdart', show k + 1 + 13 = k + H.ρ.faceLen (H.ρ.face c.d₀) by rw [c.face_d₀]; omega,
    H.ρ.fdart_add_faceLen]

theorem nbr_pre14 {H : HK.HKData G} {F : H.ρ.Face} (c : Cluster H F) (hF : H.ρ.faceLen F = 14) (k : ℕ) :
    H.ρ.nbr (H.ρ.fdart c.d₀ 13) (k + 1) = H.ρ.nbr c.d₀ k := by
  show H.ρ.face (H.ρ.fdart (H.ρ.fdart c.d₀ 13) (k + 1)).symm = H.ρ.face (H.ρ.fdart c.d₀ k).symm
  rw [fdart_pre14 c hF k]

theorem faceLen_pre14 {H : HK.HKData G} {F : H.ρ.Face} (c : Cluster H F) (hF : H.ρ.faceLen F = 14) :
    H.ρ.faceLen (H.ρ.face (H.ρ.fdart c.d₀ 13)) = 14 := by
  rw [H.ρ.face_fdart, c.face_d₀]
  exact hF

open scoped Classical in
/-- The direct amount of a 3-face across the edge `k + 1` of a face of length 14. -/
theorem dir3_at14 (H : HK.HKData G) (d : G.Dart) (hL : H.ρ.faceLen (H.ρ.face d) = 14) (k : ℕ)
    (h3 : H.ρ.faceLen (H.ρ.nbr d (k + 1)) = 3) :
    dir H (H.ρ.fdart d (k + 1)).symm = T3 14 (H.ρ.faceLen (H.ρ.nbr d k))
      (H.ρ.faceLen (H.ρ.nbr d (k + 1 + 1)))
      (if R4bcond H (H.ρ.fdart d (k + 1)).symm then amt4b H (H.ρ.fdart d (k + 1)).symm else 1 / 2)
      (R5bcond H (H.ρ.fdart d (k + 1)).symm) := by
  rw [S12.dir_of_three H (H.ρ.fdart d (k + 1)).symm h3, dir3_eq_T3, S12.nz_symm_zero, S12.nz_symm_one,
    S12.nz_symm_last H d (k + 1) 2 h3, hL]

/-! ### Values of the rules at 14 -/

theorem T3_le43 (p q r : ℕ) (v4 : ℚ) (P5 : Prop) (hv : v4 ≤ 4 / 3) : T3 p q r v4 P5 ≤ 4 / 3 := by
  unfold T3
  split_ifs <;> linarith

theorem T3_14_66 (v4 : ℚ) (P5 : Prop) : T3 14 6 6 v4 P5 = 4 / 3 := by
  unfold T3 arr
  norm_num

theorem T3_14_69 (v4 : ℚ) (P5 : Prop) : T3 14 6 9 v4 P5 = 5 / 6 := by
  unfold T3 arr
  norm_num

theorem T3_14_96 (v4 : ℚ) (P5 : Prop) : T3 14 9 6 v4 P5 = 5 / 6 := by
  unfold T3 arr
  norm_num

/-- The bound of the direct amount of a 3-row at 14 between rows of lengths `q` and `r`. -/
def T3B14 (q r : ℕ) : ℚ :=
  if q = 6 ∧ r = 6 then 4 / 3 else if (q = 6 ∧ r = 9) ∨ (q = 9 ∧ r = 6) then 5 / 6 else 4 / 3

theorem T3_le_B14 (q r : ℕ) (v4 : ℚ) (P5 : Prop) (hv : v4 ≤ 5 / 6) : T3 14 q r v4 P5 ≤ T3B14 q r := by
  unfold T3B14
  split_ifs with h1 h2
  · obtain ⟨rfl, rfl⟩ := h1
    rw [T3_14_66]
  · rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [T3_14_69]
    · rw [T3_14_96]
  · exact T3_le43 _ _ _ _ _ (by linarith)

/-- `ownVal 14 a b r` with the Rule 14(b) branch at its maximum. -/
def ownV14 (a b : ℕ) : ℚ :=
  if (a = 3 ∧ 9 ≤ b) ∨ (b = 3 ∧ 9 ≤ a) then 1 / 2
  else if (a = 3 ∧ b = 6) ∨ (b = 3 ∧ a = 6) then 2 / 3
  else if (a = 3 ∧ b = 5) ∨ (b = 3 ∧ a = 5) then 1
  else 1 / 3

theorem ownVal14_le (a b : ℕ) (r : Prop) : ownVal 14 a b r ≤ ownV14 a b := by
  unfold ownVal P12 P13 P14 ownV14
  split_ifs <;> first | (exfalso; omega) | norm_num

/-! ### The charge bound at 14 -/

/-- The own bound at the path vertex `i`: `1/3` at the two ends, else read from the two rows. -/
def ownB14 (T : ClusterType) (i : ℕ) : ℚ :=
  if i = 0 ∨ i + 1 = T.path.length then 1 / 3 else ownV14 (T.rowSizes.getD i 0) (T.rowSizes.getD (i - 1) 0)

/-- The direct bound at the path edge `k`. -/
def dirB14 (T : ClusterType) (k : ℕ) : ℚ :=
  if T.rowSizes.getD k 0 = 5 then (if ot4ChkB T k then 1 / 3 else 2 / 3)
  else if T.rowSizes.getD k 0 = 3 then T3B14 (T.rowSizes.getD (k - 1) 0) (T.rowSizes.getD (k + 1) 0)
  else 0

/-- The charge bound of a type at 14. -/
def tab14 (T : ClusterType) : ℚ :=
  ((List.range T.path.length).map fun i => ownB14 T i + S1315.lnkB T i).sum +
    ((List.range (T.path.length - 1)).map fun k => dirB14 T k).sum

/-- **The charge of a cluster at 14 from its type.** -/
theorem chf_le_tab14 (H : HK.HKData G) {f : H.ρ.Face} (hF : H.ρ.faceLen f = 14) (c : Cluster H f)
    (hrow : S1315.rowChkP c.T) (hp2 : 2 ≤ c.T.path.length)
    (hA : ∀ i < c.T.path.length, lnk H (H.ρ.spoke c.d₀ i).symm ≠ 0 →
      H.ρ.face (H.ρ.rot (H.ρ.rot (H.ρ.spoke c.d₀ i).symm)) ∈ c.faceSet)
    (hX0 : H.ρ.faceLen (H.ρ.nbr c.d₀ 13) ≠ 3)
    (hX1 : H.ρ.faceLen (H.ρ.nbr c.d₀ (c.T.path.length - 1)) ≠ 3)
    (he0 : c.T.rowSizes.getD 0 0 ≠ 3) (he1 : c.T.rowSizes.getD (c.T.path.length - 2) 0 ≠ 3)
    (h3int : ∀ k < c.T.path.length - 1, c.T.rowSizes.getD k 0 = 3 → 1 ≤ k ∧ k + 2 < c.T.path.length)
    (h5 : ∀ k, k + 1 < c.T.path.length → c.T.rowSizes.getD k 0 = 5 → ot4ChkB c.T k = true →
      dir H (H.ρ.fdart c.d₀ k).symm ≤ 1 / 3) :
    chf H c ≤ tab14 c.T := by
  have hLe := faceLen_pre14 c hF
  have hown : ∀ i < c.T.path.length, ownAmt H (H.ρ.fdart c.d₀ i) ≤ ownB14 c.T i := by
    intro i hi
    rw [← fdart_pre14 c hF i, S12.ownAmt_succ, hLe, nbr_pre14 c hF i]
    unfold ownB14
    by_cases hend : i = 0 ∨ i + 1 = c.T.path.length
    · rw [if_pos hend]
      rcases hend with rfl | hlast
      · have h0 : H.ρ.faceLen (H.ρ.nbr c.d₀ 0) = c.T.rowSizes.getD 0 0 :=
          S1315.nbr_len_row c hrow 0 (by omega)
        have hx : H.ρ.nbr (H.ρ.fdart c.d₀ 13) 0 = H.ρ.nbr c.d₀ 13 := rfl
        rw [hx]
        exact le_of_eq (S1315.ownVal_third _ _ _ _ (by norm_num) (by rw [h0]; exact he0) hX0)
      · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
        rw [nbr_pre14 c hF j]
        have hj : H.ρ.faceLen (H.ρ.nbr c.d₀ j) = c.T.rowSizes.getD j 0 :=
          S1315.nbr_len_row c hrow j (by omega)
        have hX1' : H.ρ.faceLen (H.ρ.nbr c.d₀ (j + 1)) ≠ 3 := by
          rw [show j + 1 = c.T.path.length - 1 by omega]
          exact hX1
        have he1' : c.T.rowSizes.getD j 0 ≠ 3 := by
          rw [show j = c.T.path.length - 2 by omega]
          exact he1
        exact le_of_eq (S1315.ownVal_third _ _ _ _ (by norm_num) hX1' (by rw [hj]; exact he1'))
    · rw [if_neg hend]
      push_neg at hend
      obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      rw [nbr_pre14 c hF j, S1315.nbr_len_row c hrow (j + 1) (by omega), S1315.nbr_len_row c hrow j (by omega),
        Nat.add_sub_cancel]
      exact ownVal14_le _ _ _
  have hdir : ∀ k, k + 1 < c.T.path.length → dir H (H.ρ.fdart c.d₀ k).symm ≤ dirB14 c.T k := by
    intro k hk
    have hlen := S1315.nbr_len_row c hrow k hk
    unfold dirB14
    by_cases h5' : c.T.rowSizes.getD k 0 = 5
    · rw [if_pos h5']
      by_cases hB : ot4ChkB c.T k = true
      · rw [if_pos hB]
        exact h5 k hk h5' hB
      · rw [if_neg hB]
        have hd := S1315.dir_le_row H c.d₀ k hlen (by rw [h5']; norm_num)
        unfold S1315.dirB at hd
        rw [if_pos h5'] at hd
        exact hd
    · rw [if_neg h5']
      by_cases h3' : c.T.rowSizes.getD k 0 = 3
      · rw [if_pos h3']
        obtain ⟨hk1, hk2⟩ := h3int k (by omega) h3'
        obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
        have h3n : H.ρ.faceLen (H.ρ.nbr c.d₀ (j + 1)) = 3 := hlen.trans h3'
        have hL0 : H.ρ.faceLen (H.ρ.face c.d₀) = 14 := by rw [c.face_d₀]; exact hF
        rw [dir3_at14 H c.d₀ hL0 j h3n, S1315.nbr_len_row c hrow j (by omega),
          S1315.nbr_len_row c hrow (j + 1 + 1) (by omega), Nat.add_sub_cancel]
        apply T3_le_B14
        split_ifs
        · exact S12.amt4b_le H _
        · norm_num
      · rw [if_neg h3']
        have hd := S1315.dir_le_row H c.d₀ k hlen h3'
        unfold S1315.dirB at hd
        rw [if_neg h5'] at hd
        exact hd
  have h1 : ∑ i ∈ range c.T.path.length,
      (ownAmt H (H.ρ.fdart c.d₀ i) + lnk H (H.ρ.spoke c.d₀ i).symm) ≤
      ∑ i ∈ range c.T.path.length, (ownB14 c.T i + S1315.lnkB c.T i) := by
    apply Finset.sum_le_sum
    intro i hi
    have hi' := Finset.mem_range.1 hi
    have ho := hown i hi'
    have hl : lnk H (H.ρ.spoke c.d₀ i).symm ≤ S1315.lnkB c.T i := by
      unfold S1315.lnkB
      split_ifs with hf
      · exact le_of_eq (S1315.lnk_zero_of_free H c i hi' (hA i hi') (S1315.spokeFreeB_spec hf))
      · exact S1315.lnk_le_one H _
    linarith
  have h2 : ∑ i ∈ range (c.T.path.length - 1), dir H (H.ρ.fdart c.d₀ i).symm ≤
      ∑ k ∈ range (c.T.path.length - 1), dirB14 c.T k := by
    apply Finset.sum_le_sum
    intro k hk
    exact hdir k (by have := Finset.mem_range.1 hk; omega)
  have e : tab14 c.T = ∑ i ∈ range c.T.path.length, (ownB14 c.T i + S1315.lnkB c.T i) +
      ∑ k ∈ range (c.T.path.length - 1), dirB14 c.T k := by
    unfold tab14
    rw [S1315.sum_range_list, S1315.sum_range_list]
  rw [e]
  unfold chf
  linarith

end Erdos64.Planar.Top.S14

end

#print axioms Erdos64.Planar.Top.S14.face35_attr
#print axioms Erdos64.Planar.Top.S14.endX_ne3
#print axioms Erdos64.Planar.Top.S14.ownVal14_le
#print axioms Erdos64.Planar.Top.S14.T3_le_B14
#print axioms Erdos64.Planar.Top.S14.chf_le_tab14
