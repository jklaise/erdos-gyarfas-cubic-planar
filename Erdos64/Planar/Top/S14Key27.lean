/-
Erdős Problem 64 for cubic planar graphs: keys 1 and 27 in the chf table at length 14 (agent S14, 2026-12-02).
-/
module

public import Erdos64.Planar.Top.S14Key127
public import Erdos64.Planar.Top.S14Chf9

/-!
# Keys 1 and 27 at length 14

* `key27f_14`, `key27t_14`: key 27 `(6^3 6,6,3)` has `chf ≤ 4` in both orientations: own amounts from the rows,
  `1/3` at the 6-end (no 3-face there, `endX_ne3`), at most `1/2` at the 3-end (no 5-face by the vertex sum, no
  6-face by W1), the end 3-row sends `T3 14 6 X ≤ 5/6`, one link.
* `s14_chf127`: `ChfTableAt H 14 [1, 27] u14` from the pairs at 14.
-/

@[expose] public section

namespace Erdos64.Planar.Top.S14

open SimpleGraph Finset HK.S5 HK.S3 Top.Brg

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- No type face of length `s` passes through the path vertex `j0`. -/
def endNoB (T : ClusterType) (s j0 : ℕ) : Bool :=
  (List.finRange T.path.length).all fun j => decide (j.val ≠ j0) || noLenB T s (T.path.get j)

theorem endNoB_spec {T : ClusterType} {s j0 : ℕ} (h : endNoB T s j0 = true) (j : Fin T.path.length)
    (hj : j.val = j0) : noLenB T s (T.path.get j) = true := by
  unfold endNoB at h
  simp only [List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h j (List.mem_finRange j) with h | h
  · exact absurd hj h
  · exact h

/-- The own amount at the path vertex `j + 1` at 14, read from the two faces across the path edges at it. -/
theorem own_at14 {H : HK.HKData G} {F : H.ρ.Face} (c : Cluster H F) (hF : H.ρ.faceLen F = 14) (j : ℕ) :
    ∃ r : Prop, ownAmt H (H.ρ.fdart c.d₀ (j + 1)) =
      ownVal 14 (H.ρ.faceLen (H.ρ.nbr c.d₀ (j + 1))) (H.ρ.faceLen (H.ρ.nbr c.d₀ j)) r :=
  ⟨R14b H (H.ρ.fvert (H.ρ.fdart c.d₀ 13) (j + 1 + 1)), by
    rw [← fdart_pre14 c hF (j + 1), S12.ownAmt_succ, faceLen_pre14 c hF, nbr_pre14 c hF (j + 1),
      nbr_pre14 c hF j]⟩

/-- The own amount at the first path vertex at 14. -/
theorem own_at14_zero {H : HK.HKData G} {F : H.ρ.Face} (c : Cluster H F) (hF : H.ρ.faceLen F = 14) :
    ∃ r : Prop, ownAmt H (H.ρ.fdart c.d₀ 0) =
      ownVal 14 (H.ρ.faceLen (H.ρ.nbr c.d₀ 0)) (H.ρ.faceLen (H.ρ.nbr c.d₀ 13)) r :=
  ⟨R14b H (H.ρ.fvert (H.ρ.fdart c.d₀ 13) (0 + 1)), by
    rw [← fdart_pre14 c hF 0, S12.ownAmt_succ, faceLen_pre14 c hF, nbr_pre14 c hF 0]
    rfl⟩

/-- The first path vertex of `c` is the head of the dart of `f` before the path. -/
theorem phi0_pre14 {H : HK.HKData G} {F : H.ρ.Face} (c : Cluster H F) (hF : H.ρ.faceLen F = 14)
    (hp : 0 < c.T.path.length) : c.φ (c.T.path.get ⟨0, hp⟩) = (H.ρ.fdart c.d₀ 13).snd := by
  rw [c.path_eq ⟨0, hp⟩, H.ρ.snd_fdart]
  exact (fvert_eq_iff_mod H c.d₀ _ (13 + 1)).2 (by rw [c.face_d₀, hF]; try simp)

theorem key27_facts : ∀ m : Bool, (Tree.tdxKeyT 27 m).path.length = 5 ∧ S1315.rowChkP (Tree.tdxKeyT 27 m) ∧
    (Tree.tdxKeyT 27 m).rowSizes = (if m then [3, 6, 6, 6] else [6, 6, 6, 3]) ∧
    endNoB (Tree.tdxKeyT 27 m) 3 (if m then 4 else 0) = true ∧
    endNoB (Tree.tdxKeyT 27 m) 6 (if m then 0 else 4) = true := by
  decide +kernel

theorem key27_sum_f : ((List.range (Tree.tdxKeyT 27 false).path.length).map fun i =>
      ([1 / 3, 1 / 3, 1 / 3, 2 / 3, 1 / 2] : List ℚ).getD i 0 + S1315.lnkB (Tree.tdxKeyT 27 false) i).sum +
    ((List.range ((Tree.tdxKeyT 27 false).path.length - 1)).map fun k => ([0, 0, 0, 5 / 6] : List ℚ).getD k 0).sum
    ≤ 4 := by
  decide +kernel

theorem key27_sum_t : ((List.range (Tree.tdxKeyT 27 true).path.length).map fun i =>
      ([1 / 2, 2 / 3, 1 / 3, 1 / 3, 1 / 3] : List ℚ).getD i 0 + S1315.lnkB (Tree.tdxKeyT 27 true) i).sum +
    ((List.range ((Tree.tdxKeyT 27 true).path.length - 1)).map fun k => ([5 / 6, 0, 0, 0] : List ℚ).getD k 0).sum
    ≤ 4 := by
  decide +kernel

/-- **Key 27 at 14, orientation `false`** (rows `6, 6, 6, 3`). -/
theorem key27f_14 (H : HK.HKData G) (S : Set (ℕ × ℕ)) (hS : ∀ p ∈ S, TdxPairAt H 14 p.1 p.2)
    {f : H.ρ.Face} (hL : H.ρ.faceLen f = 14) (c : Cluster H f) (hc : c ∈ PiF H f)
    (hT : c.T = Tree.tdxKeyT 27 false)
    (hcov : ∀ (c' : Cluster H f) (k' : ℕ) (m' : Bool), c'.T = Tree.tdxKeyT k' m' → 1 ≤ k' → k' ≤ 36 →
      Tree.cnsSort 27 k' ∈ S)
    (hA : ∀ i < c.T.path.length, lnk H (H.ρ.spoke c.d₀ i).symm ≠ 0 →
      H.ρ.face (H.ρ.rot (H.ρ.rot (H.ρ.spoke c.d₀ i).symm)) ∈ c.faceSet) :
    chf H c ≤ 4 := by
  obtain ⟨hp', hrowT, hrowsT, he3T, he6T⟩ := key27_facts false
  have hp : c.T.path.length = 5 := by rw [hT]; exact hp'
  have hrow : S1315.rowChkP c.T := by rw [hT]; exact hrowT
  have hrows : c.T.rowSizes = [6, 6, 6, 3] := by rw [hT]; exact hrowsT
  have he3 : endNoB c.T 3 0 = true := by rw [hT]; exact he3T
  have he6 : endNoB c.T 6 4 = true := by rw [hT]; exact he6T
  have n0 : H.ρ.faceLen (H.ρ.nbr c.d₀ 0) = 6 := by
    have h := S1315.nbr_len_row c hrow 0 (by omega)
    rw [hrows] at h
    exact h
  have n1 : H.ρ.faceLen (H.ρ.nbr c.d₀ 1) = 6 := by
    have h := S1315.nbr_len_row c hrow 1 (by omega)
    rw [hrows] at h
    exact h
  have n2 : H.ρ.faceLen (H.ρ.nbr c.d₀ 2) = 6 := by
    have h := S1315.nbr_len_row c hrow 2 (by omega)
    rw [hrows] at h
    exact h
  have n3 : H.ρ.faceLen (H.ρ.nbr c.d₀ 3) = 3 := by
    have h := S1315.nbr_len_row c hrow 3 (by omega)
    rw [hrows] at h
    exact h
  have hLe := faceLen_pre14 c hL
  have hL0 : H.ρ.faceLen (H.ρ.face c.d₀) = 14 := by rw [c.face_d₀]; exact hL
  -- the face before the path is not a 3-face
  have hXL : H.ρ.faceLen (H.ρ.nbr c.d₀ 13) ≠ 3 :=
    endX_ne3 H 14 (by norm_num) S hS hL c hc 27 false hT hcov (H.ρ.fdart c.d₀ 13)
      ((H.ρ.face_fdart c.d₀ 13).trans c.face_d₀) ⟨0, by omega⟩ (Or.inr (phi0_pre14 c hL (by omega)))
      (endNoB_spec he3 ⟨0, by omega⟩ rfl)
  -- the face after the path is not a 6-face (W1) and not a 5-face (vertex sum)
  have hXR6 : H.ρ.faceLen (H.ρ.nbr c.d₀ 4) ≠ 6 := by
    have h := w1_end H S hS hL c hc 27 false hT hcov (by omega)
      (by rw [hp]; exact n3) (endNoB_spec he6 ⟨c.T.path.length - 1, by omega⟩ (by show c.T.path.length - 1 = 4; omega))
    rw [hp] at h
    exact h
  have hXR5 : H.ρ.faceLen (H.ρ.nbr c.d₀ 4) ≠ 5 := by
    have hv := vtx14 H _ hLe 4
    have a : H.ρ.nbr (H.ρ.fdart c.d₀ 13) (4 + 1) = H.ρ.nbr c.d₀ 4 := nbr_pre14 c hL 4
    have b : H.ρ.nbr (H.ρ.fdart c.d₀ 13) 4 = H.ρ.nbr c.d₀ 3 := nbr_pre14 c hL 3
    rw [a, b, n3] at hv
    omega
  -- own amounts
  have o0 : ownAmt H (H.ρ.fdart c.d₀ 0) ≤ 1 / 3 := by
    obtain ⟨r, hr⟩ := own_at14_zero c hL
    rw [hr, n0]
    exact le_of_eq (S1315.ownVal_third _ _ _ _ (by norm_num) (by norm_num) hXL)
  have o1 : ownAmt H (H.ρ.fdart c.d₀ 1) ≤ 1 / 3 := by
    obtain ⟨r, hr⟩ := own_at14 c hL 0
    have hr' : ownAmt H (H.ρ.fdart c.d₀ 1) =
        ownVal 14 (H.ρ.faceLen (H.ρ.nbr c.d₀ 1)) (H.ρ.faceLen (H.ρ.nbr c.d₀ 0)) r := hr
    rw [hr', n1, n0]
    exact le_of_eq (S1315.ownVal_third _ _ _ _ (by norm_num) (by norm_num) (by norm_num))
  have o2 : ownAmt H (H.ρ.fdart c.d₀ 2) ≤ 1 / 3 := by
    obtain ⟨r, hr⟩ := own_at14 c hL 1
    have hr' : ownAmt H (H.ρ.fdart c.d₀ 2) =
        ownVal 14 (H.ρ.faceLen (H.ρ.nbr c.d₀ 2)) (H.ρ.faceLen (H.ρ.nbr c.d₀ 1)) r := hr
    rw [hr', n2, n1]
    exact le_of_eq (S1315.ownVal_third _ _ _ _ (by norm_num) (by norm_num) (by norm_num))
  have o3 : ownAmt H (H.ρ.fdart c.d₀ 3) ≤ 2 / 3 := by
    obtain ⟨r, hr⟩ := own_at14 c hL 2
    have hr' : ownAmt H (H.ρ.fdart c.d₀ 3) =
        ownVal 14 (H.ρ.faceLen (H.ρ.nbr c.d₀ 3)) (H.ρ.faceLen (H.ρ.nbr c.d₀ 2)) r := hr
    rw [hr', n3, n2]
    exact (ownVal14_le 3 6 r).trans (by norm_num [ownV14])
  have o4 : ownAmt H (H.ρ.fdart c.d₀ 4) ≤ 1 / 2 := by
    obtain ⟨r, hr⟩ := own_at14 c hL 3
    have hr' : ownAmt H (H.ρ.fdart c.d₀ 4) =
        ownVal 14 (H.ρ.faceLen (H.ρ.nbr c.d₀ 4)) (H.ρ.faceLen (H.ρ.nbr c.d₀ 3)) r := hr
    rw [hr', n3]
    exact ownx3_le_half14 _ _ hXR5 hXR6
  -- direct amounts
  have d6 : ∀ k, H.ρ.faceLen (H.ρ.nbr c.d₀ k) = 6 → dir H (H.ρ.fdart c.d₀ k).symm ≤ 0 := by
    intro k hk
    have h := S1315.dir_le_row H c.d₀ k hk (by norm_num)
    unfold S1315.dirB at h
    simpa using h
  have d3 : dir H (H.ρ.fdart c.d₀ (2 + 1)).symm ≤ 5 / 6 := by
    rw [dir3_at14 H c.d₀ hL0 2 n3, n2]
    apply T3_14_6x _ _ _ hXR5 hXR6
    split_ifs
    · exact S12.amt4b_le H _
    · norm_num
  have hown : ∀ i < c.T.path.length, ownAmt H (H.ρ.fdart c.d₀ i) ≤
      ([1 / 3, 1 / 3, 1 / 3, 2 / 3, 1 / 2] : List ℚ).getD i 0 := by
    intro i hi
    rw [hp] at hi
    interval_cases i
    · exact o0
    · exact o1
    · exact o2
    · exact o3
    · exact o4
  have hdir : ∀ k, k + 1 < c.T.path.length → dir H (H.ρ.fdart c.d₀ k).symm ≤
      ([0, 0, 0, 5 / 6] : List ℚ).getD k 0 := by
    intro k hk
    rw [hp] at hk
    have hk4 : k < 4 := by omega
    interval_cases k
    · exact d6 0 n0
    · exact d6 1 n1
    · exact d6 2 n2
    · exact d3
  have hb := chf_le_obdb H c _ _ hown hA hdir
  rw [hT] at hb
  exact hb.trans key27_sum_f

/-- **Key 27 at 14, orientation `true`** (rows `3, 6, 6, 6`). -/
theorem key27t_14 (H : HK.HKData G) (S : Set (ℕ × ℕ)) (hS : ∀ p ∈ S, TdxPairAt H 14 p.1 p.2)
    {f : H.ρ.Face} (hL : H.ρ.faceLen f = 14) (c : Cluster H f) (hc : c ∈ PiF H f)
    (hT : c.T = Tree.tdxKeyT 27 true)
    (hcov : ∀ (c' : Cluster H f) (k' : ℕ) (m' : Bool), c'.T = Tree.tdxKeyT k' m' → 1 ≤ k' → k' ≤ 36 →
      Tree.cnsSort 27 k' ∈ S)
    (hA : ∀ i < c.T.path.length, lnk H (H.ρ.spoke c.d₀ i).symm ≠ 0 →
      H.ρ.face (H.ρ.rot (H.ρ.rot (H.ρ.spoke c.d₀ i).symm)) ∈ c.faceSet) :
    chf H c ≤ 4 := by
  obtain ⟨hp', hrowT, hrowsT, he3T, he6T⟩ := key27_facts true
  have hp : c.T.path.length = 5 := by rw [hT]; exact hp'
  have hrow : S1315.rowChkP c.T := by rw [hT]; exact hrowT
  have hrows : c.T.rowSizes = [3, 6, 6, 6] := by rw [hT]; exact hrowsT
  have he3 : endNoB c.T 3 4 = true := by rw [hT]; exact he3T
  have he6 : endNoB c.T 6 0 = true := by rw [hT]; exact he6T
  have n0 : H.ρ.faceLen (H.ρ.nbr c.d₀ 0) = 3 := by
    have h := S1315.nbr_len_row c hrow 0 (by omega)
    rw [hrows] at h
    exact h
  have n1 : H.ρ.faceLen (H.ρ.nbr c.d₀ 1) = 6 := by
    have h := S1315.nbr_len_row c hrow 1 (by omega)
    rw [hrows] at h
    exact h
  have n2 : H.ρ.faceLen (H.ρ.nbr c.d₀ 2) = 6 := by
    have h := S1315.nbr_len_row c hrow 2 (by omega)
    rw [hrows] at h
    exact h
  have n3 : H.ρ.faceLen (H.ρ.nbr c.d₀ 3) = 6 := by
    have h := S1315.nbr_len_row c hrow 3 (by omega)
    rw [hrows] at h
    exact h
  have hLe := faceLen_pre14 c hL
  -- the face after the path is not a 3-face
  have hXR : H.ρ.faceLen (H.ρ.nbr c.d₀ 4) ≠ 3 :=
    endX_ne3 H 14 (by norm_num) S hS hL c hc 27 true hT hcov (H.ρ.fdart c.d₀ 4)
      ((H.ρ.face_fdart c.d₀ 4).trans c.face_d₀) ⟨4, by omega⟩ (Or.inl (c.path_eq ⟨4, by omega⟩))
      (endNoB_spec he3 ⟨4, by omega⟩ rfl)
  -- the face before the path is not a 6-face (W1) and not a 5-face (vertex sum)
  have hXL6 : H.ρ.faceLen (H.ρ.nbr c.d₀ 13) ≠ 6 :=
    w1_start H S hS hL c hc 27 true hT hcov (by omega) n0 (endNoB_spec he6 ⟨0, by omega⟩ rfl)
  have hXL5 : H.ρ.faceLen (H.ρ.nbr c.d₀ 13) ≠ 5 := by
    have hv := vtx14 H _ hLe 0
    have a : H.ρ.nbr (H.ρ.fdart c.d₀ 13) (0 + 1) = H.ρ.nbr c.d₀ 0 := nbr_pre14 c hL 0
    have b : H.ρ.nbr (H.ρ.fdart c.d₀ 13) 0 = H.ρ.nbr c.d₀ 13 := rfl
    rw [a, b, n0] at hv
    omega
  -- own amounts
  have o0 : ownAmt H (H.ρ.fdart c.d₀ 0) ≤ 1 / 2 := by
    obtain ⟨r, hr⟩ := own_at14_zero c hL
    rw [hr, n0]
    exact own3_le_half14 _ _ hXL5 hXL6
  have o1 : ownAmt H (H.ρ.fdart c.d₀ 1) ≤ 2 / 3 := by
    obtain ⟨r, hr⟩ := own_at14 c hL 0
    have hr' : ownAmt H (H.ρ.fdart c.d₀ 1) =
        ownVal 14 (H.ρ.faceLen (H.ρ.nbr c.d₀ 1)) (H.ρ.faceLen (H.ρ.nbr c.d₀ 0)) r := hr
    rw [hr', n1, n0]
    exact (ownVal14_le 6 3 r).trans (by norm_num [ownV14])
  have o2 : ownAmt H (H.ρ.fdart c.d₀ 2) ≤ 1 / 3 := by
    obtain ⟨r, hr⟩ := own_at14 c hL 1
    have hr' : ownAmt H (H.ρ.fdart c.d₀ 2) =
        ownVal 14 (H.ρ.faceLen (H.ρ.nbr c.d₀ 2)) (H.ρ.faceLen (H.ρ.nbr c.d₀ 1)) r := hr
    rw [hr', n2, n1]
    exact le_of_eq (S1315.ownVal_third _ _ _ _ (by norm_num) (by norm_num) (by norm_num))
  have o3 : ownAmt H (H.ρ.fdart c.d₀ 3) ≤ 1 / 3 := by
    obtain ⟨r, hr⟩ := own_at14 c hL 2
    have hr' : ownAmt H (H.ρ.fdart c.d₀ 3) =
        ownVal 14 (H.ρ.faceLen (H.ρ.nbr c.d₀ 3)) (H.ρ.faceLen (H.ρ.nbr c.d₀ 2)) r := hr
    rw [hr', n3, n2]
    exact le_of_eq (S1315.ownVal_third _ _ _ _ (by norm_num) (by norm_num) (by norm_num))
  have o4 : ownAmt H (H.ρ.fdart c.d₀ 4) ≤ 1 / 3 := by
    obtain ⟨r, hr⟩ := own_at14 c hL 3
    have hr' : ownAmt H (H.ρ.fdart c.d₀ 4) =
        ownVal 14 (H.ρ.faceLen (H.ρ.nbr c.d₀ 4)) (H.ρ.faceLen (H.ρ.nbr c.d₀ 3)) r := hr
    rw [hr', n3]
    exact le_of_eq (S1315.ownVal_third _ _ _ _ (by norm_num) hXR (by norm_num))
  -- direct amounts
  have d6 : ∀ k, H.ρ.faceLen (H.ρ.nbr c.d₀ k) = 6 → dir H (H.ρ.fdart c.d₀ k).symm ≤ 0 := by
    intro k hk
    have h := S1315.dir_le_row H c.d₀ k hk (by norm_num)
    unfold S1315.dirB at h
    simpa using h
  have d0 : dir H (H.ρ.fdart c.d₀ 0).symm ≤ 5 / 6 := by
    have hT1 : H.ρ.faceLen (H.ρ.nbr (H.ρ.fdart c.d₀ 13) (0 + 1)) = 3 := by
      rw [nbr_pre14 c hL 0]
      exact n0
    have hd := dir3_at14 H (H.ρ.fdart c.d₀ 13) hLe 0 hT1
    rw [fdart_pre14 c hL 0] at hd
    have e2 : H.ρ.nbr (H.ρ.fdart c.d₀ 13) (0 + 1 + 1) = H.ρ.nbr c.d₀ 1 := nbr_pre14 c hL 1
    have hX5 : H.ρ.faceLen (H.ρ.nbr (H.ρ.fdart c.d₀ 13) 0) ≠ 5 := hXL5
    have hX6 : H.ρ.faceLen (H.ρ.nbr (H.ρ.fdart c.d₀ 13) 0) ≠ 6 := hXL6
    rw [hd, e2, n1]
    apply T3_14_x6 _ _ _ hX5 hX6
    split_ifs
    · exact S12.amt4b_le H _
    · norm_num
  have hown : ∀ i < c.T.path.length, ownAmt H (H.ρ.fdart c.d₀ i) ≤
      ([1 / 2, 2 / 3, 1 / 3, 1 / 3, 1 / 3] : List ℚ).getD i 0 := by
    intro i hi
    rw [hp] at hi
    interval_cases i
    · exact o0
    · exact o1
    · exact o2
    · exact o3
    · exact o4
  have hdir : ∀ k, k + 1 < c.T.path.length → dir H (H.ρ.fdart c.d₀ k).symm ≤
      ([5 / 6, 0, 0, 0] : List ℚ).getD k 0 := by
    intro k hk
    rw [hp] at hk
    have hk4 : k < 4 := by omega
    interval_cases k
    · exact d0
    · exact d6 1 n1
    · exact d6 2 n2
    · exact d6 3 n3
  have hb := chf_le_obdb H c _ _ hown hA hdir
  rw [hT] at hb
  exact hb.trans key27_sum_t

theorem key1_free14 : ∀ m : Bool, S1315.spokeFreeB (Tree.tdxKeyT 1 m) 0 = true ∧
    S1315.spokeFreeB (Tree.tdxKeyT 1 m) 1 = true ∧
    endNoB (Tree.tdxKeyT 1 m) 6 0 = true ∧ endNoB (Tree.tdxKeyT 1 m) 6 1 = true := by
  decide +kernel

/-- **The chf table at 14 for the keys 1 and 27**, from the pairs of `pairs14` at 14. -/
theorem s14_chf127 (H : HK.HKData G) (hP : ∀ p ∈ pairs14, TdxPairAt H 14 p.1 p.2) :
    ChfTableAt H 14 [1, 27] u14 := by
  intro d₀ hf c hc k m hk hT
  have hS : ∀ p ∈ {p : ℕ × ℕ | p ∈ pairs14}, TdxPairAt H 14 p.1 p.2 := hP
  have hk' : k = 1 ∨ k = 27 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    exact hk
  have hk1 : 1 ≤ k ∧ k ≤ 36 := by omega
  have hcov : ∀ (c' : Cluster H (H.ρ.face d₀)) (k' : ℕ) (m' : Bool), c'.T = Tree.tdxKeyT k' m' → 1 ≤ k' →
      k' ≤ 36 → Tree.cnsSort k k' ∈ {p : ℕ × ℕ | p ∈ pairs14} :=
    fun c' k' m' hT' h1 h36 => hcov14 H hf c c' k k' m m' hT hT' hk1.1 hk1.2 h1 h36
  have hA : ∀ i < c.T.path.length, lnk H (H.ρ.spoke c.d₀ i).symm ≠ 0 →
      H.ρ.face (H.ρ.rot (H.ρ.rot (H.ρ.spoke c.d₀ i).symm)) ∈ c.faceSet :=
    fun i hi => S1315.link_attr H 14 (by norm_num) {p : ℕ × ℕ | p ∈ pairs14} hS hf (hcov14 H hf) c hc i hi
  rcases hk' with rfl | rfl
  · obtain ⟨hf0, hf1, he0, he1⟩ := key1_free14 m
    rw [← hT] at hf0 hf1 he0 he1
    obtain ⟨hp2, h3, -⟩ := S12.rows_k1 c m hT
    have hl : ∀ i < c.T.path.length, lnk H (H.ρ.spoke c.d₀ i).symm = 0 := by
      intro i hi
      rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
      · exact S1315.lnk_zero_of_free H c 0 hi (hA 0 hi) (S1315.spokeFreeB_spec hf0)
      · exact S1315.lnk_zero_of_free H c 1 hi (hA 1 hi) (S1315.spokeFreeB_spec hf1)
    have hx6 : H.ρ.faceLen (H.ρ.nbr c.d₀ 13) ≠ 6 :=
      w1_start H _ hS hf c hc 1 m hT hcov (by omega) h3 (endNoB_spec he0 ⟨0, by omega⟩ rfl)
    have hy6 : H.ρ.faceLen (H.ρ.nbr c.d₀ 1) ≠ 6 := by
      have h := w1_end H _ hS hf c hc 1 m hT hcov (by omega) (by rw [hp2]; exact h3)
        (endNoB_spec he1 ⟨c.T.path.length - 1, by omega⟩ (by show c.T.path.length - 1 = 1; omega))
      rw [hp2] at h
      exact h
    exact (key1_14 c hf m hT hl hx6 hy6).trans (by norm_num [u14])
  · cases m
    · exact (key27f_14 H _ hS hf c hc hT hcov hA).trans (by norm_num [u14])
    · exact (key27t_14 H _ hS hf c hc hT hcov hA).trans (by norm_num [u14])

end Erdos64.Planar.Top.S14

end

#print axioms Erdos64.Planar.Top.S14.key27_facts
#print axioms Erdos64.Planar.Top.S14.key27f_14
#print axioms Erdos64.Planar.Top.S14.key27t_14
#print axioms Erdos64.Planar.Top.S14.s14_chf127
