/-
Erdős Problem 64 for cubic planar graphs: the row R35 at length 17 with the key-1 3-faces in Free3 (Option A)
(agent T54M, 2026-12-10; third version: T54M17R35A failed in round do, T54M17R35Ab in round dp).
-/
module

public import Erdos64.Planar.Top.T54M17R35
public import Erdos64.Planar.Top.T54M17K1

/-!
# R35 with the key-1 3-faces (Option A)

* `gen17`: chain index sets of the members of a `FamOK` family whose positions lie in `U` have at most `|U|`
  elements in all (positions of different members differ, `pos_ne`).
* `wF1 c = 1` for the classes S3a, S3b, S3c, that is for key 1 (`key1_of_wF1`).
* `r35A17`: `Free3 + F1 + 6 N5 ≤ 26`. By `k1_no5` the 3-face of a key-1 member has no 5-flank, so its position is
  one of the positions of `free3_le2`.
* `rows17_geoA`: `r35A17` and R1 in its three cases (from `rows17_geo`).
-/

@[expose] public section

namespace Erdos64.Planar.Top.T54M

open SimpleGraph Finset HK.S5 HK.S3 Top.Brg

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **Positions of chain index sets.** -/
theorem gen17 (H : HK.HKData G) (D : G.Dart) (hf : H.ρ.faceLen (H.ρ.face D) = 17)
    (R : Finset (Cluster H (H.ρ.face D))) (hR : R10F.Arr17K.FamOK H D R)
    (I : Cluster H (H.ρ.face D) → Finset ℕ) (U : Finset ℕ)
    (hI : ∀ c, I c ⊆ range (c.T.path.length - 1))
    (hU : ∀ c ∈ R, ∀ k ∈ I c, (offP H D c + k) % 17 ∈ U) : ∑ c ∈ R, (I c).card ≤ U.card := by
  have hoffd : ∀ c : Cluster H (H.ρ.face D), c.d₀ = H.ρ.fdart D (offP H D c) := fun c => (offP_spec H D c).2
  have hP8 : ∀ c : Cluster H (H.ρ.face D), c.T.path.length ≤ 8 := fun c => pathLen_le_eight c
  have hne : ∀ c ∈ R, ∀ c' ∈ R, c ≠ c' → ∀ k < c.T.path.length, ∀ k' < c'.T.path.length,
      (offP H D c + k) % 17 ≠ (offP H D c' + k') % 17 := by
    intro c hc c' hc' hcc k hk k' hk'
    have := pos_ne H D R hR.2 hc hc' hcc (hoffd c) (hoffd c') hk hk'
    rwa [hf] at this
  have hinj : ∀ c : Cluster H (H.ρ.face D), ∀ k < c.T.path.length, ∀ k' < c.T.path.length,
      (offP H D c + k) % 17 = (offP H D c + k') % 17 → k = k' := by
    intro c k hk k' hk' h
    by_contra hkk
    have := hP8 c
    exact pos_ne_self (L := 17) (a := offP H D c) (by norm_num) (by omega) (by omega) hkk h
  refine sum_le_card_disj R (fun c => (I c).image fun k => (offP H D c + k) % 17) U _ ?_ ?_ ?_
  · intro c _
    refine (Finset.card_image_of_injOn fun k hk k' hk' h => ?_).ge
    have h1 := Finset.mem_range.1 (hI c (Finset.mem_coe.1 hk))
    have h2 := Finset.mem_range.1 (hI c (Finset.mem_coe.1 hk'))
    exact hinj c k (by omega) k' (by omega) h
  · intro c hc x hx
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hx
    exact hU c hc k hk
  · intro c hc c' hc' hcc
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨k', hk', hkk⟩ := Finset.mem_image.1 hx'
    have h1 := Finset.mem_range.1 (hI c hk)
    have h2 := Finset.mem_range.1 (hI c' hk')
    exact hne c hc c' hc' hcc k (by omega) k' (by omega) hkk.symm

/-- The key-1 classes S3a, S3b, S3c. -/
noncomputable def wF1 {H : HK.HKData G} {f : H.ρ.Face} (c : Cluster H f) : ℕ :=
  if R10F.Arr17K.classOf c = 0 ∨ R10F.Arr17K.classOf c = 1 ∨ R10F.Arr17K.classOf c = 2 then 1 else 0

theorem wF1_le {H : HK.HKData G} {f : H.ρ.Face} (c : Cluster H f) : wF1 c ≤ 1 := by
  unfold wF1
  split_ifs <;> omega

theorem key1_of_wF1 {H : HK.HKData G} {f : H.ρ.Face} (c : Cluster H f) (h : wF1 c ≠ 0) : keyOf c = 1 := by
  unfold wF1 at h
  split_ifs at h with hcl
  · by_contra h1
    obtain ⟨hk1, hk36, -⟩ := keyOf_spec c
    by_cases h2 : keyOf c = 2
    · have h34 : R10F.Arr17K.classOf c = 3 ∨ R10F.Arr17K.classOf c = 4 := by
        rw [cls_k2 c h2]
        by_cases hb : H.ρ.faceLen (H.ρ.nbr c.d₀ (if mirOf c then 2 else H.ρ.faceLen f - 1)) = 9
        · exact Or.inl (if_pos hb)
        · exact Or.inr (if_neg hb)
      omega
    · rw [cls_other c h1 h2] at hcl
      have hc : ∀ k < 37, R10F.Arr17K.codeOfKey k ≠ 0 ∧ R10F.Arr17K.codeOfKey k ≠ 1 ∧
          R10F.Arr17K.codeOfKey k ≠ 2 := by decide
      obtain ⟨n0, n1, n2⟩ := hc (keyOf c) (by omega)
      omega
  · exact absurd rfl h

/-- **R35 with the key-1 3-faces (Option A).** -/
theorem r35A17 (H : HK.HKData G) (D : G.Dart) (hf : H.ρ.faceLen (H.ρ.face D) = 17)
    (R : Finset (Cluster H (H.ρ.face D))) (hR : R10F.Arr17K.FamOK H D R) :
    ∑ c ∈ R, (free3Idx c.T).card + ∑ c ∈ R, wF1 c + 6 * ∑ c ∈ R, (rowIdx c.T 5).card ≤ 26 := by
  set U5 := (range 17).filter fun j => H.ρ.faceLen (H.ρ.nbr D j) = 5 with hU5
  set U3 := (range 17).filter fun j => H.ρ.faceLen (H.ρ.nbr D j) = 3 with hU3
  set UF := (range 17).filter (fun j => H.ρ.faceLen (H.ρ.nbr D j) = 3 ∧
    H.ρ.faceLen (H.ρ.nbr D ((j + 16) % 17)) ≠ 5 ∧ H.ρ.faceLen (H.ρ.nbr D ((j + 1) % 17)) ≠ 5) with hUF
  have hN5 : ∑ c ∈ R, (rowIdx c.T 5).card ≤ U5.card := by
    refine gen17 H D hf R hR _ U5 (fun c => Finset.filter_subset _ _) fun c _ k hk => ?_
    simp only [rowIdx, Finset.mem_filter, Finset.mem_range] at hk
    rw [hU5, Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.mod_lt _ (by norm_num), by rw [len_pos17 H D hf c k (by omega)]; exact hk.2⟩
  -- the key-1 3-face as the index 0
  have hI : ∀ c : Cluster H (H.ρ.face D),
      free3Idx c.T ∪ (if wF1 c = 0 then ∅ else {0}) ⊆ range (c.T.path.length - 1) := by
    intro c
    refine Finset.union_subset (Finset.filter_subset _ _) ?_
    split_ifs with hw
    · exact Finset.empty_subset _
    · rw [Finset.singleton_subset_iff, Finset.mem_range, (key1_T c (key1_of_wF1 c hw)).1]
      norm_num
  have hcard : ∀ c : Cluster H (H.ρ.face D),
      (free3Idx c.T ∪ (if wF1 c = 0 then ∅ else {0})).card = (free3Idx c.T).card + wF1 c := by
    intro c
    have hle := wF1_le c
    split_ifs with hw
    · rw [Finset.union_empty, hw, Nat.add_zero]
    · have h0 : (0 : ℕ) ∉ free3Idx c.T := by
        intro h
        unfold free3Idx at h
        rw [Finset.mem_filter] at h
        exact absurd h.2.2.1 (by norm_num)
      rw [Finset.card_union_of_disjoint (Finset.disjoint_singleton_right.2 h0), Finset.card_singleton]
      omega
  have hFU : ∀ c ∈ R, ∀ k ∈ free3Idx c.T ∪ (if wF1 c = 0 then ∅ else {0}), (offP H D c + k) % 17 ∈ UF := by
    intro c hc k hk
    rcases Finset.mem_union.1 hk with hk | hk
    · simp only [free3Idx, Finset.mem_filter, Finset.mem_range] at hk
      obtain ⟨hk, h3, h1, h2, hm, hp⟩ := hk
      rw [hUF, Finset.mem_filter, Finset.mem_range]
      refine ⟨Nat.mod_lt _ (by norm_num), by rw [len_pos17 H D hf c k (by omega)]; exact h3, ?_, ?_⟩
      · rw [show ((offP H D c + k) % 17 + 16) % 17 = (offP H D c + (k - 1)) % 17 by omega,
          len_pos17 H D hf c (k - 1) (by omega)]
        exact hm
      · rw [Nat.mod_add_mod, Nat.add_assoc, len_pos17 H D hf c (k + 1) (by omega)]
        exact hp
    · split_ifs at hk with hw
      · exact absurd hk (Finset.notMem_empty _)
      · rw [Finset.mem_singleton] at hk
        subst hk
        have h1 := key1_of_wF1 c hw
        obtain ⟨hp2, hr3⟩ := key1_T c h1
        have hT : c.T = Tree.tdxKeyT 1 (mirOf c) := by rw [mirOf_spec c, h1]
        obtain ⟨hb, ha⟩ := k1_no5 H c (hR.1 c hc) (by rw [hf]; norm_num) (mirOf c) hT
        rw [hf, nbr_c17 H D hf c] at hb
        rw [nbr_c17 H D hf c] at ha
        rw [hUF, Finset.mem_filter, Finset.mem_range]
        refine ⟨Nat.mod_lt _ (by norm_num), by rw [len_pos17 H D hf c 0 (by omega), hr3]; rfl, ?_, ?_⟩
        · rw [show ((offP H D c + 0) % 17 + 16) % 17 = (offP H D c + (17 - 1)) % 17 by omega]
          exact hb
        · rw [show ((offP H D c + 0) % 17 + 1) % 17 = (offP H D c + 1) % 17 by omega]
          exact ha
  have hF : ∑ c ∈ R, ((free3Idx c.T).card + wF1 c) ≤ UF.card :=
    calc ∑ c ∈ R, ((free3Idx c.T).card + wF1 c)
        = ∑ c ∈ R, (free3Idx c.T ∪ (if wF1 c = 0 then ∅ else {0})).card :=
          Finset.sum_congr rfl fun c _ => (hcard c).symm
      _ ≤ UF.card := gen17 H D hf R hR _ UF hI hFU
  rw [Finset.sum_add_distrib] at hF
  have h5 := five_le4 H D hf
  rw [← hU5] at h5
  have h3 := three_le8 H D hf
  rw [← hU3] at h3
  have hUF3 : UF.card ≤ U3.card := Finset.card_le_card fun j hj => by
    simp only [hUF, hU3, Finset.mem_filter, Finset.mem_range] at hj ⊢
    exact ⟨hj.1, hj.2.1⟩
  by_cases h54 : U5.card = 4
  · have := free3_le2 H D hf h54
    rw [← hUF] at this
    omega
  · omega

/-- **The rows at 17 (Option A)**: R35 with the key-1 3-faces, and R1 in its three cases. -/
theorem rows17_geoA (H : HK.HKData G) (D : G.Dart) (hf : H.ρ.faceLen (H.ρ.face D) = 17)
    (R : Finset (Cluster H (H.ρ.face D))) (hR : R10F.Arr17K.FamOK H D R) :
    ∑ c ∈ R, (free3Idx c.T).card + ∑ c ∈ R, wF1 c + 6 * ∑ c ∈ R, (rowIdx c.T 5).card ≤ 26 ∧
    ((∑ c ∈ R, (rowIdx c.T 9).card ≤ 1 ∧ ∑ c ∈ R, (wA c + (insIdx c.T).card) ≤ 2 ∧
        ∑ c ∈ R, (wA c + wS c) ≤ 2) ∨
      (∑ c ∈ R, (rowIdx c.T 9).card ≤ 2 ∧ ∑ c ∈ R, ((rowIdx c.T 3).card + (s59Idx c.T).card) ≤ 4 ∧
        ∑ c ∈ R, wB c = 0) ∨
      ∑ c ∈ R, (rowIdx c.T 3).card = 0) :=
  ⟨r35A17 H D hf R hR, (rows17_geo H D hf R hR).2⟩

end Erdos64.Planar.Top.T54M

end

#print axioms Erdos64.Planar.Top.T54M.gen17
#print axioms Erdos64.Planar.Top.T54M.key1_of_wF1
#print axioms Erdos64.Planar.Top.T54M.r35A17
#print axioms Erdos64.Planar.Top.T54M.rows17_geoA
