/-
Erdős Problem 64 for cubic planar graphs: completeness of the arrangement model at |f| = 17 (agent ARRC,
2026-12-11), module 2: the face facts behind the rules R-a, R-b, R-c of `validArr` at a face of length 17, and the
key-1 MAX fact (no 6-face flank) behind R-d.
-/
module

public import Erdos64.Planar.Top.T54M17Pos
public import Erdos64.Planar.Top.R10FSlot17
public import Erdos64.Planar.Top.S14Key127
public import Erdos64.Planar.HK.S3.ConstructCluster

/-!
# Face facts at a face of length 17

For a dart `D` of a face `f` with `|f| = 17` and `N j = nbr D j`:
* `apex_tri` (any length `L`): if `N j` is a 3-face, `|N (j + L - 1)| + |N (j + 1)| + 3 ≠ 6 + 2 ^ m` (`item22_two`
  at the apex: the three faces at the apex are `N j` and its two flanks).
* `nbr_ne_mod17`: faces across edges at different positions modulo 17 are different.
* `pair_succ17` (R-a): `|N j| + |N (j + 1)| ≠ 2 + 2 ^ m`.
* `rc_pair17`, `rc_tri17` (R-c): the two flanks `N (j + 16)`, `N (j + 1)` of a 3-face `N j` satisfy the pair rule
  and the apex rule.
* `rb17` (R-b): no 6-face `N j` with 3-faces `N (j + 16)` and `N (j + 1)` (`item23_three`).
* `key1_fs`: the face set of a key-1 cluster is its 3-face (copy of R10F's `key1_faceSet`, lighter imports).
* `k1_no6`: a key-1 cluster of `Π_f` has no 6-face flank (the `(3,6)` / `(6,3)` cluster of `S14` would contain it).
-/

@[expose] public section

namespace Erdos64.Planar.Top.ARRC

open SimpleGraph Finset HK.S5 HK.S3 Top.Brg Erdos64.Planar.Top.T54M Erdos64.Planar.Top.R10F

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **The apex rule** (R-c, tri): the two flanks of a 3-face across the edge `j` of a face of length `L`. -/
theorem apex_tri (H : HK.HKData G) (D : G.Dart) (L : ℕ) (hL : H.ρ.faceLen (H.ρ.face D) = L) (j : ℕ)
    (h3 : H.ρ.faceLen (H.ρ.nbr D j) = 3) (m : ℕ) (hm2 : 2 ≤ m) (hm7 : m ≤ 7) :
    H.ρ.faceLen (H.ρ.nbr D (j + L - 1)) + H.ρ.faceLen (H.ρ.nbr D (j + 1)) + 3 ≠ 6 + 2 ^ m := by
  have h2 : H.ρ.rot (H.ρ.spoke D j).symm = (H.ρ.spoke D (j + 1)).symm := by
    have := tri_dart2 H D j h3
    rw [show (2 : ℕ) = 1 + 1 from rfl, H.ρ.fdart_succ, tri_dart1, H.ρ.facePerm_apply] at this
    exact this
  intro hsum
  have h := H.item22_two m hm2 hm7 (H.ρ.spoke D (j + 1)).symm
  have e1 : H.ρ.face (H.ρ.spoke D (j + 1)).symm = H.ρ.nbr D j := H.ρ.face_spoke_succ_symm D H.cubic j
  have e2 : H.ρ.face (H.ρ.rot (H.ρ.spoke D (j + 1)).symm) = H.ρ.nbr D (j + 1) := by
    rw [H.ρ.face_rot, SimpleGraph.Dart.symm_symm, H.ρ.face_spoke]
  have e3 : H.ρ.rot (H.ρ.rot (H.ρ.spoke D (j + 1)).symm) = (H.ρ.spoke D j).symm := by
    rw [← h2, H.ρ.rot_rot_rot H.cubic]
  rw [e1, e2, e3, spoke_symm_face H D L hL j, h3] at h
  omega

/-- Faces across edges at different positions modulo 17 are different (`|f| = 17`). -/
theorem nbr_ne_mod17 (H : HK.HKData G) (D : G.Dart) (hf : H.ρ.faceLen (H.ρ.face D) = 17) {a b : ℕ}
    (hab : a % 17 ≠ b % 17) : H.ρ.nbr D a ≠ H.ρ.nbr D b := by
  have hne : H.ρ.face D ∉ H.exc := fun h => by
    have := H.exc_len _ h
    omega
  have ea : H.ρ.nbr D a = H.ρ.nbr D (a % 17) := Arr17S.nbr_congr H D (by rw [hf, Nat.mod_mod])
  have eb : H.ρ.nbr D b = H.ρ.nbr D (b % 17) := Arr17S.nbr_congr H D (by rw [hf, Nat.mod_mod])
  rw [ea, eb]
  rcases Nat.lt_or_gt_of_ne hab with h | h
  · exact R10F.nbr_ne_of_lt H D (by omega) hne h (by rw [hf]; exact Nat.mod_lt _ (by norm_num))
  · exact (R10F.nbr_ne_of_lt H D (by omega) hne h (by rw [hf]; exact Nat.mod_lt _ (by norm_num))).symm

/-- **R-a**: two consecutive `f`-neighbours of a face of length 17. -/
theorem pair_succ17 (H : HK.HKData G) (D : G.Dart) (hf : H.ρ.faceLen (H.ρ.face D) = 17) (j m : ℕ)
    (hm2 : 2 ≤ m) (hm7 : m ≤ 7) :
    H.ρ.faceLen (H.ρ.nbr D j) + H.ρ.faceLen (H.ρ.nbr D (j + 1)) ≠ 2 + 2 ^ m := fun hsum =>
  H.not_faceAdj_of_sum m hm2 hm7 _ _ (nbr_ne_mod17 H D hf (by omega)) hsum (Arr17K.nbr_adj_succ H D j)

/-- **R-c, pair**: the flanks of a 3-face are adjacent and different. -/
theorem rc_pair17 (H : HK.HKData G) (D : G.Dart) (hf : H.ρ.faceLen (H.ρ.face D) = 17) (j : ℕ)
    (h3 : H.ρ.faceLen (H.ρ.nbr D j) = 3) (m : ℕ) (hm2 : 2 ≤ m) (hm7 : m ≤ 7) :
    H.ρ.faceLen (H.ρ.nbr D (j + 16)) + H.ρ.faceLen (H.ρ.nbr D (j + 1)) ≠ 2 + 2 ^ m := fun hsum => by
  have hadj := flanks_adj H D 17 hf j h3
  rw [show j + 17 - 1 = j + 16 by omega] at hadj
  exact H.not_faceAdj_of_sum m hm2 hm7 _ _ (nbr_ne_mod17 H D hf (by omega)) hsum hadj

/-- **R-c, apex**: at a face of length 17. -/
theorem rc_tri17 (H : HK.HKData G) (D : G.Dart) (hf : H.ρ.faceLen (H.ρ.face D) = 17) (j : ℕ)
    (h3 : H.ρ.faceLen (H.ρ.nbr D j) = 3) (m : ℕ) (hm2 : 2 ≤ m) (hm7 : m ≤ 7) :
    H.ρ.faceLen (H.ρ.nbr D (j + 16)) + H.ρ.faceLen (H.ρ.nbr D (j + 1)) + 3 ≠ 6 + 2 ^ m := by
  have h := apex_tri H D 17 hf j h3 m hm2 hm7
  rwa [show j + 17 - 1 = j + 16 by omega] at h

/-- **R-b** (`item23_three`): no 6-face across the edge `j` with 3-faces across the edges `j - 1` and `j + 1`. -/
theorem rb17 (H : HK.HKData G) (D : G.Dart) (hf : H.ρ.faceLen (H.ρ.face D) = 17) (j : ℕ)
    (h6 : H.ρ.faceLen (H.ρ.nbr D j) = 6) (h3a : H.ρ.faceLen (H.ρ.nbr D (j + 16)) = 3)
    (h3b : H.ρ.faceLen (H.ρ.nbr D (j + 1)) = 3) : False := by
  have hadj1 : H.FaceAdj (H.ρ.nbr D j) (H.ρ.nbr D (j + 16)) := by
    have h := Arr17K.nbr_adj_succ H D (j + 16)
    have e : H.ρ.nbr D (j + 16 + 1) = H.ρ.nbr D j := Arr17S.nbr_congr H D (by rw [hf]; omega)
    rw [e] at h
    exact H.faceAdj_comm h
  have hadj2 : H.FaceAdj (H.ρ.nbr D j) (H.ρ.nbr D (j + 1)) := Arr17K.nbr_adj_succ H D j
  have heq := H.item23_three _ _ _ h6 h3a h3b hadj1 hadj2
  exact nbr_ne_mod17 H D hf (by omega) heq

/-- The face set of a key-1 cluster is its one row face (R10F's `key1_faceSet`, copied). -/
theorem key1_fs {H : HK.HKData G} {f : H.ρ.Face} (c : Cluster H f) (hk : keyOf c = 1) :
    c.faceSet = {H.ρ.nbr c.d₀ 0} := by
  have hT := mirOf_spec c
  rw [hk] at hT
  have hchk : S1315.rowChkP c.T := by
    rw [hT]
    exact Arr17C.rowChk17 1 (by decide) _
  have hpl : c.T.path.length = 2 := by
    rw [hT]
    generalize mirOf c = m
    cases m <;> decide
  have hfl : c.T.faces.length = 1 := by
    rw [hT]
    generalize mirOf c = m
    cases m <;> decide
  obtain ⟨r, -, i, i', hii, h1, h2⟩ := hchk ⟨0, by omega⟩ ⟨1, by omega⟩ rfl
  have hr := S1315.row_face_nbr_w c r i i' hii ⟨0, by omega⟩ ⟨1, by omega⟩ rfl h1 h2
  ext g
  rw [Cluster.mem_faceSet_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨m, rfl⟩
    have hmr : m = r := Fin.ext (by have := m.isLt; have := r.isLt; omega)
    rw [hmr]
    exact hr
  · rintro rfl
    exact ⟨r, hr⟩

/-- The row face of a key-1 cluster is a 3-face. -/
theorem key1_three {H : HK.HKData G} {f : H.ρ.Face} (c : Cluster H f) (hk : keyOf c = 1) :
    H.ρ.faceLen (H.ρ.nbr c.d₀ 0) = 3 := by
  have hT := mirOf_spec c
  rw [hk] at hT
  have hpl : c.T.path.length = 2 := by
    rw [hT]
    generalize mirOf c = m
    cases m <;> decide
  rw [Arr17C.nbr_len_row17 c (by rw [hk]; decide) 0 (by omega), hT]
  generalize mirOf c = m
  cases m <;> decide

/-- **Key 1: no 6-face flank** (MAX: a 3-face and a 6-face across consecutive edges of `f` form a cluster of type
`(3,6)` or `(6,3)`, whose face set strictly contains the face set of the key-1 cluster). -/
theorem k1_no6 (H : HK.HKData G) {f : H.ρ.Face} (c : Cluster H f) (hc : c ∈ PiF H f) (hk : keyOf c = 1) :
    H.ρ.faceLen (H.ρ.nbr c.d₀ 1) ≠ 6 ∧ H.ρ.faceLen (H.ρ.nbr c.d₀ (H.ρ.faceLen f - 1)) ≠ 6 := by
  have hfs := key1_fs c hk
  have h3 := key1_three c hk
  refine ⟨fun h6 => ?_, fun h6 => ?_⟩
  · obtain ⟨c1, hT1, hX1⟩ := S14.exists_cluster_three_six H c.d₀ h3 h6
    obtain ⟨c2, hfs2⟩ := S14.cluster_transport c.face_d₀ c1
    apply not_ssubset_of_mem_piF hc (c' := c2)
    rw [hfs, hfs2]
    refine Finset.ssubset_iff_subset_ne.2 ⟨Finset.singleton_subset_iff.2 hT1, fun he => ?_⟩
    rw [← he, Finset.mem_singleton] at hX1
    rw [hX1, h3] at h6
    omega
  · have hn1 : 1 ≤ H.ρ.faceLen f := by
      have h := H.ρ.faceLen_pos c.d₀
      rw [c.face_d₀] at h
      omega
    have e0 : H.ρ.nbr (H.ρ.fdart c.d₀ (H.ρ.faceLen f - 1)) 0 = H.ρ.nbr c.d₀ (H.ρ.faceLen f - 1) := by
      rw [Arr17C.nbr_fdart, Nat.zero_add]
    have e1 : H.ρ.nbr (H.ρ.fdart c.d₀ (H.ρ.faceLen f - 1)) 1 = H.ρ.nbr c.d₀ 0 := by
      rw [Arr17C.nbr_fdart]
      apply Arr17S.nbr_congr
      rw [c.face_d₀, show 1 + (H.ρ.faceLen f - 1) = H.ρ.faceLen f by omega, Nat.mod_self, Nat.zero_mod]
    obtain ⟨c1, hX1, hT1⟩ := S14.exists_cluster_six_three H (H.ρ.fdart c.d₀ (H.ρ.faceLen f - 1))
      (by rw [e0]; exact h6) (by rw [e1]; exact h3)
    rw [e0] at hX1
    rw [e1] at hT1
    obtain ⟨c2, hfs2⟩ := S14.cluster_transport ((H.ρ.face_fdart c.d₀ _).trans c.face_d₀) c1
    apply not_ssubset_of_mem_piF hc (c' := c2)
    rw [hfs, hfs2]
    refine Finset.ssubset_iff_subset_ne.2 ⟨Finset.singleton_subset_iff.2 hT1, fun he => ?_⟩
    rw [← he, Finset.mem_singleton] at hX1
    rw [hX1, h3] at h6
    omega

end Erdos64.Planar.Top.ARRC

end

#print axioms Erdos64.Planar.Top.ARRC.apex_tri
#print axioms Erdos64.Planar.Top.ARRC.nbr_ne_mod17
#print axioms Erdos64.Planar.Top.ARRC.pair_succ17
#print axioms Erdos64.Planar.Top.ARRC.rc_pair17
#print axioms Erdos64.Planar.Top.ARRC.rc_tri17
#print axioms Erdos64.Planar.Top.ARRC.rb17
#print axioms Erdos64.Planar.Top.ARRC.key1_fs
#print axioms Erdos64.Planar.Top.ARRC.key1_three
#print axioms Erdos64.Planar.Top.ARRC.k1_no6
