/-
Erdős Problem 64 for cubic planar graphs: the MAX record (class 0, pattern 25 `[(1,9), (2,3), (3,5)]`) of the size-17
certificates (agent R10F, 2026-12-10). 1,499 records (run 109). Class 0 (S3a, key 1) has palindromic chain sizes, so
only the forward orientation occurs in a normalised arrangement. The 3-face and the 5-face after the gap 9-face form a
`(3,5)` cluster (`r10f_cluster35_at`); with the 9-face and the S3a face it lies in a cluster of type `hk15`
(`r10f_x15_cl`, T54M's `k2f_x15` construction), whose face set strictly contains the face set of the S3a cluster: this
contradicts `c ∈ Π_f`.
-/
module

public import Erdos64.Planar.Top.R10FMax17P
public import Erdos64.Planar.Top.R10FCl35
public import Erdos64.Planar.Top.R10FX15Cl

/-!
# MAX pair (0, 25)

* `key_class0`: a cluster of class 0 has key 1.
* `key1_faceSet`: the face set of a key-1 cluster is its one row face `nbr c.d₀ 0`.
* `max_c0p25`: no live normalised arrangement fires the MAX record `22 s 25` at a slot `s` of class 0.
-/

@[expose] public section

namespace Erdos64.Planar.Top.R10F.Arr17C

open SimpleGraph Finset HK.S5 HK.S3 Erdos64.Planar.Top.Brg Erdos64.Planar.Top.R10F.Arr17K

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem code0 : ∀ k < 37, codeOfKey k ≠ 0 := by
  decide +kernel

theorem key_class0 {H : HK.HKData G} {f : H.ρ.Face} (c : Cluster H f) (hx : classOf c = 0) : keyOf c = 1 := by
  obtain ⟨-, h36, -⟩ := keyOf_spec c
  simp only [classOf] at hx
  by_cases k1 : keyOf c = 1
  · exact k1
  · rw [if_neg k1] at hx
    by_cases k2 : keyOf c = 2
    · rw [if_pos k2] at hx
      split_ifs at hx <;> omega
    · rw [if_neg k2] at hx
      exact absurd hx (code0 (keyOf c) (by omega))

/-- The face set of a key-1 cluster is its one row face. -/
theorem key1_faceSet {H : HK.HKData G} {f : H.ρ.Face} (c : Cluster H f) (hk : keyOf c = 1) :
    c.faceSet = {H.ρ.nbr c.d₀ 0} := by
  have hT := mirOf_spec c
  rw [hk] at hT
  have hchk : S1315.rowChkP c.T := by
    rw [hT]
    exact rowChk17 1 (by decide) _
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

/-- **MAX pair (0, 25): class 0 (S3a, key 1), pattern `[(1,9), (2,3), (3,5)]`**, forward orientation (normalised
arrangements). -/
theorem max_c0p25 {H : HK.HKData G} {D : G.Dart} {R : Finset (Cluster H (H.ρ.face D))} {a : Arr}
    (hL : Live H D R a) (hN : Normal a) {s : ℕ} (hc0 : a.cls.getD s 99 = 0)
    (h : maxKill (slots a.cls a.ori a.gl 0) a.word s 25 = true) : False := by
  have hs : s < a.cls.length := slot_lt hc0 (by decide)
  obtain ⟨r, c, hc, h17, hclass, hmir, hd0, hslot, hword⟩ := live_slot hL hs
  have hori : a.ori.getD s true = true := hN s hs (by rw [hc0]; decide)
  have hk : keyOf c = 1 := key_class0 c (hclass.trans hc0)
  have hmem : ∀ e, e = (9, 9) ∨ e = (10, 3) ∨ e = (11, 5) → e ∈ (maxPats (a.cls.getD s 99)).getD 25 [] := by
    intro e he
    rw [hc0]
    rcases he with rfl | rfl | rfl <;> decide
  have hm9 : getW a.word (if a.ori.getD s true then (spos a.cls a.gl s + 9 + 9) % 17
      else (spos a.cls a.gl s + (chainOf (a.cls.getD s 99)).length + 24 - 9) % 17) = 9 :=
    maxKill_pat h hslot (9, 9) (hmem _ (Or.inl rfl))
  have hm3 : getW a.word (if a.ori.getD s true then (spos a.cls a.gl s + 10 + 9) % 17
      else (spos a.cls a.gl s + (chainOf (a.cls.getD s 99)).length + 24 - 10) % 17) = 3 :=
    maxKill_pat h hslot (10, 3) (hmem _ (Or.inr (Or.inl rfl)))
  have hm5 : getW a.word (if a.ori.getD s true then (spos a.cls a.gl s + 11 + 9) % 17
      else (spos a.cls a.gl s + (chainOf (a.cls.getD s 99)).length + 24 - 11) % 17) = 5 :=
    maxKill_pat h hslot (11, 5) (hmem _ (Or.inr (Or.inr rfl)))
  rw [hori, if_pos (show true = true from rfl)] at hm9 hm3 hm5
  have hj9 := hword ((spos a.cls a.gl s + 9 + 9) % 17) (Nat.mod_lt _ (by norm_num)) (by rw [hm9]; norm_num)
  have hj3 := hword ((spos a.cls a.gl s + 10 + 9) % 17) (Nat.mod_lt _ (by norm_num)) (by rw [hm3]; norm_num)
  have hj5 := hword ((spos a.cls a.gl s + 11 + 9) % 17) (Nat.mod_lt _ (by norm_num)) (by rw [hm5]; norm_num)
  rw [hm9] at hj9
  rw [hm3] at hj3
  rw [hm5] at hj5
  -- the `(3,5)` cluster of the next slot
  have h3' : H.ρ.faceLen (H.ρ.nbr (H.ρ.fdart D (r + spos a.cls a.gl s + 2)) 0) = 3 := by
    rw [nbr_fdart, nbr_congr H D (a := 0 + (r + spos a.cls a.gl s + 2)) (b := r + (spos a.cls a.gl s + 10 + 9) % 17)
      (by rw [h17]; omega)]
    exact hj3
  have h5' : H.ρ.faceLen (H.ρ.nbr (H.ρ.fdart D (r + spos a.cls a.gl s + 2)) 1) = 5 := by
    rw [nbr_fdart, nbr_congr H D (a := 1 + (r + spos a.cls a.gl s + 2)) (b := r + (spos a.cls a.gl s + 11 + 9) % 17)
      (by rw [h17]; omega)]
    exact hj5
  obtain ⟨c2, hT2, hd2, -⟩ := Max17.r10f_cluster35_at H (H.ρ.fdart D (r + spos a.cls a.gl s + 2))
    (H.ρ.face_fdart D _) h3' h5'
  have hT2' : c2.T = Tree.tdxKeyT 2 false := by
    rw [hT2]
    rfl
  -- the S3a face, a 3-face
  have hS3 : H.ρ.faceLen (H.ρ.nbr c.d₀ 0) = 3 := by
    have hk17 : keyOf c ∈ keys17 := by rw [hk]; decide
    have hT := mirOf_spec c
    rw [hk] at hT
    have hpl : 0 + 1 < c.T.path.length := by
      rw [hT]
      generalize mirOf c = m
      cases m <;> decide
    rw [nbr_len_row17 c hk17 0 hpl, hT]
    generalize mirOf c = m
    cases m <;> decide
  have hS : H.ρ.nbr c2.d₀ (H.ρ.faceLen (H.ρ.face D) - 2) = H.ρ.nbr c.d₀ 0 := by
    rw [hd2, hd0, nbr_fdart, nbr_fdart, h17]
    exact nbr_congr H D (by rw [h17]; omega)
  have hX9 : H.ρ.faceLen (H.ρ.nbr c2.d₀ (H.ρ.faceLen (H.ρ.face D) - 1)) = 9 := by
    rw [hd2, h17, nbr_fdart, nbr_congr H D (a := 17 - 1 + (r + spos a.cls a.gl s + 2))
      (b := r + (spos a.cls a.gl s + 9 + 9) % 17) (by rw [h17]; omega)]
    exact hj9
  have hT3 : H.ρ.faceLen (H.ρ.nbr c2.d₀ (H.ρ.faceLen (H.ρ.face D) - 2)) = 3 := by
    rw [hS]
    exact hS3
  obtain ⟨c', hin3, hin9⟩ := Max17.r10f_x15_cl H c2 (by omega) hT2' hX9 hT3
  -- the face set of the S3a cluster lies strictly in that of `c'`
  have hfs := key1_faceSet c hk
  have hsub : c.faceSet ⊆ c'.faceSet := by
    rw [hfs, Finset.singleton_subset_iff, ← hS]
    exact hin3
  have hne : c.faceSet ≠ c'.faceSet := by
    intro he
    rw [← he, hfs, Finset.mem_singleton] at hin9
    have h' := congrArg H.ρ.faceLen hin9
    rw [hX9, hS3] at h'
    omega
  exact not_ssubset_of_mem_piF hc (Finset.ssubset_iff_subset_ne.2 ⟨hsub, hne⟩)

end Erdos64.Planar.Top.R10F.Arr17C

end

#print axioms Erdos64.Planar.Top.R10F.Arr17C.key_class0
#print axioms Erdos64.Planar.Top.R10F.Arr17C.key1_faceSet
#print axioms Erdos64.Planar.Top.R10F.Arr17C.max_c0p25
