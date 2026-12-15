/-
Erdős Problem 64 for cubic planar graphs: the MAX records (class 5, patterns 5 and 6) of the size-17 certificates
(agent MAX9, 2026-12-11). Class 5 (S5, key 3, the chain `[5]`) is palindromic, so only the forward orientation occurs
in a normalised arrangement (slot cluster of type `hk03`).
* Pattern 5 `[(-2, 3), (-1, 6)]` (130 records, run 109): the 3-face and the 6-face before the slot form a cluster of
  type `hk11` (R10F's `r10f_cluster36_at`); with the slot 5-face it lies in a cluster of type `hk12` (`x12_cl`).
* Pattern 6 `[(1, 6), (2, 3)]` (178 records): the 6-face and the 3-face after the slot form a cluster of type
  `hk11.mirror` (`cluster63_at`); with the slot 5-face it lies in a cluster of type `hk12.mirror` (`x12t_cl`).
In both cases the face set of the slot cluster (its one 5-face) lies strictly in the face set of the larger cluster,
against `c ∈ Π_f` (`not_ssubset_of_mem_piF`).
-/
module

public import Erdos64.Planar.Top.R10FSlot17
public import Erdos64.Planar.Top.R10FCl36
public import Erdos64.Planar.Top.MX9Cl63
public import Erdos64.Planar.Top.MX9X12F
public import Erdos64.Planar.Top.MX9X12T

/-!
# MAX pairs (5, 5) and (5, 6)

* `Max9.key_class5`: a cluster of class 5 has key 3.
* `Max9.key3f_faceSet`, `Max9.key3f_len`: a key-3 cluster (plain) has the one face `nbr c.d₀ 0`, a 5-face.
* `max_c5p5`, `max_c5p6`: no live normalised arrangement fires the MAX record `22 s 5` or `22 s 6` at a slot `s` of
  class 5.
-/

@[expose] public section

namespace Erdos64.Planar.Top.R10F.Max9

open SimpleGraph Finset HK.S5 HK.S3 Erdos64.Planar.Top.Brg Erdos64.Planar.Top.R10F.Arr17K
  Erdos64.Planar.Top.R10F.Arr17C

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem code5 : ∀ k < 37, codeOfKey k ≠ 5 ∨ k = 3 := by
  decide +kernel

/-- A cluster of class 5 has key 3. -/
theorem key_class5 {H : HK.HKData G} {f : H.ρ.Face} (c : Cluster H f) (hx : classOf c = 5) : keyOf c = 3 := by
  obtain ⟨-, h36, -⟩ := keyOf_spec c
  simp only [classOf] at hx
  by_cases k1 : keyOf c = 1
  · rw [if_pos k1] at hx
    split_ifs at hx <;> omega
  · rw [if_neg k1] at hx
    by_cases k2 : keyOf c = 2
    · rw [if_pos k2] at hx
      split_ifs at hx <;> omega
    · rw [if_neg k2] at hx
      rcases code5 (keyOf c) (by omega) with h | h
      · exact absurd hx h
      · exact h

/-- The one face of a key-3 cluster (plain) is the face across the first path edge. -/
theorem key3f_face {H : HK.HKData G} {f : H.ρ.Face} (c : Cluster H f) (hT : c.T = Tree.tdxKeyT 3 false)
    (m0 : 0 < c.T.faces.length) : H.ρ.face (c.dart ⟨0, m0⟩) = H.ρ.nbr c.d₀ 0 := by
  have hP : H.ρ.fdart (c.dart ⟨0, m0⟩) 3 = (H.ρ.fdart c.d₀ 0).symm :=
    L72.path_dart_symm c 0 m0 3 0 (by rw [hT]; decide) (by rw [hT]; decide) (by rw [hT]; decide)
  rw [← H.ρ.face_fdart (c.dart ⟨0, m0⟩) 3, hP]
  rfl

/-- The face set of a key-3 cluster (plain) is its one face `nbr c.d₀ 0`. -/
theorem key3f_faceSet {H : HK.HKData G} {f : H.ρ.Face} (c : Cluster H f) (hT : c.T = Tree.tdxKeyT 3 false) :
    c.faceSet = {H.ρ.nbr c.d₀ 0} := by
  have hl : c.T.faces.length = 1 := by rw [hT]; decide
  have m0 : 0 < c.T.faces.length := by omega
  ext g
  rw [Cluster.mem_faceSet_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨m, hm⟩, rfl⟩
    have hm0 : m = 0 := by omega
    subst hm0
    exact key3f_face c hT hm
  · rintro rfl
    exact ⟨⟨0, m0⟩, key3f_face c hT m0⟩

/-- The face of a key-3 cluster (plain) is a 5-face. -/
theorem key3f_len {H : HK.HKData G} {f : H.ρ.Face} (c : Cluster H f) (hT : c.T = Tree.tdxKeyT 3 false) :
    H.ρ.faceLen (H.ρ.nbr c.d₀ 0) = 5 := by
  have hl : c.T.faces.length = 1 := by rw [hT]; decide
  have m0 : 0 < c.T.faces.length := by omega
  rw [← key3f_face c hT m0, L72.face_len_tv c 0 m0, hT]
  decide

end Erdos64.Planar.Top.R10F.Max9

namespace Erdos64.Planar.Top.R10F.Arr17C

open SimpleGraph Finset HK.S5 HK.S3 Erdos64.Planar.Top.Brg Erdos64.Planar.Top.R10F.Arr17K
  Erdos64.Planar.Top.R10F.Arr17S

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **MAX pair (5, 5): class 5 (S5, key 3), pattern `[(-2, 3), (-1, 6)]`**, forward orientation (normalised
arrangements). -/
theorem max_c5p5 {H : HK.HKData G} {D : G.Dart} {R : Finset (Cluster H (H.ρ.face D))} {a : Arr}
    (hL : Live H D R a) (hN : Normal a) {s : ℕ} (hc5 : a.cls.getD s 99 = 5)
    (h : maxKill (slots a.cls a.ori a.gl 0) a.word s 5 = true) : False := by
  have hs : s < a.cls.length := slot_lt hc5 (by decide)
  obtain ⟨r, c, hc, h17, hclass, hmir, hd0, hslot, hword⟩ := live_slot hL hs
  have hori : a.ori.getD s true = true := hN s hs (by rw [hc5]; decide)
  have hk : keyOf c = 3 := Max9.key_class5 c (hclass.trans hc5)
  have hT : c.T = Tree.tdxKeyT 3 false := by rw [mirOf_spec c, hk, hmir, hori, Bool.not_true]
  have hmem : ∀ e, e = (6, 3) ∨ e = (7, 6) → e ∈ (maxPats (a.cls.getD s 99)).getD 5 [] := by
    intro e he
    rw [hc5]
    rcases he with rfl | rfl <;> decide
  have hm3 : getW a.word (if a.ori.getD s true then (spos a.cls a.gl s + 6 + 9) % 17
      else (spos a.cls a.gl s + (chainOf (a.cls.getD s 99)).length + 24 - 6) % 17) = 3 :=
    maxKill_pat h hslot (6, 3) (hmem _ (Or.inl rfl))
  have hm6 : getW a.word (if a.ori.getD s true then (spos a.cls a.gl s + 7 + 9) % 17
      else (spos a.cls a.gl s + (chainOf (a.cls.getD s 99)).length + 24 - 7) % 17) = 6 :=
    maxKill_pat h hslot (7, 6) (hmem _ (Or.inr rfl))
  rw [hori, if_pos (show true = true from rfl)] at hm3 hm6
  have hj3 := hword ((spos a.cls a.gl s + 6 + 9) % 17) (Nat.mod_lt _ (by norm_num)) (by rw [hm3]; norm_num)
  have hj6 := hword ((spos a.cls a.gl s + 7 + 9) % 17) (Nat.mod_lt _ (by norm_num)) (by rw [hm6]; norm_num)
  rw [hm3] at hj3
  rw [hm6] at hj6
  -- the `(3,6)` cluster before the slot
  have h3' : H.ρ.faceLen (H.ρ.nbr (H.ρ.fdart D (r + spos a.cls a.gl s + 15)) 0) = 3 := by
    rw [nbr_fdart, nbr_congr H D (a := 0 + (r + spos a.cls a.gl s + 15)) (b := r + (spos a.cls a.gl s + 6 + 9) % 17)
      (by rw [h17]; omega)]
    exact hj3
  have h6' : H.ρ.faceLen (H.ρ.nbr (H.ρ.fdart D (r + spos a.cls a.gl s + 15)) 1) = 6 := by
    rw [nbr_fdart, nbr_congr H D (a := 1 + (r + spos a.cls a.gl s + 15)) (b := r + (spos a.cls a.gl s + 7 + 9) % 17)
      (by rw [h17]; omega)]
    exact hj6
  obtain ⟨c2, hT2, hd2, hfs2⟩ := Max17.r10f_cluster36_at H (H.ρ.fdart D (r + spos a.cls a.gl s + 15))
    (H.ρ.face_fdart D _) h3' h6'
  have hT2' : c2.T = Tree.tdxKeyT 11 false := by
    rw [hT2]
    rfl
  -- the slot 5-face is the face after the path of `c2`
  have hS : H.ρ.nbr c2.d₀ 2 = H.ρ.nbr c.d₀ 0 := by
    rw [hd2, hd0, nbr_fdart, nbr_fdart]
    exact nbr_congr H D (by rw [h17]; omega)
  have hX5 : H.ρ.faceLen (H.ρ.nbr c2.d₀ 2) = 5 := by
    rw [hS]
    exact Max9.key3f_len c hT
  have h11 : 11 ≤ H.ρ.faceLen (H.ρ.face D) := by omega
  obtain ⟨c3, -, -, hsub23, hin⟩ := Max9.x12_cl H c2 h11 hT2' hX5
  -- the face set of the slot cluster lies strictly in that of `c3`
  have hfs := Max9.key3f_faceSet c hT
  have hsub : c.faceSet ⊆ c3.faceSet := by
    rw [hfs, Finset.singleton_subset_iff, ← hS]
    exact hin
  have hin3 : H.ρ.nbr c2.d₀ 0 ∈ c3.faceSet :=
    hsub23 (by rw [hfs2, hd2]; exact Finset.mem_insert_self _ _)
  have hne : c.faceSet ≠ c3.faceSet := by
    intro he
    rw [← he, hfs, Finset.mem_singleton] at hin3
    have h' := congrArg H.ρ.faceLen hin3
    rw [hd2, h3', Max9.key3f_len c hT] at h'
    omega
  exact not_ssubset_of_mem_piF hc (Finset.ssubset_iff_subset_ne.2 ⟨hsub, hne⟩)

/-- **MAX pair (5, 6): class 5 (S5, key 3), pattern `[(1, 6), (2, 3)]`**, forward orientation (normalised
arrangements). -/
theorem max_c5p6 {H : HK.HKData G} {D : G.Dart} {R : Finset (Cluster H (H.ρ.face D))} {a : Arr}
    (hL : Live H D R a) (hN : Normal a) {s : ℕ} (hc5 : a.cls.getD s 99 = 5)
    (h : maxKill (slots a.cls a.ori a.gl 0) a.word s 6 = true) : False := by
  have hs : s < a.cls.length := slot_lt hc5 (by decide)
  obtain ⟨r, c, hc, h17, hclass, hmir, hd0, hslot, hword⟩ := live_slot hL hs
  have hori : a.ori.getD s true = true := hN s hs (by rw [hc5]; decide)
  have hk : keyOf c = 3 := Max9.key_class5 c (hclass.trans hc5)
  have hT : c.T = Tree.tdxKeyT 3 false := by rw [mirOf_spec c, hk, hmir, hori, Bool.not_true]
  have hmem : ∀ e, e = (9, 6) ∨ e = (10, 3) → e ∈ (maxPats (a.cls.getD s 99)).getD 6 [] := by
    intro e he
    rw [hc5]
    rcases he with rfl | rfl <;> decide
  have hm6 : getW a.word (if a.ori.getD s true then (spos a.cls a.gl s + 9 + 9) % 17
      else (spos a.cls a.gl s + (chainOf (a.cls.getD s 99)).length + 24 - 9) % 17) = 6 :=
    maxKill_pat h hslot (9, 6) (hmem _ (Or.inl rfl))
  have hm3 : getW a.word (if a.ori.getD s true then (spos a.cls a.gl s + 10 + 9) % 17
      else (spos a.cls a.gl s + (chainOf (a.cls.getD s 99)).length + 24 - 10) % 17) = 3 :=
    maxKill_pat h hslot (10, 3) (hmem _ (Or.inr rfl))
  rw [hori, if_pos (show true = true from rfl)] at hm6 hm3
  have hj6 := hword ((spos a.cls a.gl s + 9 + 9) % 17) (Nat.mod_lt _ (by norm_num)) (by rw [hm6]; norm_num)
  have hj3 := hword ((spos a.cls a.gl s + 10 + 9) % 17) (Nat.mod_lt _ (by norm_num)) (by rw [hm3]; norm_num)
  rw [hm6] at hj6
  rw [hm3] at hj3
  -- the `(6,3)` cluster after the slot
  have h6' : H.ρ.faceLen (H.ρ.nbr (H.ρ.fdart D (r + spos a.cls a.gl s + 1)) 0) = 6 := by
    rw [nbr_fdart, nbr_congr H D (a := 0 + (r + spos a.cls a.gl s + 1)) (b := r + (spos a.cls a.gl s + 9 + 9) % 17)
      (by rw [h17]; omega)]
    exact hj6
  have h3' : H.ρ.faceLen (H.ρ.nbr (H.ρ.fdart D (r + spos a.cls a.gl s + 1)) 1) = 3 := by
    rw [nbr_fdart, nbr_congr H D (a := 1 + (r + spos a.cls a.gl s + 1)) (b := r + (spos a.cls a.gl s + 10 + 9) % 17)
      (by rw [h17]; omega)]
    exact hj3
  obtain ⟨c2, hT2, hd2, hfs2⟩ := Max9.cluster63_at H (H.ρ.fdart D (r + spos a.cls a.gl s + 1))
    (H.ρ.face_fdart D _) h6' h3'
  have hT2' : c2.T = Tree.tdxKeyT 11 true := by
    rw [hT2]
    rfl
  -- the slot 5-face is the face before the path of `c2`
  have hS : H.ρ.nbr c2.d₀ (H.ρ.faceLen (H.ρ.face D) - 1) = H.ρ.nbr c.d₀ 0 := by
    rw [hd2, hd0, h17, nbr_fdart, nbr_fdart]
    exact nbr_congr H D (by rw [h17]; omega)
  have hX5 : H.ρ.faceLen (H.ρ.nbr c2.d₀ (H.ρ.faceLen (H.ρ.face D) - 1)) = 5 := by
    rw [hS]
    exact Max9.key3f_len c hT
  have h11 : 11 ≤ H.ρ.faceLen (H.ρ.face D) := by omega
  obtain ⟨c3, -, -, hsub23, hin⟩ := Max9.x12t_cl H c2 h11 hT2' hX5
  -- the face set of the slot cluster lies strictly in that of `c3`
  have hfs := Max9.key3f_faceSet c hT
  have hsub : c.faceSet ⊆ c3.faceSet := by
    rw [hfs, Finset.singleton_subset_iff, ← hS]
    exact hin
  have hin3 : H.ρ.nbr c2.d₀ 1 ∈ c3.faceSet :=
    hsub23 (by rw [hfs2, hd2]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have hne : c.faceSet ≠ c3.faceSet := by
    intro he
    rw [← he, hfs, Finset.mem_singleton] at hin3
    have h' := congrArg H.ρ.faceLen hin3
    rw [hd2, h3', Max9.key3f_len c hT] at h'
    omega
  exact not_ssubset_of_mem_piF hc (Finset.ssubset_iff_subset_ne.2 ⟨hsub, hne⟩)

end Erdos64.Planar.Top.R10F.Arr17C

end

#print axioms Erdos64.Planar.Top.R10F.Max9.key_class5
#print axioms Erdos64.Planar.Top.R10F.Max9.key3f_faceSet
#print axioms Erdos64.Planar.Top.R10F.Arr17C.max_c5p5
#print axioms Erdos64.Planar.Top.R10F.Arr17C.max_c5p6
