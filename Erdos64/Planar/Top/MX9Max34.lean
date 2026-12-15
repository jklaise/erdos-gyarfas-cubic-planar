/-
Erdős Problem 64 for cubic planar graphs: the MAX records (class 3, pattern 1) and (class 4, pattern 1) of the size-17
certificates (agent MAX9, 2026-12-11). Classes 3 (S35a) and 4 (S35b) both have key 2 (chain `[3,5]`, not palindromic,
both orientations); their pattern 1 is `[(2, 6), (3, 3)]` (104 and 41 records, run 109): a 6-face and a 3-face after
the chain. With the slot faces this is the type `hk08` `(3,5,6,3)`:
* forward (slot of type `hk02`): the 6-face and the 3-face form a cluster of type `hk11.mirror` (`cluster63_at`);
  with the slot 5-face before it, a cluster of type `hk12.mirror` (`x12t_cl`); with the slot 3-face before that, a
  cluster of type `hk08` (`x08_cl`);
* backward (slot of type `hk02.mirror`, the pattern faces before the slot): the 3-face and the 6-face form a cluster of
  type `hk11` (R10F's `r10f_cluster36_at`); with the slot 5-face after it, `hk12` (`x12_cl`); with the slot 3-face
  after that, `hk08.mirror` (`x08t_cl`).
In both cases the face set of the slot cluster lies strictly in the face set of the last cluster (the 6-face is new),
against `c ∈ Π_f`.
-/
module

public import Erdos64.Planar.Top.R10FSlot17
public import Erdos64.Planar.Top.R10FCl36
public import Erdos64.Planar.Top.MX9Cl63
public import Erdos64.Planar.Top.MX9X12F
public import Erdos64.Planar.Top.MX9X12T
public import Erdos64.Planar.Top.MX9X08F
public import Erdos64.Planar.Top.MX9X08T

/-!
# MAX pairs (3, 1) and (4, 1)

* `Max9.key_class3b`, `Max9.key_class4`: a cluster of class 3 or 4 has key 2.
* `Max9.key2f_*`, `Max9.key2t_*`: the two faces of a key-2 cluster are `nbr c.d₀ 0`, `nbr c.d₀ 1` (lengths 3, 5 plain;
  5, 3 mirror).
* `max_k2p1`: no live arrangement fires the MAX record `22 s 1` at a slot `s` of class 3 or 4, in either orientation;
  `max_c3p1`, `max_c4p1`: the two pairs.
-/

@[expose] public section

namespace Erdos64.Planar.Top.R10F.Max9

open SimpleGraph Finset HK.S5 HK.S3 Erdos64.Planar.Top.Brg Erdos64.Planar.Top.R10F.Arr17K
  Erdos64.Planar.Top.R10F.Arr17C

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem code3b : ∀ k < 37, codeOfKey k ≠ 3 := by
  decide +kernel

theorem code4 : ∀ k < 37, codeOfKey k ≠ 4 := by
  decide +kernel

/-- A cluster of class 3 has key 2. -/
theorem key_class3b {H : HK.HKData G} {f : H.ρ.Face} (c : Cluster H f) (hx : classOf c = 3) : keyOf c = 2 := by
  obtain ⟨-, h36, -⟩ := keyOf_spec c
  simp only [classOf] at hx
  by_cases k1 : keyOf c = 1
  · rw [if_pos k1] at hx
    split_ifs at hx <;> omega
  · rw [if_neg k1] at hx
    by_cases k2 : keyOf c = 2
    · exact k2
    · rw [if_neg k2] at hx
      exact absurd hx (code3b (keyOf c) (by omega))

/-- A cluster of class 4 has key 2. -/
theorem key_class4 {H : HK.HKData G} {f : H.ρ.Face} (c : Cluster H f) (hx : classOf c = 4) : keyOf c = 2 := by
  obtain ⟨-, h36, -⟩ := keyOf_spec c
  simp only [classOf] at hx
  by_cases k1 : keyOf c = 1
  · rw [if_pos k1] at hx
    split_ifs at hx <;> omega
  · rw [if_neg k1] at hx
    by_cases k2 : keyOf c = 2
    · exact k2
    · rw [if_neg k2] at hx
      exact absurd hx (code4 (keyOf c) (by omega))

/-! ### The faces of a key-2 cluster -/

theorem key2f_face0 {H : HK.HKData G} {f : H.ρ.Face} (c : Cluster H f) (hT : c.T = Tree.tdxKeyT 2 false)
    (m0 : 0 < c.T.faces.length) : H.ρ.face (c.dart ⟨0, m0⟩) = H.ρ.nbr c.d₀ 0 := by
  have hP : H.ρ.fdart (c.dart ⟨0, m0⟩) 1 = (H.ρ.fdart c.d₀ 0).symm :=
    L72.path_dart_symm c 0 m0 1 0 (by rw [hT]; decide) (by rw [hT]; decide) (by rw [hT]; decide)
  rw [← H.ρ.face_fdart (c.dart ⟨0, m0⟩) 1, hP]
  rfl

theorem key2f_face1 {H : HK.HKData G} {f : H.ρ.Face} (c : Cluster H f) (hT : c.T = Tree.tdxKeyT 2 false)
    (m1 : 1 < c.T.faces.length) : H.ρ.face (c.dart ⟨1, m1⟩) = H.ρ.nbr c.d₀ 1 := by
  have hP : H.ρ.fdart (c.dart ⟨1, m1⟩) 3 = (H.ρ.fdart c.d₀ 1).symm :=
    L72.path_dart_symm c 1 m1 3 1 (by rw [hT]; decide) (by rw [hT]; decide) (by rw [hT]; decide)
  rw [← H.ρ.face_fdart (c.dart ⟨1, m1⟩) 3, hP]
  rfl

theorem key2t_face0 {H : HK.HKData G} {f : H.ρ.Face} (c : Cluster H f) (hT : c.T = Tree.tdxKeyT 2 true)
    (m0 : 0 < c.T.faces.length) : H.ρ.face (c.dart ⟨0, m0⟩) = H.ρ.nbr c.d₀ 1 := by
  have hP : H.ρ.fdart (c.dart ⟨0, m0⟩) 0 = (H.ρ.fdart c.d₀ 1).symm :=
    L72.path_dart_symm c 0 m0 0 1 (by rw [hT]; decide) (by rw [hT]; decide) (by rw [hT]; decide)
  rw [← H.ρ.face_fdart (c.dart ⟨0, m0⟩) 0, hP]
  rfl

theorem key2t_face1 {H : HK.HKData G} {f : H.ρ.Face} (c : Cluster H f) (hT : c.T = Tree.tdxKeyT 2 true)
    (m1 : 1 < c.T.faces.length) : H.ρ.face (c.dart ⟨1, m1⟩) = H.ρ.nbr c.d₀ 0 := by
  have hP : H.ρ.fdart (c.dart ⟨1, m1⟩) 0 = (H.ρ.fdart c.d₀ 0).symm :=
    L72.path_dart_symm c 1 m1 0 0 (by rw [hT]; decide) (by rw [hT]; decide) (by rw [hT]; decide)
  rw [← H.ρ.face_fdart (c.dart ⟨1, m1⟩) 0, hP]
  rfl

/-- A key-2 cluster (plain): the face across the first path edge is a 3-face, across the second a 5-face. -/
theorem key2f_len {H : HK.HKData G} {f : H.ρ.Face} (c : Cluster H f) (hT : c.T = Tree.tdxKeyT 2 false) :
    H.ρ.faceLen (H.ρ.nbr c.d₀ 0) = 3 ∧ H.ρ.faceLen (H.ρ.nbr c.d₀ 1) = 5 := by
  have hl : c.T.faces.length = 2 := by rw [hT]; decide
  have m0 : 0 < c.T.faces.length := by omega
  have m1 : 1 < c.T.faces.length := by omega
  constructor
  · rw [← key2f_face0 c hT m0, L72.face_len_tv c 0 m0, hT]
    decide
  · rw [← key2f_face1 c hT m1, L72.face_len_tv c 1 m1, hT]
    decide

/-- A key-2 cluster (mirror): the face across the first path edge is a 5-face, across the second a 3-face. -/
theorem key2t_len {H : HK.HKData G} {f : H.ρ.Face} (c : Cluster H f) (hT : c.T = Tree.tdxKeyT 2 true) :
    H.ρ.faceLen (H.ρ.nbr c.d₀ 0) = 5 ∧ H.ρ.faceLen (H.ρ.nbr c.d₀ 1) = 3 := by
  have hl : c.T.faces.length = 2 := by rw [hT]; decide
  have m0 : 0 < c.T.faces.length := by omega
  have m1 : 1 < c.T.faces.length := by omega
  constructor
  · rw [← key2t_face1 c hT m1, L72.face_len_tv c 1 m1, hT]
    decide
  · rw [← key2t_face0 c hT m0, L72.face_len_tv c 0 m0, hT]
    decide

/-- The face set of a key-2 cluster (plain) lies in every set holding `nbr c.d₀ 0` and `nbr c.d₀ 1`. -/
theorem key2f_sub {H : HK.HKData G} {f : H.ρ.Face} (c : Cluster H f) (hT : c.T = Tree.tdxKeyT 2 false)
    (S : Finset H.ρ.Face) (h0 : H.ρ.nbr c.d₀ 0 ∈ S) (h1 : H.ρ.nbr c.d₀ 1 ∈ S) : c.faceSet ⊆ S := by
  have hl : c.T.faces.length = 2 := by rw [hT]; decide
  intro g hg
  obtain ⟨⟨m, hm⟩, rfl⟩ := (Cluster.mem_faceSet_iff c g).1 hg
  have hm2 : m < 2 := by omega
  interval_cases m
  · rw [key2f_face0 c hT hm]
    exact h0
  · rw [key2f_face1 c hT hm]
    exact h1

/-- The face set of a key-2 cluster (mirror) lies in every set holding `nbr c.d₀ 0` and `nbr c.d₀ 1`. -/
theorem key2t_sub {H : HK.HKData G} {f : H.ρ.Face} (c : Cluster H f) (hT : c.T = Tree.tdxKeyT 2 true)
    (S : Finset H.ρ.Face) (h0 : H.ρ.nbr c.d₀ 0 ∈ S) (h1 : H.ρ.nbr c.d₀ 1 ∈ S) : c.faceSet ⊆ S := by
  have hl : c.T.faces.length = 2 := by rw [hT]; decide
  intro g hg
  obtain ⟨⟨m, hm⟩, rfl⟩ := (Cluster.mem_faceSet_iff c g).1 hg
  have hm2 : m < 2 := by omega
  interval_cases m
  · rw [key2t_face0 c hT hm]
    exact h1
  · rw [key2t_face1 c hT hm]
    exact h0

end Erdos64.Planar.Top.R10F.Max9

namespace Erdos64.Planar.Top.R10F.Arr17C

open SimpleGraph Finset HK.S5 HK.S3 Erdos64.Planar.Top.Brg Erdos64.Planar.Top.R10F.Arr17K
  Erdos64.Planar.Top.R10F.Arr17S

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **MAX pattern 1 of the key-2 classes 3 and 4, `[(2, 6), (3, 3)]`**, both orientations. -/
theorem max_k2p1 {H : HK.HKData G} {D : G.Dart} {R : Finset (Cluster H (H.ρ.face D))} {a : Arr}
    (hL : Live H D R a) {s : ℕ} (hc : a.cls.getD s 99 = 3 ∨ a.cls.getD s 99 = 4)
    (h : maxKill (slots a.cls a.ori a.gl 0) a.word s 1 = true) : False := by
  have hs : s < a.cls.length := by
    rcases hc with hc | hc
    · exact slot_lt hc (by decide)
    · exact slot_lt hc (by decide)
  obtain ⟨r, c, hc', h17, hclass, hmir, hd0, hslot, hword⟩ := live_slot hL hs
  have hk : keyOf c = 2 := by
    rcases hc with hc | hc
    · exact Max9.key_class3b c (hclass.trans hc)
    · exact Max9.key_class4 c (hclass.trans hc)
  have hmem : ∀ e, e = (10, 6) ∨ e = (11, 3) → e ∈ (maxPats (a.cls.getD s 99)).getD 1 [] := by
    intro e he
    rcases hc with hc | hc <;> rw [hc] <;> rcases he with rfl | rfl <;> decide
  have hL2 : (chainOf (a.cls.getD s 99)).length = 2 := by
    rcases hc with hc | hc <;> rw [hc] <;> rfl
  have hm6 : getW a.word (if a.ori.getD s true then (spos a.cls a.gl s + 10 + 9) % 17
      else (spos a.cls a.gl s + (chainOf (a.cls.getD s 99)).length + 24 - 10) % 17) = 6 :=
    maxKill_pat h hslot (10, 6) (hmem _ (Or.inl rfl))
  have hm3 : getW a.word (if a.ori.getD s true then (spos a.cls a.gl s + 11 + 9) % 17
      else (spos a.cls a.gl s + (chainOf (a.cls.getD s 99)).length + 24 - 11) % 17) = 3 :=
    maxKill_pat h hslot (11, 3) (hmem _ (Or.inr rfl))
  rw [hL2] at hm6 hm3
  have h11 : 11 ≤ H.ρ.faceLen (H.ρ.face D) := by omega
  cases ho : a.ori.getD s true with
  | true =>
    rw [ho, if_pos (show true = true from rfl)] at hm6 hm3
    have hj6 := hword ((spos a.cls a.gl s + 10 + 9) % 17) (Nat.mod_lt _ (by norm_num)) (by rw [hm6]; norm_num)
    have hj3 := hword ((spos a.cls a.gl s + 11 + 9) % 17) (Nat.mod_lt _ (by norm_num)) (by rw [hm3]; norm_num)
    rw [hm6] at hj6
    rw [hm3] at hj3
    have hT : c.T = Tree.tdxKeyT 2 false := by rw [mirOf_spec c, hk, hmir, ho, Bool.not_true]
    -- the `(6,3)` cluster after the slot
    have h6' : H.ρ.faceLen (H.ρ.nbr (H.ρ.fdart D (r + spos a.cls a.gl s + 2)) 0) = 6 := by
      rw [nbr_fdart, nbr_congr H D (a := 0 + (r + spos a.cls a.gl s + 2))
        (b := r + (spos a.cls a.gl s + 10 + 9) % 17) (by rw [h17]; omega)]
      exact hj6
    have h3' : H.ρ.faceLen (H.ρ.nbr (H.ρ.fdart D (r + spos a.cls a.gl s + 2)) 1) = 3 := by
      rw [nbr_fdart, nbr_congr H D (a := 1 + (r + spos a.cls a.gl s + 2))
        (b := r + (spos a.cls a.gl s + 11 + 9) % 17) (by rw [h17]; omega)]
      exact hj3
    obtain ⟨c2, hT2, hd2, hfs2⟩ := Max9.cluster63_at H (H.ρ.fdart D (r + spos a.cls a.gl s + 2))
      (H.ρ.face_fdart D _) h6' h3'
    have hT2' : c2.T = Tree.tdxKeyT 11 true := by
      rw [hT2]
      rfl
    -- the slot 5-face is the face before the path of `c2`
    have hS5 : H.ρ.nbr c2.d₀ (H.ρ.faceLen (H.ρ.face D) - 1) = H.ρ.nbr c.d₀ 1 := by
      rw [hd2, hd0, h17, nbr_fdart, nbr_fdart]
      exact nbr_congr H D (by rw [h17]; omega)
    obtain ⟨c3, hT3, hd3, hsub23, hin3⟩ := Max9.x12t_cl H c2 h11 hT2'
      (by rw [hS5]; exact (Max9.key2f_len c hT).2)
    -- the slot 3-face is the face before the path of `c3`
    have hS3 : H.ρ.nbr c3.d₀ (H.ρ.faceLen (H.ρ.face D) - 1) = H.ρ.nbr c.d₀ 0 := by
      rw [hd3, hd2, hd0, h17, nbr_fdart, nbr_fdart, nbr_fdart]
      exact nbr_congr H D (by rw [h17]; omega)
    obtain ⟨c4, -, -, hsub34, hin4⟩ := Max9.x08_cl H c3 h11 hT3 (by rw [hS3]; exact (Max9.key2f_len c hT).1)
    -- the face set of the slot cluster lies strictly in that of `c4` (the 6-face is new)
    have hsub : c.faceSet ⊆ c4.faceSet := by
      refine Max9.key2f_sub c hT _ ?_ ?_
      · rw [← hS3]
        exact hin4
      · rw [← hS5]
        exact hsub34 hin3
    have h6in : H.ρ.nbr c2.d₀ 0 ∈ c4.faceSet :=
      hsub34 (hsub23 (by rw [hfs2, hd2]; exact Finset.mem_insert_self _ _))
    have hne : c.faceSet ≠ c4.faceSet := by
      intro he
      rw [← he] at h6in
      exact T54M.not_mem_faceSet_len c _ (by rw [hd2, h6', hT]; decide) h6in
    exact not_ssubset_of_mem_piF hc' (Finset.ssubset_iff_subset_ne.2 ⟨hsub, hne⟩)
  | false =>
    rw [ho, if_neg (show ¬(false = true) by decide)] at hm6 hm3
    have hj6 := hword ((spos a.cls a.gl s + 2 + 24 - 10) % 17) (Nat.mod_lt _ (by norm_num))
      (by rw [hm6]; norm_num)
    have hj3 := hword ((spos a.cls a.gl s + 2 + 24 - 11) % 17) (Nat.mod_lt _ (by norm_num))
      (by rw [hm3]; norm_num)
    rw [hm6] at hj6
    rw [hm3] at hj3
    have hT : c.T = Tree.tdxKeyT 2 true := by rw [mirOf_spec c, hk, hmir, ho, Bool.not_false]
    -- the `(3,6)` cluster before the slot
    have h3' : H.ρ.faceLen (H.ρ.nbr (H.ρ.fdart D (r + spos a.cls a.gl s + 15)) 0) = 3 := by
      rw [nbr_fdart, nbr_congr H D (a := 0 + (r + spos a.cls a.gl s + 15))
        (b := r + (spos a.cls a.gl s + 2 + 24 - 11) % 17) (by rw [h17]; omega)]
      exact hj3
    have h6' : H.ρ.faceLen (H.ρ.nbr (H.ρ.fdart D (r + spos a.cls a.gl s + 15)) 1) = 6 := by
      rw [nbr_fdart, nbr_congr H D (a := 1 + (r + spos a.cls a.gl s + 15))
        (b := r + (spos a.cls a.gl s + 2 + 24 - 10) % 17) (by rw [h17]; omega)]
      exact hj6
    obtain ⟨c2, hT2, hd2, hfs2⟩ := Max17.r10f_cluster36_at H (H.ρ.fdart D (r + spos a.cls a.gl s + 15))
      (H.ρ.face_fdart D _) h3' h6'
    have hT2' : c2.T = Tree.tdxKeyT 11 false := by
      rw [hT2]
      rfl
    -- the slot 5-face is the face after the path of `c2`
    have hS5 : H.ρ.nbr c2.d₀ 2 = H.ρ.nbr c.d₀ 0 := by
      rw [hd2, hd0, nbr_fdart, nbr_fdart]
      exact nbr_congr H D (by rw [h17]; omega)
    obtain ⟨c3, hT3, hd3, hsub23, hin3⟩ := Max9.x12_cl H c2 h11 hT2'
      (by rw [hS5]; exact (Max9.key2t_len c hT).1)
    -- the slot 3-face is the face after the path of `c3`
    have hS3 : H.ρ.nbr c3.d₀ 3 = H.ρ.nbr c.d₀ 1 := by
      rw [hd3, hd2, hd0, nbr_fdart, nbr_fdart]
      exact nbr_congr H D (by rw [h17]; omega)
    obtain ⟨c4, -, -, hsub34, hin4⟩ := Max9.x08t_cl H c3 h11 hT3 (by rw [hS3]; exact (Max9.key2t_len c hT).2)
    -- the face set of the slot cluster lies strictly in that of `c4` (the 6-face is new)
    have hsub : c.faceSet ⊆ c4.faceSet := by
      refine Max9.key2t_sub c hT _ ?_ ?_
      · rw [← hS5]
        exact hsub34 hin3
      · rw [← hS3]
        exact hin4
    have h6in : H.ρ.nbr c2.d₀ 1 ∈ c4.faceSet :=
      hsub34 (hsub23 (by rw [hfs2, hd2]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
    have hne : c.faceSet ≠ c4.faceSet := by
      intro he
      rw [← he] at h6in
      exact T54M.not_mem_faceSet_len c _ (by rw [hd2, h6', hT]; decide) h6in
    exact not_ssubset_of_mem_piF hc' (Finset.ssubset_iff_subset_ne.2 ⟨hsub, hne⟩)

/-- **MAX pair (3, 1): class 3 (S35a, key 2), pattern `[(2, 6), (3, 3)]`**, both orientations. -/
theorem max_c3p1 {H : HK.HKData G} {D : G.Dart} {R : Finset (Cluster H (H.ρ.face D))} {a : Arr}
    (hL : Live H D R a) {s : ℕ} (hc3 : a.cls.getD s 99 = 3)
    (h : maxKill (slots a.cls a.ori a.gl 0) a.word s 1 = true) : False :=
  max_k2p1 hL (Or.inl hc3) h

/-- **MAX pair (4, 1): class 4 (S35b, key 2), pattern `[(2, 6), (3, 3)]`**, both orientations. -/
theorem max_c4p1 {H : HK.HKData G} {D : G.Dart} {R : Finset (Cluster H (H.ρ.face D))} {a : Arr}
    (hL : Live H D R a) {s : ℕ} (hc4 : a.cls.getD s 99 = 4)
    (h : maxKill (slots a.cls a.ori a.gl 0) a.word s 1 = true) : False :=
  max_k2p1 hL (Or.inr hc4) h

end Erdos64.Planar.Top.R10F.Arr17C

end

#print axioms Erdos64.Planar.Top.R10F.Max9.key2f_sub
#print axioms Erdos64.Planar.Top.R10F.Max9.key2t_sub
#print axioms Erdos64.Planar.Top.R10F.Arr17C.max_k2p1
#print axioms Erdos64.Planar.Top.R10F.Arr17C.max_c3p1
#print axioms Erdos64.Planar.Top.R10F.Arr17C.max_c4p1
