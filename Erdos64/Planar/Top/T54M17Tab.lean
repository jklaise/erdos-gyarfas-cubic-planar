/-
Erdős Problem 64 for cubic planar graphs: Table 5.4 at length 17 in the class variables of the size-17 model
(agent T54M, 2026-12-10).
-/
module

public import Erdos64.Planar.Top.T54M17K810
public import Erdos64.Planar.Top.T54M18Bound
public import Erdos64.Planar.Top.R10FArrReal

/-!
# Table 5.4 at length 17

* `v17 c`: R10F's class code `R10F.Arr17K.classOf c` if it is below `23` (the 23 classes of the size-17 model),
  else `100 + keyOf c`.
* `u17`: the values: `cval17` on the 23 classes (the values of T54M Step 15 and of the existing table), `uW` on the
  other keys.
* `t54m_key1R`: key 1 with no 9-face at an end and both ends `10`-faces or no `10`-face at an end (R10F's class code
  2): `chf ≤ 4/3` at every length `≥ 11` (driver Y with the class predicate; COMPUTED s38).
* `table17`: `chf H c ≤ u17 (v17 c)` for every cluster of `Π_f` at a face of length 17, given the pair `(27, 27)` at
  17 (it enters through `t54m_table`, the keys at `uW`).
-/

@[expose] public section

namespace Erdos64.Planar.Top.T54M

open SimpleGraph Finset HK.S5 HK.S3 Top.Brg L72

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The class variable of a cluster at length 17: R10F's class code (below 23), else `100 + key`. -/
noncomputable def v17 {H : HK.HKData G} {f : H.ρ.Face} (c : Cluster H f) : ℕ :=
  if R10F.Arr17K.classOf c < 23 then R10F.Arr17K.classOf c else 100 + keyOf c

/-- The values of the 23 classes (codes of `R10F.Arr17K.classOf`: S3a, S3b, S3c, S35a, S35b, S5, S35C, S353, S636,
S6365, S3563, S63653, S36, S53935, T66566, S365, S36633, S39335, S539335C, S5C39335C, S636633, T653, T6656). -/
def cval17 : List ℚ :=
  [3 / 2, 7 / 5, 4 / 3, 8 / 3, 7 / 3, 1, 8 / 3, 8 / 3, 10 / 3, 4, 4, 16 / 3, 2, 16 / 3, 2, 8 / 3, 11 / 3, 25 / 6,
    11 / 2, 17 / 3, 5, 9 / 2, 7 / 6]

/-- **Table 5.4 at length 17** in the class variables. -/
def u17 (v : ℕ) : ℚ := if v < 23 then cval17.getD v 0 else uW (v - 100)

theorem u17_big (k : ℕ) : u17 (100 + k) = uW k := by
  unfold u17
  rw [if_neg (by omega)]
  congr 1
  omega

theorem v17_lt {H : HK.HKData G} {f : H.ρ.Face} (c : Cluster H f) (h : R10F.Arr17K.classOf c < 23) :
    v17 c = R10F.Arr17K.classOf c := by
  unfold v17
  rw [if_pos h]

theorem v17_ge {H : HK.HKData G} {f : H.ρ.Face} (c : Cluster H f) (h : ¬ R10F.Arr17K.classOf c < 23) :
    v17 c = 100 + keyOf c := by
  unfold v17
  rw [if_neg h]

/-- The values of the keys other than 1 and 2 with a class code: `uW`, or one of the improved keys. -/
theorem u17_code_cases : ∀ k ∈ allKeys, k ≠ 1 → k ≠ 2 → R10F.Arr17K.codeOfKey k < 23 →
    u17 (R10F.Arr17K.codeOfKey k) = uW k ∨ k = 21 ∨ k = 4 ∨ k = 8 ∨ k = 10 ∨ k = 16 ∨ k = 15 ∨ k = 31 ∨
      k = 25 := by
  decide +kernel

theorem cls_k1 {H : HK.HKData G} {f : H.ρ.Face} (c : Cluster H f) (h1 : keyOf c = 1) :
    R10F.Arr17K.classOf c =
      (if H.ρ.faceLen (H.ρ.nbr c.d₀ (H.ρ.faceLen f - 1)) = 9 ∨ H.ρ.faceLen (H.ρ.nbr c.d₀ 1) = 9 then 0
       else if H.ρ.faceLen (H.ρ.nbr c.d₀ (H.ρ.faceLen f - 1)) = 10 ∧ H.ρ.faceLen (H.ρ.nbr c.d₀ 1) = 10 then 2
       else if H.ρ.faceLen (H.ρ.nbr c.d₀ (H.ρ.faceLen f - 1)) = 10 ∨ H.ρ.faceLen (H.ρ.nbr c.d₀ 1) = 10 then 1
       else 2) := by
  simp only [R10F.Arr17K.classOf]
  rw [if_pos h1]

theorem cls_k2 {H : HK.HKData G} {f : H.ρ.Face} (c : Cluster H f) (h2 : keyOf c = 2) :
    R10F.Arr17K.classOf c =
      (if H.ρ.faceLen (H.ρ.nbr c.d₀ (if mirOf c then 2 else H.ρ.faceLen f - 1)) = 9 then 3 else 4) := by
  simp only [R10F.Arr17K.classOf]
  rw [if_neg (by omega), if_pos h2]

theorem cls_other {H : HK.HKData G} {f : H.ρ.Face} (c : Cluster H f) (h1 : keyOf c ≠ 1) (h2 : keyOf c ≠ 2) :
    R10F.Arr17K.classOf c = R10F.Arr17K.codeOfKey (keyOf c) := by
  simp only [R10F.Arr17K.classOf]
  rw [if_neg h1, if_neg h2]

/-- **Key 1 in R10F's class code 2** (no 9-face at an end; both ends `10`-faces or no `10`-face at an end):
`chf ≤ 4/3` at every length `≥ 11`. -/
theorem t54m_key1R (H : HK.HKData G) (d₀ : G.Dart) (hn : 11 ≤ H.ρ.faceLen (H.ρ.face d₀))
    (c : Cluster H (H.ρ.face d₀)) (hc : c ∈ PiF H (H.ρ.face d₀)) (m : Bool) (hT : c.T = Tree.tdxKeyT 1 m)
    (h0 : H.ρ.faceLen (H.ρ.nbr c.d₀ (H.ρ.faceLen (H.ρ.face d₀) - 1)) ≠ 9)
    (hk : H.ρ.faceLen (H.ρ.nbr c.d₀ (c.T.path.length - 1)) ≠ 9)
    (h10 : (H.ρ.faceLen (H.ρ.nbr c.d₀ (H.ρ.faceLen (H.ρ.face d₀) - 1)) = 10 ∧
        H.ρ.faceLen (H.ρ.nbr c.d₀ (c.T.path.length - 1)) = 10) ∨
      (H.ρ.faceLen (H.ρ.nbr c.d₀ (H.ρ.faceLen (H.ρ.face d₀) - 1)) ≠ 10 ∧
        H.ρ.faceLen (H.ρ.nbr c.d₀ (c.T.path.length - 1)) ≠ 10)) : chf H c ≤ 4 / 3 := by
  have hS := pairsB H (H.ρ.faceLen (H.ρ.face d₀))
  have hcov := hcovB (H := H) (f := H.ρ.face d₀) 1 (by norm_num) (by norm_num) (by norm_num)
  have hlc : ∀ i < c.T.path.length, lnk H (H.ρ.spoke c.d₀ i).symm ≤ (fun _ => (1 : ℚ)) i :=
    fun i _ => S1315.lnk_le_one H _
  cases m
  · refine chf_driveYU H d₀ hn _ hS c hc 1 false hT hcov [3] [true, true] [true] [false]
      [false, true, true, false, false] [false, true, true, false, false] (fun _ => 1) [] []
      (fun a b => decide (a ≠ 9 ∧ b ≠ 9 ∧ ((a = 10 ∧ b = 10) ∨ (a ≠ 10 ∧ b ≠ 10)))) (4 / 3) hlc ?_ ?_ ?_
      t54mdat_1f (by decide +kernel)
    · intro j _ _ h5
      exact absurd ((t54u_nil_getD j).symm.trans h5) (by decide)
    · intro j _ _ h4 _
      exact absurd ((t54u_nil_getD j).symm.trans h4) (by decide)
    · exact decide_eq_true (by unfold cl; omega)
  · refine chf_driveYU H d₀ hn _ hS c hc 1 true hT hcov [3] [true, true] [true] [false]
      [false, true, true, false, false] [false, true, true, false, false] (fun _ => 1) [] []
      (fun a b => decide (a ≠ 9 ∧ b ≠ 9 ∧ ((a = 10 ∧ b = 10) ∨ (a ≠ 10 ∧ b ≠ 10)))) (4 / 3) hlc ?_ ?_ ?_
      t54mdat_1t (by decide +kernel)
    · intro j _ _ h5
      exact absurd ((t54u_nil_getD j).symm.trans h5) (by decide)
    · intro j _ _ h4 _
      exact absurd ((t54u_nil_getD j).symm.trans h4) (by decide)
    · exact decide_eq_true (by unfold cl; omega)

/-- **Table 5.4 at length 17** in the class variables `v17`, given the pair `(27, 27)` at 17. -/
theorem table17 (H : HK.HKData G) (d₀ : G.Dart) (hf : H.ρ.faceLen (H.ρ.face d₀) = 17)
    (h27 : TdxPairAt H 17 27 27) (c : Cluster H (H.ρ.face d₀)) (hc : c ∈ PiF H (H.ρ.face d₀)) :
    chf H c ≤ u17 (v17 c) := by
  have hn : 11 ≤ H.ρ.faceLen (H.ρ.face d₀) := by omega
  have h128 : H.ρ.faceLen (H.ρ.face d₀) ≤ 128 := by omega
  have hS : ∀ p ∈ Tree.cnsSetA, TdxPairAt H 17 p.1 p.2 := by
    intro p hp
    by_cases h : p = (27, 27)
    · subst h
      exact h27
    · exact L72.pairsB H 17 p ⟨hp.1, hp.2.1, hp.2.2, h⟩
  have hTab : ∀ k m, c.T = Tree.tdxKeyT k m → k ∈ allKeys → chf H c ≤ uW k := fun k m hm hk =>
    t54m_table H 17 (by norm_num) (by norm_num) hS d₀ hf c hc k m hk hm
  have hmir := mirOf_spec c
  have hkey := keyOf_mem_allKeys c
  by_cases h1 : keyOf c = 1
  · -- key 1: the classes S3a (code 0), S3b (code 1), S3c (code 2)
    have hT : c.T = Tree.tdxKeyT 1 (mirOf c) := by rw [← h1]; exact hmir
    have hpl : c.T.path.length = 2 := by rw [pathLen_keyOf c, h1]; decide
    have hk1 : H.ρ.nbr c.d₀ (c.T.path.length - 1) = H.ρ.nbr c.d₀ 1 := by rw [hpl]
    by_cases h9 : H.ρ.faceLen (H.ρ.nbr c.d₀ (H.ρ.faceLen (H.ρ.face d₀) - 1)) = 9 ∨
        H.ρ.faceLen (H.ρ.nbr c.d₀ 1) = 9
    · have hcl : R10F.Arr17K.classOf c = 0 := by rw [cls_k1 c h1, if_pos h9]
      rw [v17_lt c (by rw [hcl]; norm_num), hcl]
      exact (hTab 1 (mirOf c) hT (by decide)).trans (le_of_eq (by decide +kernel))
    · have h0 : H.ρ.faceLen (H.ρ.nbr c.d₀ (H.ρ.faceLen (H.ρ.face d₀) - 1)) ≠ 9 := fun h => h9 (Or.inl h)
      have hk : H.ρ.faceLen (H.ρ.nbr c.d₀ (c.T.path.length - 1)) ≠ 9 := by
        rw [hk1]
        exact fun h => h9 (Or.inr h)
      by_cases h10 : H.ρ.faceLen (H.ρ.nbr c.d₀ (H.ρ.faceLen (H.ρ.face d₀) - 1)) = 10 ∧
          H.ρ.faceLen (H.ρ.nbr c.d₀ 1) = 10
      · have hcl : R10F.Arr17K.classOf c = 2 := by rw [cls_k1 c h1, if_neg h9, if_pos h10]
        rw [v17_lt c (by rw [hcl]; norm_num), hcl]
        refine (t54m_key1R H d₀ hn c hc (mirOf c) hT h0 hk ?_).trans (le_of_eq (by decide +kernel))
        left
        rw [hk1]
        exact h10
      · by_cases h10' : H.ρ.faceLen (H.ρ.nbr c.d₀ (H.ρ.faceLen (H.ρ.face d₀) - 1)) = 10 ∨
            H.ρ.faceLen (H.ρ.nbr c.d₀ 1) = 10
        · have hcl : R10F.Arr17K.classOf c = 1 := by rw [cls_k1 c h1, if_neg h9, if_neg h10, if_pos h10']
          rw [v17_lt c (by rw [hcl]; norm_num), hcl]
          exact (t54m_key1N H d₀ hn c hc (mirOf c) hT h0 hk).trans (le_of_eq (by decide +kernel))
        · have hcl : R10F.Arr17K.classOf c = 2 := by rw [cls_k1 c h1, if_neg h9, if_neg h10, if_neg h10']
          rw [v17_lt c (by rw [hcl]; norm_num), hcl]
          refine (t54m_key1R H d₀ hn c hc (mirOf c) hT h0 hk ?_).trans (le_of_eq (by decide +kernel))
          right
          rw [hk1]
          exact ⟨fun h => h10' (Or.inl h), fun h => h10' (Or.inr h)⟩
  · by_cases h2 : keyOf c = 2
    · -- key 2: the classes S35a (code 3), S35b (code 4)
      have hT : c.T = Tree.tdxKeyT 2 (mirOf c) := by rw [← h2]; exact hmir
      cases hm : mirOf c
      · rw [hm] at hT
        have h' := k2f_chfU H 17 hf (by norm_num) c hc hT
        by_cases h9 : H.ρ.faceLen (H.ρ.nbr c.d₀ (H.ρ.faceLen (H.ρ.face d₀) - 1)) = 9
        · have hcl : R10F.Arr17K.classOf c = 3 := by
            rw [cls_k2 c h2, hm, if_neg (show ¬ (false = true) by decide), if_pos h9]
          rw [if_pos h9] at h'
          rw [v17_lt c (by rw [hcl]; norm_num), hcl]
          exact h'.trans (le_of_eq (by decide +kernel))
        · have hcl : R10F.Arr17K.classOf c = 4 := by
            rw [cls_k2 c h2, hm, if_neg (show ¬ (false = true) by decide), if_neg h9]
          rw [if_neg h9] at h'
          rw [v17_lt c (by rw [hcl]; norm_num), hcl]
          exact h'.trans (le_of_eq (by decide +kernel))
      · rw [hm] at hT
        have h' := k2t_chfU H 17 hf (by norm_num) c hc hT
        by_cases h9 : H.ρ.faceLen (H.ρ.nbr c.d₀ 2) = 9
        · have hcl : R10F.Arr17K.classOf c = 3 := by
            rw [cls_k2 c h2, hm, if_pos (show (true = true) from rfl), if_pos h9]
          rw [if_pos h9] at h'
          rw [v17_lt c (by rw [hcl]; norm_num), hcl]
          exact h'.trans (le_of_eq (by decide +kernel))
        · have hcl : R10F.Arr17K.classOf c = 4 := by
            rw [cls_k2 c h2, hm, if_pos (show (true = true) from rfl), if_neg h9]
          rw [if_neg h9] at h'
          rw [v17_lt c (by rw [hcl]; norm_num), hcl]
          exact h'.trans (le_of_eq (by decide +kernel))
    · -- the other keys
      have hcl := cls_other c h1 h2
      by_cases hlt : R10F.Arr17K.codeOfKey (keyOf c) < 23
      · rw [v17_lt c (by rw [hcl]; exact hlt), hcl]
        rcases u17_code_cases (keyOf c) hkey h1 h2 hlt with hu | hk | hk | hk | hk | hk | hk | hk | hk
        · rw [hu]
          exact hTab (keyOf c) (mirOf c) hmir hkey
        · rw [hk] at hmir ⊢
          exact (t54m_key21 H d₀ hn c hc (mirOf c) hmir).trans (le_of_eq (by decide +kernel))
        · rw [hk] at hmir ⊢
          exact (t54m_key4U H d₀ hn c hc (mirOf c) hmir).trans (le_of_eq (by decide +kernel))
        · rw [hk] at hmir ⊢
          exact (t54m_key8C H d₀ hn h128 c hc (mirOf c) hmir).trans (le_of_eq (by decide +kernel))
        · rw [hk] at hmir ⊢
          exact (t54m_key10C H d₀ hn h128 c hc (mirOf c) hmir).trans (le_of_eq (by decide +kernel))
        · rw [hk] at hmir ⊢
          exact (t54m_key16 H d₀ hn c hc (mirOf c) hmir).trans (le_of_eq (by decide +kernel))
        · rw [hk] at hmir ⊢
          exact (t54m_key15X H d₀ hn c hc (mirOf c) hmir).trans (le_of_eq (by decide +kernel))
        · rw [hk] at hmir ⊢
          exact (t54m_key31X H d₀ hn c hc (mirOf c) hmir).trans (le_of_eq (by decide +kernel))
        · rw [hk] at hmir ⊢
          exact (t54m_key25 H d₀ hn h128 c hc (mirOf c) hmir).trans (le_of_eq (by decide +kernel))
      · rw [v17_ge c (by rw [hcl]; exact hlt), u17_big]
        exact hTab (keyOf c) (mirOf c) hmir hkey

end Erdos64.Planar.Top.T54M

end

#print axioms Erdos64.Planar.Top.T54M.u17_big
#print axioms Erdos64.Planar.Top.T54M.u17_code_cases
#print axioms Erdos64.Planar.Top.T54M.cls_k1
#print axioms Erdos64.Planar.Top.T54M.cls_k2
#print axioms Erdos64.Planar.Top.T54M.cls_other
#print axioms Erdos64.Planar.Top.T54M.t54m_key1R
#print axioms Erdos64.Planar.Top.T54M.table17
