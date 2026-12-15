/-
Erdős Problem 64 for cubic planar graphs: Table 5.4 at length 17 without the pair (27, 27); the named input
`Key27Tab17` (agent T54M, 2026-12-10).
-/
module

public import Erdos64.Planar.Top.T54M17Tab
public import Erdos64.Planar.Top.T54M17KeysB

/-!
# Table 5.4 at length 17 without the pair (27, 27)

* `Key27Tab17 H` (named input): Table 5.4 for key 27 at faces of length 17, `chf ≤ uW 27 = 11/3`. It is the only
  place where Table 5.4 at 17 needs the pair (27, 27) (`t54m_k27` attributes links with the pairs of key 27).
  `key27Tab17_of`: it follows from `TdxPairAt H 17 27 27`.
* `table17B`: `table17` with `t54m_chfB` (the pairs of `cnsSetB`, every key other than 27) and `Key27Tab17`.
-/

@[expose] public section

namespace Erdos64.Planar.Top.T54M

open SimpleGraph Finset HK.S5 HK.S3 Top.Brg L72

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **Named input: Table 5.4 for key 27 at length 17** (`uW 27 = 11/3`), the part of Table 5.4 at 17 that needs the
pair (27, 27). -/
def Key27Tab17 (H : HK.HKData G) : Prop :=
  ∀ d₀ : G.Dart, H.ρ.faceLen (H.ρ.face d₀) = 17 → ∀ c : Cluster H (H.ρ.face d₀), c ∈ PiF H (H.ρ.face d₀) →
    ∀ m : Bool, c.T = Tree.tdxKeyT 27 m → chf H c ≤ uW 27

/-- `Key27Tab17` from the pair `(27, 27)` at 17 (`t54m_k27`). -/
theorem key27Tab17_of (H : HK.HKData G) (h27 : TdxPairAt H 17 27 27) : Key27Tab17 H := by
  intro d₀ hf c hc m hT
  have hS : ∀ p ∈ Tree.cnsSetA, TdxPairAt H (H.ρ.faceLen (H.ρ.face d₀)) p.1 p.2 := by
    intro p hp
    rw [hf]
    by_cases h : p = (27, 27)
    · subst h
      exact h27
    · exact L72.pairsB H 17 p ⟨hp.1, hp.2.1, hp.2.2, h⟩
  exact t54m_k27 H d₀ (by omega) (by omega) hS c hc m hT

/-- **Table 5.4 at length 17** in the class variables `v17`, with `Key27Tab17` in place of the pair `(27, 27)`. -/
theorem table17B (H : HK.HKData G) (hK27 : Key27Tab17 H) (d₀ : G.Dart) (hf : H.ρ.faceLen (H.ρ.face d₀) = 17)
    (c : Cluster H (H.ρ.face d₀)) (hc : c ∈ PiF H (H.ρ.face d₀)) :
    chf H c ≤ u17 (v17 c) := by
  have hn : 11 ≤ H.ρ.faceLen (H.ρ.face d₀) := by omega
  have h128 : H.ρ.faceLen (H.ρ.face d₀) ≤ 128 := by omega
  have hTab : ∀ k m, c.T = Tree.tdxKeyT k m → k ∈ allKeys → chf H c ≤ uW k := by
    intro k m hm hk
    by_cases h27 : k = 27
    · subst h27
      exact hK27 d₀ hf c hc m hm
    · exact t54m_chfB H d₀ hn h128 c hc k m hk h27 hm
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

#print axioms Erdos64.Planar.Top.T54M.key27Tab17_of
#print axioms Erdos64.Planar.Top.T54M.table17B
