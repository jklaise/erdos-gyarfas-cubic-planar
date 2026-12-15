/-
Erdős Problem 64 for cubic planar graphs: faces of length 19 (`BoundMidLowAt H 19`) from the M-row at 19 and the
pair `(27, 27)` at 19 (agent T54M, 2026-12-04).
-/
module

public import Erdos64.Planar.Top.T54M19Row
public import Erdos64.Planar.Top.R10FBound11b
public import Erdos64.Planar.Top.T54MKeyU
public import Erdos64.Planar.Top.T54MV22
public import Erdos64.Planar.Top.T54MK10F
public import Erdos64.Planar.Top.T54MK15
public import Erdos64.Planar.Top.T54MK21
public import Erdos64.Planar.Top.T54MLink
public import Erdos64.Planar.Top.T54MKey2U
public import Erdos64.Planar.Top.T54M19P27

/-!
# Faces of length 19

`boundMidLowAt19`: `BoundMidLowAt H 19` from two named inputs, `MRowAt H 19` (the `=P` M-row at 19) and
`TdxPairAt H 19 27 27` (the pair `(27, 27)` at 19). `boundMidLowAt19_runs` takes `P27Runs19` (exact runs of the two
`(27, 27)` survivor classes at 19, `T54M19P27.lean`) in place of the pair, and `boundMidLowAt19_r3` also takes the
R3 pairs at 19 in place of the M-row (`mrowAt_of_r3`). Everything else is PROVED:

* the other pairs at 19 (`L72.pairsB`), M-2, M-3 and the family (`brg_family`);
* Table 5.4 at 19 in the variables `v19` (`table19`): `uW` (`t54m_table`) and the improved values of the keys
  2 (`S35b` 7/3, `S35a` 8/3: `k2f_chfU`, `k2t_chfU`), 4, 8, 10, 15, 16, 21, 25, 31, 36;
* row (23) (`row23_19`) and the program (`ip19_bound`: one dual and one branch-and-bound tree).
-/

@[expose] public section

namespace Erdos64.Planar.Top.T54M

open SimpleGraph Finset HK.S5 HK.S3 Erdos64.Planar.Top.Brg

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem u19_cases : ∀ k ∈ allKeys, u19 k = uW k ∨ k = 2 ∨ k = 4 ∨ k = 8 ∨ k = 10 ∨ k = 15 ∨ k = 16 ∨
    k = 21 ∨ k = 25 ∨ k = 31 ∨ k = 36 := by
  decide +kernel

theorem v19_facts {H : HK.HKData G} {f : H.ρ.Face} (c : Cluster H f) :
    v19 c ∈ vars19 ∧ c.T.path.length = pv19 (v19 c) ∧ pForm (keyOf c) = (pf19 (v19 c) : ℤ) ∧
      keyM (keyOf c) = m19 (v19 c) := by
  have hpl := pathLen_keyOf c
  unfold v19
  split_ifs with h
  · rw [h.1] at hpl ⊢
    exact ⟨data19_37.2.2.2, hpl.trans data19_37.1.symm, data19_37.2.1.symm, data19_37.2.2.1.symm⟩
  · obtain ⟨h1, h2, h3, h4⟩ := data19_keys (keyOf c) (keyOf_mem_allKeys c)
    exact ⟨h4, hpl.trans h1.symm, h2.symm, h3.symm⟩

/-- **Table 5.4 at length 19** in the variables `v19` (PROVED values). -/
theorem table19 (H : HK.HKData G) (d₀ : G.Dart) (hf : H.ρ.faceLen (H.ρ.face d₀) = 19)
    (hS : ∀ p ∈ Tree.cnsSetA, TdxPairAt H 19 p.1 p.2) (c : Cluster H (H.ρ.face d₀))
    (hc : c ∈ PiF H (H.ρ.face d₀)) : chf H c ≤ u19 (v19 c) := by
  have hn : 11 ≤ H.ρ.faceLen (H.ρ.face d₀) := by omega
  have h128 : H.ρ.faceLen (H.ρ.face d₀) ≤ 128 := by omega
  obtain ⟨-, -, m, hm⟩ := keyOf_spec c
  unfold v19
  split_ifs with h
  · obtain ⟨-, ⟨hT, hX⟩ | ⟨hT, hX⟩⟩ := h
    · have h' := k2f_chfU H 19 hf (by norm_num) c hc hT
      rw [if_pos hX] at h'
      exact h'.trans (le_of_eq (by decide +kernel))
    · have h' := k2t_chfU H 19 hf (by norm_num) c hc hT
      rw [if_pos hX] at h'
      exact h'.trans (le_of_eq (by decide +kernel))
  · rcases u19_cases (keyOf c) (keyOf_mem_allKeys c) with hu | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk
    · rw [hu]
      exact t54m_table H 19 (by norm_num) (by norm_num) hS d₀ hf c hc (keyOf c) m (keyOf_mem_allKeys c) hm
    · -- key 2 without a 9-face at the 3-face end (`S35b`)
      rw [hk] at hm ⊢
      cases m
      · have h' := k2f_chfU H 19 hf (by norm_num) c hc hm
        rw [if_neg (fun hX => h ⟨hk, Or.inl ⟨hm, hX⟩⟩)] at h'
        exact h'.trans (le_of_eq (by decide +kernel))
      · have h' := k2t_chfU H 19 hf (by norm_num) c hc hm
        rw [if_neg (fun hX => h ⟨hk, Or.inr ⟨hm, hX⟩⟩)] at h'
        exact h'.trans (le_of_eq (by decide +kernel))
    · rw [hk] at hm ⊢
      exact (t54m_key4U H d₀ hn c hc m hm).trans (le_of_eq (by decide +kernel))
    · rw [hk] at hm ⊢
      exact (t54m_key8X H d₀ hn c hc m hm).trans (le_of_eq (by decide +kernel))
    · rw [hk] at hm ⊢
      exact (t54m_key10 H d₀ hn c hc m hm).trans (le_of_eq (by decide +kernel))
    · rw [hk] at hm ⊢
      exact (t54m_key15X H d₀ hn c hc m hm).trans (le_of_eq (by decide +kernel))
    · rw [hk] at hm ⊢
      exact (t54m_key16 H d₀ hn c hc m hm).trans (le_of_eq (by decide +kernel))
    · rw [hk] at hm ⊢
      exact (t54m_key21 H d₀ hn c hc m hm).trans (le_of_eq (by decide +kernel))
    · rw [hk] at hm ⊢
      exact (t54m_key25 H d₀ hn h128 c hc m hm).trans (le_of_eq (by decide +kernel))
    · rw [hk] at hm ⊢
      exact (t54m_key31X H d₀ hn c hc m hm).trans (le_of_eq (by decide +kernel))
    · rw [hk] at hm ⊢
      exact (t54m_key36 H d₀ hn h128 c hc m hm).trans (le_of_eq (by decide +kernel))

/-- **Faces of length 19** (the size-19 part of `BoundMidLow`) from the M-row at 19 and the pair `(27, 27)` at 19. -/
theorem boundMidLowAt19 (H : HK.HKData G) (hM : MRowAt H 19) (h27 : TdxPairAt H 19 27 27) :
    BoundMidLowAt H 19 := by
  intro d₀ hf
  have hpairs : ∀ p ∈ Tree.cnsSetA, TdxPairAt H 19 p.1 p.2 := by
    intro p hp
    by_cases h : p = (27, 27)
    · subst h
      exact h27
    · exact L72.pairsB H 19 p ⟨hp.1, hp.2.1, hp.2.2, h⟩
  obtain ⟨R, hR, hdisj, hcover, hvs⟩ := brg_family H 19 (by norm_num) (m2_chainPosAt H 19 (by norm_num))
    (m3_vsAt H 19 (by norm_num)) Tree.cnsSetA hpairs d₀ hf (fun R _ => Tree.cns_uncov_A R)
  have hbook := chStar_le_clusters H d₀ (by omega) R hdisj hcover hvs
  have hv : ∀ c ∈ R, v19 c ∈ vars19 := fun c _ => (v19_facts c).1
  have hpv : ∀ c ∈ R, c.T.path.length = pv19 (v19 c) := fun c _ => (v19_facts c).2.1
  have hu : ∀ c ∈ R, chf H c ≤ u19 (v19 c) := fun c hc => table19 H d₀ hf hpairs c (hR c hc)
  have hcap : capR19.Holds R v19 := by
    have h := capRow_holds H d₀ (by omega) R hdisj v19 pv19 hpv
    rw [hf] at h
    exact h
  have hB : 2 ≤ ∑ c ∈ R, pf19 (v19 c) → mrowR19.Holds R v19 := by
    intro h2
    have hPZ : ∑ c ∈ R, pForm (keyOf c) = ((∑ c ∈ R, pf19 (v19 c) : ℕ) : ℤ) := by
      push_cast
      exact Finset.sum_congr rfl (fun c _ => (v19_facts c).2.2.1)
    have h2' : 2 ≤ ∑ c ∈ R, pForm (keyOf c) := by
      rw [hPZ]
      exact_mod_cast h2
    have hm := hM d₀ hf R hR hdisj h2'
    have hMQ : ∑ c ∈ R, (keyM (keyOf c) : ℚ) = ∑ c ∈ R, ((m19 (v19 c) : ℕ) : ℚ) :=
      Finset.sum_congr rfl (fun c _ => by rw [(v19_facts c).2.2.2])
    show ∑ c ∈ R, ((m19 (v19 c) : ℕ) : ℚ) ≤ ((12 : ℕ) : ℚ)
    have ha := alpha19_rhs
    rw [← hMQ]
    push_cast
    linarith
  have hip := ip19_bound R v19 hv hcap hB (row23_19 H d₀ hf R hR hdisj)
  -- the arithmetic
  have hchf : ∑ c ∈ R, chf H c ≤ ∑ c ∈ R, u19 (v19 c) := Finset.sum_le_sum hu
  have hP : ∑ c ∈ R, (c.T.path.length : ℚ) = ∑ c ∈ R, ((pv19 (v19 c) : ℕ) : ℚ) :=
    Finset.sum_congr rfl (fun c hc => by rw [hpv c hc])
  have hg : ∑ c ∈ R, g19 (v19 c) =
      ∑ c ∈ R, u19 (v19 c) - (∑ c ∈ R, ((pv19 (v19 c) : ℕ) : ℚ)) / 3 := by
    unfold g19
    rw [Finset.sum_sub_distrib, Finset.sum_div]
  rw [hf] at hbook
  rw [hP] at hbook
  push_cast at hbook
  linarith

/-- **Faces of length 19** from the M-row at 19 and the survivor runs of `(27, 27)` at 19 (`P27Runs19`). -/
theorem boundMidLowAt19_runs (H : HK.HKData G) (hM : MRowAt H 19) (h27 : P27Runs19) : BoundMidLowAt H 19 :=
  boundMidLowAt19 H hM (pair2727_19 H h27)

/-- **Faces of length 19 from the R3 pairs at 19** (`mrowAt_of_r3`) and the survivor runs of `(27, 27)` at 19. -/
theorem boundMidLowAt19_r3 (H : HK.HKData G)
    (hR3 : ∀ k1 k2, keyIsP k1 = true → keyIsP k2 = true → k1 ≤ k2 → R3PairAt H 19 k1 k2) (h27 : P27Runs19) :
    BoundMidLowAt H 19 :=
  boundMidLowAt19_runs H (mrowAt_of_r3 H 19 (by norm_num) (by norm_num) hR3) h27

end Erdos64.Planar.Top.T54M

end

#print axioms Erdos64.Planar.Top.T54M.u19_cases
#print axioms Erdos64.Planar.Top.T54M.v19_facts
#print axioms Erdos64.Planar.Top.T54M.table19
#print axioms Erdos64.Planar.Top.T54M.boundMidLowAt19
#print axioms Erdos64.Planar.Top.T54M.boundMidLowAt19_runs
#print axioms Erdos64.Planar.Top.T54M.boundMidLowAt19_r3
