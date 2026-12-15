/-
Erdős Problem 64 for cubic planar graphs: faces of length 18 (`BoundMidLowAt H 18`) from the =F M-row (18) with the
six-step term at 18 (agent T54M, 2026-12-04).
-/
module

public import Erdos64.Planar.Top.T54M18R9
public import Erdos64.Planar.Top.T54M18IP
public import Erdos64.Planar.Top.T54M18K
public import Erdos64.Planar.Top.T54M18P27R
public import Erdos64.Planar.Top.T54M19Bound

/-!
# Faces of length 18

`boundMidLowAt18`: `BoundMidLowAt H 18` from ONE named input, `MRowFAt H 18`: [HK] Cor 4.5(1) at 18 in the form of
C1718 section 10 and MROW2 section 1.4 (a path-disjoint family of `Π_f` with at least two `=F` members has
`∑ MF + 6 min(σ, 2) ≤ α(18) - 18 - 1 = 13`, `σ` = the number of six-type members, keys 22, 23, 36). Its proof needs N1
(3.4(2) at 18), N2 (3.4(4) at 18), N3 and R2 (`exists_isCyc_blocks`, PROVED). Everything else is PROVED:

* the pairs at 18: `L72.pairsB` and `(27, 27)` (`pair2727_18`, exact survivor runs); M-2, M-3, the family;
* Table 5.4 at 18 in the variables `v18` (`table18`): `uW` and the improved values; key 1 with no 9-face at an end
  `7/5` (`t54m_key1N`), key 8 with no 9-face at an end `4` (`t54m_key8N`), key 1 / key 8 with a 9-face at an end `3/2`
  / `13/3`, key 2 `S35a` / `S35b` `8/3` / `7/3`;
* the row R9c' (`r9_holds18`: one 9-face next to `f`, its edge has two ends) and the program (`ip18_bound`).
-/

@[expose] public section

namespace Erdos64.Planar.Top.T54M

open SimpleGraph Finset HK.S5 HK.S3 Erdos64.Planar.Top.Brg

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

open scoped Classical in
/-- The variable of a cluster at length 18: `37` for key 1 with a 9-face at an end, `38` for `S35a`, `39` for key 8
with a 9-face at an end, else the key. -/
noncomputable def v18 {H : HK.HKData G} {f : H.ρ.Face} (c : Cluster H f) : ℕ :=
  if keyOf c = 1 ∧ Flank9 c then 37 else if S35a c then 38 else if keyOf c = 8 ∧ Flank9 c then 39 else keyOf c

/-- **Named input: the =F M-row (18) with the six-step term** ([HK] Cor 4.5(1), C1718 section 10, MROW2 1.4): a
path-disjoint family of `Π_f` with at least two `=F` members has `∑ MF + 6 min(σ, 2) ≤ α(n) - n - 1`. -/
def MRowFAt (H : HK.HKData G) (n : ℕ) : Prop :=
  ∀ d₀ : G.Dart, H.ρ.faceLen (H.ρ.face d₀) = n → ∀ R : Finset (Cluster H (H.ρ.face d₀)),
    (∀ c ∈ R, c ∈ PiF H (H.ρ.face d₀)) →
    (∀ c ∈ R, ∀ c' ∈ R, c ≠ c' → ∀ x ∈ c.pathVerts, x ∉ c'.pathVerts) →
    2 ≤ ∑ c ∈ R, keyFN (keyOf c) →
    ∑ c ∈ R, (keyMF (keyOf c) : ℚ) + 6 * min (∑ c ∈ R, (keySix (keyOf c) : ℚ)) 2 ≤
      (HK.S4.alpha n : ℚ) - n - 1

theorem s35a_flank9 {H : HK.HKData G} {f : H.ρ.Face} (c : Cluster H f) (h : S35a c) : Flank9 c := by
  obtain ⟨-, ⟨-, h⟩ | ⟨hT, h⟩⟩ := h
  · exact Or.inl h
  · right
    rw [(S12.rows_k2t c hT).1]
    exact h

theorem v18_cls {H : HK.HKData G} {f : H.ρ.Face} (c : Cluster H f) (h : v18 c = 37 ∨ v18 c = 38 ∨ v18 c = 39) :
    Flank9 c := by
  unfold v18 at h
  split_ifs at h with h1 h2 h3
  · exact h1.2
  · exact s35a_flank9 c h2
  · exact h3.2
  · have := (keyOf_spec c).2.1
    omega

theorem v18_facts {H : HK.HKData G} {f : H.ρ.Face} (c : Cluster H f) :
    v18 c ∈ vars18 ∧ c.T.path.length = pv18 (v18 c) ∧ fn18 (v18 c) = keyFN (keyOf c) ∧
      mf18 (v18 c) = keyMF (keyOf c) ∧ sg18 (v18 c) = keySix (keyOf c) := by
  have hpl := pathLen_keyOf c
  obtain ⟨d1, d2, d3, d4, d5, e1, e2, e3, e4, e5, f1, f2, f3, f4, f5⟩ := data18_cls
  unfold v18
  split_ifs with h1 h2 h3
  · rw [h1.1] at hpl ⊢
    exact ⟨d5, hpl.trans d1.symm, d2, d3, d4⟩
  · rw [h2.1] at hpl ⊢
    exact ⟨e5, hpl.trans e1.symm, e2, e3, e4⟩
  · rw [h3.1] at hpl ⊢
    exact ⟨f5, hpl.trans f1.symm, f2, f3, f4⟩
  · obtain ⟨g1, g2, g3, g4, g5⟩ := data18_keys (keyOf c) (keyOf_mem_allKeys c)
    exact ⟨g5, hpl.trans g1.symm, g2, g3, g4⟩

theorem u18_cases : ∀ k ∈ allKeys, u18 k = uW k ∨ k = 1 ∨ k = 2 ∨ k = 4 ∨ k = 8 ∨ k = 10 ∨ k = 15 ∨ k = 16 ∨
    k = 21 ∨ k = 25 ∨ k = 31 ∨ k = 36 := by
  decide +kernel

/-- **Table 5.4 at length 18** in the variables `v18` (PROVED values). -/
theorem table18 (H : HK.HKData G) (d₀ : G.Dart) (hf : H.ρ.faceLen (H.ρ.face d₀) = 18)
    (hS : ∀ p ∈ Tree.cnsSetA, TdxPairAt H 18 p.1 p.2) (c : Cluster H (H.ρ.face d₀))
    (hc : c ∈ PiF H (H.ρ.face d₀)) : chf H c ≤ u18 (v18 c) := by
  have hn : 11 ≤ H.ρ.faceLen (H.ρ.face d₀) := by omega
  have h128 : H.ρ.faceLen (H.ρ.face d₀) ≤ 128 := by omega
  have hTab : ∀ k m, c.T = Tree.tdxKeyT k m → k ∈ allKeys → chf H c ≤ uW k := fun k m hm hk =>
    t54m_table H 18 (by norm_num) (by norm_num) hS d₀ hf c hc k m hk hm
  obtain ⟨-, -, m, hm⟩ := keyOf_spec c
  unfold v18
  split_ifs with h1 h2 h3
  · -- key 1 with a 9-face at an end: `uW 1 = 3/2`
    rw [h1.1] at hm
    exact (hTab 1 m hm (by decide)).trans (le_of_eq (by decide +kernel))
  · -- `S35a`: `8/3`
    obtain ⟨-, ⟨hT, hX⟩ | ⟨hT, hX⟩⟩ := h2
    · have h' := k2f_chfU H 18 hf (by norm_num) c hc hT
      rw [if_pos hX] at h'
      exact h'.trans (le_of_eq (by decide +kernel))
    · have h' := k2t_chfU H 18 hf (by norm_num) c hc hT
      rw [if_pos hX] at h'
      exact h'.trans (le_of_eq (by decide +kernel))
  · -- key 8 with a 9-face at an end: `13/3`
    rw [h3.1] at hm
    exact (t54m_key8X H d₀ hn c hc m hm).trans (le_of_eq (by decide +kernel))
  · rcases u18_cases (keyOf c) (keyOf_mem_allKeys c) with hu | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk
    · rw [hu]
      exact hTab (keyOf c) m hm (keyOf_mem_allKeys c)
    · -- key 1 with no 9-face at an end: `7/5`
      have h9 : ¬ Flank9 c := fun h9 => h1 ⟨hk, h9⟩
      rw [hk] at hm ⊢
      exact (t54m_key1N H d₀ hn c hc m hm (fun e => h9 (Or.inl e)) (fun e => h9 (Or.inr e))).trans
        (le_of_eq (by decide +kernel))
    · -- key 2 without a 9-face at the 3-face end (`S35b`): `7/3`
      rw [hk] at hm ⊢
      cases m
      · have h' := k2f_chfU H 18 hf (by norm_num) c hc hm
        rw [if_neg (fun hX => h2 ⟨hk, Or.inl ⟨hm, hX⟩⟩)] at h'
        exact h'.trans (le_of_eq (by decide +kernel))
      · have h' := k2t_chfU H 18 hf (by norm_num) c hc hm
        rw [if_neg (fun hX => h2 ⟨hk, Or.inr ⟨hm, hX⟩⟩)] at h'
        exact h'.trans (le_of_eq (by decide +kernel))
    · rw [hk] at hm ⊢
      exact (t54m_key4U H d₀ hn c hc m hm).trans (le_of_eq (by decide +kernel))
    · -- key 8 with no 9-face at an end: `4`
      have h9 : ¬ Flank9 c := fun h9 => h3 ⟨hk, h9⟩
      rw [hk] at hm ⊢
      exact (t54m_key8N H d₀ hn c hc m hm (fun e => h9 (Or.inl e)) (fun e => h9 (Or.inr e))).trans
        (le_of_eq (by decide +kernel))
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

open scoped Classical in
/-- **Row R9c' at length 18** (`r9R18`) for a variable map whose classes `37, 38, 39` have a 9-face at an end. -/
theorem r9_holds18 (H : HK.HKData G) (d₀ : G.Dart) (hf : H.ρ.faceLen (H.ρ.face d₀) = 18)
    (R : Finset (Cluster H (H.ρ.face d₀)))
    (hdisj : ∀ c ∈ R, ∀ c' ∈ R, c ≠ c' → ∀ x ∈ c.pathVerts, x ∉ c'.pathVerts)
    (v : Cluster H (H.ρ.face d₀) → ℕ) (hv : ∀ c ∈ R, (v c = 37 ∨ v c = 38 ∨ v c = 39) → Flank9 c) :
    r9R18.Holds R v := by
  have hc := flank9_card18 H d₀ hf R hdisj
  have h : (R.filter fun c => v c = 37 ∨ v c = 38 ∨ v c = 39).card ≤ 2 :=
    le_trans (Finset.card_le_card fun c hc' => by
      rw [Finset.mem_filter] at hc' ⊢
      exact ⟨hc'.1, hv c hc'.1 hc'.2⟩) hc
  rw [Finset.card_filter] at h
  show ∑ c ∈ R, (((if v c = 37 ∨ v c = 38 ∨ v c = 39 then 1 else 0 : ℕ)) : ℚ) ≤ ((2 : ℕ) : ℚ)
  exact_mod_cast h

/-- **Faces of length 18** (the size-18 part of `BoundMidLow`) from the =F M-row (18) at 18. -/
theorem boundMidLowAt18 (H : HK.HKData G) (hMF : MRowFAt H 18) : BoundMidLowAt H 18 := by
  intro d₀ hf
  have hpairs : ∀ p ∈ Tree.cnsSetA, TdxPairAt H 18 p.1 p.2 := by
    intro p hp
    by_cases h : p = (27, 27)
    · subst h
      exact pair2727_18 H
    · exact L72.pairsB H 18 p ⟨hp.1, hp.2.1, hp.2.2, h⟩
  obtain ⟨R, hR, hdisj, hcover, hvs⟩ := brg_family H 18 (by norm_num) (m2_chainPosAt H 18 (by norm_num))
    (m3_vsAt H 18 (by norm_num)) Tree.cnsSetA hpairs d₀ hf (fun R _ => Tree.cns_uncov_A R)
  have hbook := chStar_le_clusters H d₀ (by omega) R hdisj hcover hvs
  have hv : ∀ c ∈ R, v18 c ∈ vars18 := fun c _ => (v18_facts c).1
  have hpv : ∀ c ∈ R, c.T.path.length = pv18 (v18 c) := fun c _ => (v18_facts c).2.1
  have hu : ∀ c ∈ R, chf H c ≤ u18 (v18 c) := fun c hc => table18 H d₀ hf hpairs c (hR c hc)
  have hcap : capR18.Holds R v18 := by
    have h := capRow_holds H d₀ (by omega) R hdisj v18 pv18 hpv
    rw [hf] at h
    exact h
  have hM : 2 ≤ ∑ c ∈ R, fn18 (v18 c) → mAR18.Holds R v18 ∨ mBR18.Holds R v18 := by
    intro h2
    have hFN : ∑ c ∈ R, keyFN (keyOf c) = ∑ c ∈ R, fn18 (v18 c) :=
      Finset.sum_congr rfl (fun c _ => (v18_facts c).2.2.1.symm)
    have hm := hMF d₀ hf R hR hdisj (by rw [hFN]; exact h2)
    have ha := alpha18_rhs
    have hMQ : ∑ c ∈ R, (keyMF (keyOf c) : ℚ) = ∑ c ∈ R, ((mf18 (v18 c) : ℕ) : ℚ) :=
      Finset.sum_congr rfl (fun c _ => by rw [(v18_facts c).2.2.2.1])
    have hSQ : ∑ c ∈ R, (keySix (keyOf c) : ℚ) = ∑ c ∈ R, ((sg18 (v18 c) : ℕ) : ℚ) :=
      Finset.sum_congr rfl (fun c _ => by rw [(v18_facts c).2.2.2.2])
    rw [hMQ, hSQ] at hm
    have hm' : ∑ c ∈ R, ((mf18 (v18 c) : ℕ) : ℚ) + 6 * min (∑ c ∈ R, ((sg18 (v18 c) : ℕ) : ℚ)) 2 ≤ 13 := by
      have : ((18 : ℕ) : ℚ) = 18 := by norm_num
      linarith
    by_cases hs : ∑ c ∈ R, ((sg18 (v18 c) : ℕ) : ℚ) ≤ 2
    · left
      rw [min_eq_left hs] at hm'
      show ∑ c ∈ R, ((mf18 (v18 c) + 6 * sg18 (v18 c) : ℕ) : ℚ) ≤ ((13 : ℕ) : ℚ)
      push_cast
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      linarith
    · right
      rw [min_eq_right (le_of_lt (not_le.1 hs))] at hm'
      show ∑ c ∈ R, ((mf18 (v18 c) : ℕ) : ℚ) ≤ ((1 : ℕ) : ℚ)
      push_cast
      linarith
  have h9 := r9_holds18 H d₀ hf R hdisj v18 (fun c _ h => v18_cls c h)
  have hip := ip18_bound R v18 hv hcap hM h9
  -- the arithmetic
  have hchf : ∑ c ∈ R, chf H c ≤ ∑ c ∈ R, u18 (v18 c) := Finset.sum_le_sum hu
  have hP : ∑ c ∈ R, (c.T.path.length : ℚ) = ∑ c ∈ R, ((pv18 (v18 c) : ℕ) : ℚ) :=
    Finset.sum_congr rfl (fun c hc => by rw [hpv c hc])
  have hg : ∑ c ∈ R, g18 (v18 c) =
      ∑ c ∈ R, u18 (v18 c) - (∑ c ∈ R, ((pv18 (v18 c) : ℕ) : ℚ)) / 3 := by
    unfold g18
    rw [Finset.sum_sub_distrib, Finset.sum_div]
  rw [hf] at hbook
  rw [hP] at hbook
  push_cast at hbook
  linarith

end Erdos64.Planar.Top.T54M

end

#print axioms Erdos64.Planar.Top.T54M.s35a_flank9
#print axioms Erdos64.Planar.Top.T54M.v18_cls
#print axioms Erdos64.Planar.Top.T54M.v18_facts
#print axioms Erdos64.Planar.Top.T54M.u18_cases
#print axioms Erdos64.Planar.Top.T54M.table18
#print axioms Erdos64.Planar.Top.T54M.r9_holds18
#print axioms Erdos64.Planar.Top.T54M.boundMidLowAt18
