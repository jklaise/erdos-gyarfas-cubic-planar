/-
Erdős Problem 64 for cubic planar graphs: the charge bound `tab` with Lemma OT4-C (agent S14, 2026-12-02).
-/
module

public import Erdos64.Planar.Top.S14OT4
public import Erdos64.Planar.Top.S1315Face15

/-!
# The charge bound with Lemma OT4-C

`tab2` is S1315's `tab` with the direct bound `1/3` (Rule 9) in place of `2/3` (Rule 10) on every `5`-row that
passes the OT4 check (`ot4ChkB`, every 5-row of every key except key 26). `chf_le_tab2` is `chf_le_tab` with
`ot4_dir_le` (Lemma OT4-C); it needs the pairs `(k, k')` at the length `n ≥ 10` of `f` for the key `k` of `c`.

At length 15: key 23 has `tab2 = 8/3` (S1315: `tab = 3`), so `chf ≤ 8/3` for key 23 (`s14_key23_15`).
-/

@[expose] public section

namespace Erdos64.Planar.Top.S14

open SimpleGraph Finset Erdos64.Planar HK.S5 HK.S3 HK.S3.Tree Top.Brg Top.S1315

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The direct bound of the path edge `k` of a row of size `s`, with OT4-C. -/
def dirB2 (T : ClusterType) (k s : ℕ) : ℚ := if s = 5 then (if ot4ChkB T k then 1 / 3 else 2 / 3) else 0

/-- `tab` with `dirB2`. -/
def tab2 (T : ClusterType) : ℚ :=
  ((List.range T.path.length).map fun i => 1 / 3 + lnkB T i).sum +
    ((List.range (T.path.length - 1)).map fun k => dirB2 T k (T.rowSizes.getD k 0)).sum

/-- **The charge of a cluster from its type, with Lemma OT4-C.** -/
theorem chf_le_tab2 (H : HK.HKData G) (n : ℕ) (h10 : 10 ≤ n) (S : Set (ℕ × ℕ))
    (hS : ∀ p ∈ S, TdxPairAt H n p.1 p.2) {f : H.ρ.Face} (hL : H.ρ.faceLen f = n)
    (c : Cluster H f) (hc : c ∈ PiF H f) (kc : ℕ) (mc : Bool) (hT : c.T = tdxKeyT kc mc)
    (hcov : ∀ (c' : Cluster H f) (k' : ℕ) (m' : Bool), c'.T = tdxKeyT k' m' → 1 ≤ k' → k' ≤ 36 →
      cnsSort kc k' ∈ S)
    (hown : ∀ i < c.T.path.length, ownAmt H (H.ρ.fdart c.d₀ i) ≤ 1 / 3)
    (hA : ∀ i < c.T.path.length, lnk H (H.ρ.spoke c.d₀ i).symm ≠ 0 →
      H.ρ.face (H.ρ.rot (H.ρ.rot (H.ρ.spoke c.d₀ i).symm)) ∈ c.faceSet)
    (hrow : rowChkP c.T) (hno3 : ∀ k, k + 1 < c.T.path.length → c.T.rowSizes.getD k 0 ≠ 3) :
    chf H c ≤ tab2 c.T := by
  have h1 : ∑ i ∈ range c.T.path.length,
      (ownAmt H (H.ρ.fdart c.d₀ i) + lnk H (H.ρ.spoke c.d₀ i).symm) ≤
      ∑ i ∈ range c.T.path.length, (1 / 3 + lnkB c.T i) := by
    apply Finset.sum_le_sum
    intro i hi
    have hi' := Finset.mem_range.1 hi
    have ho := hown i hi'
    have hl : lnk H (H.ρ.spoke c.d₀ i).symm ≤ lnkB c.T i := by
      unfold lnkB
      split_ifs with hf
      · exact le_of_eq (lnk_zero_of_free H c i hi' (hA i hi') (spokeFreeB_spec hf))
      · exact lnk_le_one H _
    linarith
  have h2 : ∑ i ∈ range (c.T.path.length - 1), dir H (H.ρ.fdart c.d₀ i).symm ≤
      ∑ k ∈ range (c.T.path.length - 1), dirB2 c.T k (c.T.rowSizes.getD k 0) := by
    apply Finset.sum_le_sum
    intro k hk
    have hk' : k + 1 < c.T.path.length := by
      have := Finset.mem_range.1 hk
      omega
    have hlen := nbr_len_row c hrow k hk'
    have hd := dir_le_row H c.d₀ k hlen (hno3 k hk')
    unfold dirB2
    unfold dirB at hd
    by_cases h5 : c.T.rowSizes.getD k 0 = 5
    · rw [if_pos h5]
      rw [if_pos h5] at hd
      by_cases hB : ot4ChkB c.T k = true
      · rw [if_pos hB]
        exact ot4_dir_le H n h10 S hS hL c hc kc mc hT hcov k hk' (hlen.trans h5) hB
      · rw [if_neg hB]
        exact hd
    · rw [if_neg h5]
      rw [if_neg h5] at hd
      exact hd
  have e : tab2 c.T = ∑ i ∈ range c.T.path.length, (1 / 3 + lnkB c.T i) +
      ∑ k ∈ range (c.T.path.length - 1), dirB2 c.T k (c.T.rowSizes.getD k 0) := by
    unfold tab2
    rw [sum_range_list, sum_range_list]
  rw [e]
  unfold chf
  linarith

/-- Key 23 `(6^3 6,5)`: `tab2 = 8/3` (`tab = 3`). -/
theorem tab2_23_le : ∀ m : Bool, tab2 (tdxKeyT 23 m) ≤ 8 / 3 := by
  decide +kernel

/-- **Key 23 at length 15 with OT4-C**: `chf ≤ 8/3` (S1315's table has `3`). -/
theorem s14_key23_15 (H : HK.HKData G) (hP : ∀ p ∈ pairs15Open, TdxPairAt H 15 p.1 p.2) :
    ChfTableAt H 15 [23] (fun _ => 8 / 3) := by
  intro d₀ hf c hc k m hk hT
  have hk23 : k = 23 := List.mem_singleton.1 hk
  subst hk23
  have hS : ∀ p ∈ {p : ℕ × ℕ | p ∈ pairs15}, TdxPairAt H 15 p.1 p.2 :=
    fun p hp => pairs15_ok H hP p hp
  have hL : H.ρ.faceLen (H.ρ.face c.d₀) = 15 := by rw [c.face_d₀]; exact hf
  have hown : ∀ i < c.T.path.length, ownAmt H (H.ρ.fdart c.d₀ i) ≤ 1 / 3 :=
    fun i _ => le_of_eq (own_third15 H c.d₀ hL i)
  have hA : ∀ i < c.T.path.length, lnk H (H.ρ.spoke c.d₀ i).symm ≠ 0 →
      H.ρ.face (H.ρ.rot (H.ρ.rot (H.ρ.spoke c.d₀ i).symm)) ∈ c.faceSet :=
    fun i hi => link_attr H 15 (by norm_num) {p : ℕ × ℕ | p ∈ pairs15} hS hf (hcov15 H hf) c hc i hi
  have hrow : rowChkP c.T := by
    rw [hT]
    exact rowChk15 23 (by decide) m
  have hno3 : ∀ j, j + 1 < c.T.path.length → c.T.rowSizes.getD j 0 ≠ 3 := by
    intro j hj
    rw [← nbr_len_row c hrow j hj]
    exact nbr_ne_three15 H c.d₀ hL j
  have hcov : ∀ (c' : Cluster H (H.ρ.face d₀)) (k' : ℕ) (m' : Bool), c'.T = tdxKeyT k' m' → 1 ≤ k' →
      k' ≤ 36 → cnsSort 23 k' ∈ {p : ℕ × ℕ | p ∈ pairs15} :=
    fun c' k' m' hT' h1 h36 => hcov15 H hf c c' 23 k' m m' hT hT' (by norm_num) (by norm_num) h1 h36
  calc chf H c ≤ tab2 c.T :=
        chf_le_tab2 H 15 (by norm_num) _ hS hf c hc 23 m hT hcov hown hA hrow hno3
    _ = tab2 (tdxKeyT 23 m) := by rw [hT]
    _ ≤ 8 / 3 := tab2_23_le m

end Erdos64.Planar.Top.S14

end

#print axioms Erdos64.Planar.Top.S14.chf_le_tab2
#print axioms Erdos64.Planar.Top.S14.tab2_23_le
#print axioms Erdos64.Planar.Top.S14.s14_key23_15
