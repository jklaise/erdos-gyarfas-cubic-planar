/-
Erdős Problem 64 for cubic planar graphs: LcSound, part 2a (agent R3P, 2026-12-11): the base state of `lmPrep` is
sound. The list state after the forced merges and the status fold satisfies the list invariant `LSInv`, and its
packing `toPS` satisfies the class invariant `SInv` of part 1.
-/
module

public import Erdos64.Planar.L9.LcInv
public import Erdos64.Planar.L9.LcCode
public import Erdos64.Planar.L9.LmWB

/-!
# The base state

* `LSInv Rl st`: flat representatives below `nl` with one image per class, mask bits name faces with a member,
  f-fields name f-label members, field values fit the packed widths.
* `initLS_inv`, `lmMerge_inv`, `mergeAll_inv`: the initial state and the forced merges keep it.
* `foldl_st_same`: the status fold changes only the relations.
* `toPS_sinv`: the packed state satisfies `SInv`; `base_sinv`: so does the root state of `lmPrep`.
-/

@[expose] public section

namespace Erdos64.Planar.L9

open SimpleGraph Erdos64.Planar

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-! ### List helpers -/

theorem getD_range' {n x : ℕ} (h : x < n) : (List.range n).getD x 0 = x := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_range h]
  rfl

theorem getD_map_lt {l : List ℕ} {f : ℕ → ℕ} {x : ℕ} (h : x < l.length) :
    (l.map f).getD x 0 = f (l.getD x 0) := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h]
  rfl

theorem getD_set_eq {l : List ℕ} {i v : ℕ} (h : i < l.length) : (l.set i v).getD i 0 = v := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_set_self h]
  rfl

theorem getD_set_ne' {l : List ℕ} {i j v : ℕ} (h : i ≠ j) : (l.set i v).getD j 0 = l.getD j 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_set_ne h]

theorem getD_ge {l : List ℕ} {x : ℕ} (h : l.length ≤ x) : l.getD x 0 = 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]
  rfl

theorem gR_eq {st : LS} {x : ℕ} (h : x < st.rep.length) : gR st x = st.rep.getD x 0 := by
  unfold gR
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  rfl

/-! ### Masks -/

theorem testBit_one_shl (i j : ℕ) : (1 <<< i).testBit j = decide (i = j) := by
  rw [Nat.one_shiftLeft, Nat.testBit_two_pow]

theorem mask_fold_bit (c : ℕ → Bool) :
    ∀ (l : List ℕ) (acc j : ℕ), (l.foldl (fun acc i => if c i then acc ||| (1 <<< i) else acc) acc).testBit j = true →
      acc.testBit j = true ∨ (j ∈ l ∧ c j = true)
  | [], acc, j, h => Or.inl h
  | i :: l, acc, j, h => by
    rw [List.foldl_cons] at h
    rcases mask_fold_bit c l _ j h with h1 | ⟨h1, h2⟩
    · by_cases hc : c i = true
      · rw [if_pos hc, Nat.testBit_or, testBit_one_shl, Bool.or_eq_true] at h1
        rcases h1 with h1 | h1
        · exact Or.inl h1
        · have hij : i = j := of_decide_eq_true h1
          subst hij
          exact Or.inr ⟨List.mem_cons_self, hc⟩
      · rw [if_neg hc] at h1
        exact Or.inl h1
    · exact Or.inr ⟨List.mem_cons_of_mem i h1, h2⟩

theorem mask_fold_lt (c : ℕ → Bool) :
    ∀ (l : List ℕ) (acc : ℕ), acc < 2 ^ 16 → (∀ i ∈ l, i < 16) →
      l.foldl (fun acc i => if c i then acc ||| (1 <<< i) else acc) acc < 2 ^ 16
  | [], acc, h, _ => h
  | i :: l, acc, h, hl => by
    rw [List.foldl_cons]
    apply mask_fold_lt c l
    · split_ifs
      · apply Nat.or_lt_two_pow h
        rw [Nat.one_shiftLeft]
        exact Nat.pow_lt_pow_right (by norm_num) (hl i List.mem_cons_self)
      · exact h
    · intro j hj
      exact hl j (List.mem_cons_of_mem i hj)

theorem labMask_lt {m : LModel} (hnf : m.faces.length ≤ 16) (x : ℕ) : labMask m x < 2 ^ 16 := by
  unfold labMask
  apply mask_fold_lt _ _ 0 (by norm_num)
  intro i hi
  have := List.mem_range.1 hi
  omega

theorem labMask_bit {m : LModel} {x i : ℕ} (h : (labMask m x).testBit i = true) :
    i < m.faces.length ∧ x ∈ m.faces.getD i [] := by
  unfold labMask at h
  rcases mask_fold_bit _ _ 0 i h with h1 | ⟨h1, h2⟩
  · simp at h1
  · refine ⟨List.mem_range.1 h1, ?_⟩
    have h2' : (faceAt m i).contains x = true := h2
    rw [List.contains_iff_mem] at h2'
    exact h2'

/-! ### The list invariant -/

/-- **The list invariant** of a base state. -/
structure LSInv {H : HK.HKData G} {m : LModel} (Rl : LmReal H m) (st : LS) : Prop where
  nl : m.nl < 128
  len : st.rep.length = m.nl
  fmlen : st.fm.length = m.nl
  fllen : st.fl.length = m.nl
  rep_lt : ∀ x < m.nl, st.rep.getD x 0 < m.nl
  rep_idem : ∀ x < m.nl, st.rep.getD (st.rep.getD x 0) 0 = st.rep.getD x 0
  cls : ∀ x < m.nl, Rl.psi (st.rep.getD x 0) = Rl.psi x
  mskB : ∀ r, st.fm.getD r 0 < 2 ^ 16
  flB : ∀ r, st.fl.getD r 0 < 2 ^ 7
  msk : ∀ x < m.nl, ∀ i, (st.fm.getD (st.rep.getD x 0) 0).testBit i = true →
    ∃ y < m.nl, st.rep.getD y 0 = st.rep.getD x 0 ∧ i < m.faces.length ∧ y ∈ m.faces.getD i []
  fl : ∀ x < m.nl, st.fl.getD (st.rep.getD x 0) 0 ≠ 0 →
    ∃ y < m.nl, st.rep.getD y 0 = st.rep.getD x 0 ∧ st.fl.getD (st.rep.getD x 0) 0 = y + 1 ∧ ∃ p, (y, p) ∈ m.fpos

variable {H : HK.HKData G} {m : LModel} (Rl : LmReal H m)

theorem lmWX_parts {m : LModel} (h : lmWX m = true) : m.faces.length ≤ 16 ∧ m.nl < 128 := by
  unfold lmWX at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1, h.1.2⟩

/-- **The initial state.** -/
theorem initLS_inv (hwx : lmWX m = true) : LSInv Rl (initLS m) := by
  obtain ⟨hnf, hnl⟩ := lmWX_parts hwx
  have hrep : ∀ x < m.nl, (initLS m).rep.getD x 0 = x := fun x hx => getD_range' hx
  have hfm : ∀ r, (initLS m).fm.getD r 0 = if r < m.nl then labMask m r else 0 := by
    intro r
    show ((List.range m.nl).map (labMask m)).getD r 0 = _
    by_cases hr : r < m.nl
    · rw [if_pos hr, getD_map_lt (by simpa using hr), getD_range' hr]
    · rw [if_neg hr]
      exact getD_ge (by simp only [List.length_map, List.length_range]; omega)
  have hfl : ∀ r, (initLS m).fl.getD r 0 = if r < m.nl then (if isFLab m r then r + 1 else 0) else 0 := by
    intro r
    show ((List.range m.nl).map (fun x => if isFLab m x then x + 1 else 0)).getD r 0 = _
    by_cases hr : r < m.nl
    · rw [if_pos hr, getD_map_lt (by simpa using hr), getD_range' hr]
    · rw [if_neg hr]
      exact getD_ge (by simp only [List.length_map, List.length_range]; omega)
  refine ⟨hnl, by simp [initLS], by simp [initLS], by simp [initLS], fun x hx => by rw [hrep x hx]; exact hx,
    fun x hx => by rw [hrep x hx, hrep x hx], fun x hx => by rw [hrep x hx], ?_, ?_, ?_, ?_⟩
  · intro r
    rw [hfm r]
    split_ifs
    · exact labMask_lt hnf r
    · norm_num
  · intro r
    have h128 : (2 : ℕ) ^ 7 = 128 := by norm_num
    rw [hfl r, h128]
    split_ifs with h1
    · omega
    · omega
    · omega
  · intro x hx i hbit
    rw [hrep x hx, hfm x, if_pos hx] at hbit
    obtain ⟨hi, hmem⟩ := labMask_bit hbit
    exact ⟨x, hx, rfl, hi, hmem⟩
  · intro x hx hne
    rw [hrep x hx, hfl x, if_pos hx] at hne ⊢
    split_ifs at hne ⊢ with hf
    · refine ⟨x, hx, hrep x hx, rfl, ?_⟩
      unfold isFLab at hf
      obtain ⟨p, hp, hpx⟩ := List.any_eq_true.1 hf
      rw [beq_iff_eq] at hpx
      exact ⟨p.2, by rw [← hpx]; exact hp⟩
    · exact absurd rfl hne

set_option maxHeartbeats 2000000 in
/-- **The cases of a successful merge** (the second case: the classes of `a` and `b` are identified). -/
theorem lmMerge_cases {st st' : LS} {a b : ℕ} (h : lmMerge m st a b = some st') :
    st' = st ∨ (st'.rep = st.rep.map (fun r => if r == gR st b then gR st a else r) ∧
      st'.fm = st.fm.set (gR st a) (st.fm.getD (gR st a) 0 ||| st.fm.getD (gR st b) 0) ∧
      (∃ v, st'.fl = st.fl.set (gR st a) v ∧ (v = st.fl.getD (gR st a) 0 ∨ v = st.fl.getD (gR st b) 0)) ∧
      st'.rel = st.rel) := by
  unfold lmMerge at h
  dsimp only at h
  repeat' (split at h)
  all_goals first
    | (cases h; exact Or.inl rfl)
    | (cases h; exact Or.inr ⟨rfl, rfl, ⟨_, rfl, Or.inl rfl⟩, rfl⟩)
    | (cases h; exact Or.inr ⟨rfl, rfl, ⟨_, rfl, Or.inr rfl⟩, rfl⟩)
    | cases h

/-- **A merge of two labels with one image keeps the list invariant.** -/
theorem lmMerge_inv {st st' : LS} (h : LSInv Rl st) {a b : ℕ} (ha : a < m.nl) (hb : b < m.nl)
    (hpsi : Rl.psi a = Rl.psi b) (hm : lmMerge m st a b = some st') : LSInv Rl st' := by
  rcases lmMerge_cases hm with rfl | ⟨hrep, hfm, ⟨v, hfl, hv⟩, -⟩
  · exact h
  have hla : a < st.rep.length := by rw [h.len]; exact ha
  have hlb : b < st.rep.length := by rw [h.len]; exact hb
  rw [gR_eq hla, gR_eq hlb] at hrep hfm hv
  rw [gR_eq hla] at hfl
  set ra := st.rep.getD a 0 with hra_def
  set rb := st.rep.getD b 0 with hrb_def
  have hra : ra < m.nl := h.rep_lt a ha
  have hrb : rb < m.nl := h.rep_lt b hb
  have hraa : st.rep.getD ra 0 = ra := h.rep_idem a ha
  have hrbb : st.rep.getD rb 0 = rb := h.rep_idem b hb
  -- the new representative
  have hnew : ∀ x < m.nl, st'.rep.getD x 0 = if st.rep.getD x 0 = rb then ra else st.rep.getD x 0 := by
    intro x hx
    rw [hrep, getD_map_lt (by rw [h.len]; exact hx)]
    simp only [beq_iff_eq]
  have hpra : Rl.psi ra = Rl.psi rb := (h.cls a ha).trans (hpsi.trans (h.cls b hb).symm)
  have hnew_lt : ∀ x < m.nl, st'.rep.getD x 0 < m.nl := by
    intro x hx
    rw [hnew x hx]
    split_ifs
    · exact hra
    · exact h.rep_lt x hx
  -- the new masks and f-fields
  have hfm' : ∀ r, st'.fm.getD r 0 = if r = ra then st.fm.getD ra 0 ||| st.fm.getD rb 0 else st.fm.getD r 0 := by
    intro r
    rw [hfm]
    split_ifs with hr
    · rw [hr]
      exact getD_set_eq (by rw [h.fmlen]; exact hra)
    · exact getD_set_ne' (Ne.symm hr)
  have hfl' : ∀ r, st'.fl.getD r 0 = if r = ra then v else st.fl.getD r 0 := by
    intro r
    rw [hfl]
    split_ifs with hr
    · rw [hr]
      exact getD_set_eq (by rw [h.fllen]; exact hra)
    · exact getD_set_ne' (Ne.symm hr)
  -- members keep or join the class `ra`
  have hjoin : ∀ y < m.nl, (st.rep.getD y 0 = ra ∨ st.rep.getD y 0 = rb) → st'.rep.getD y 0 = ra := by
    intro y hy hc
    rw [hnew y hy]
    rcases hc with hc | hc
    · split_ifs with h1
      · rfl
      · exact hc
    · rw [if_pos hc]
  have hkeep : ∀ y < m.nl, st.rep.getD y 0 ≠ rb → st'.rep.getD y 0 = st.rep.getD y 0 := by
    intro y hy hc
    rw [hnew y hy, if_neg hc]
  refine ⟨h.nl, ?_, ?_, ?_, hnew_lt, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hrep, List.length_map, h.len]
  · rw [hfm, List.length_set, h.fmlen]
  · rw [hfl, List.length_set, h.fllen]
  · -- idempotent
    intro x hx
    rw [hnew x hx]
    split_ifs with h1
    · rw [hnew ra hra, hraa]
      split_ifs <;> rfl
    · rw [hnew _ (h.rep_lt x hx), h.rep_idem x hx, if_neg h1]
  · -- one image per class
    intro x hx
    rw [hnew x hx]
    split_ifs with h1
    · rw [← h1] at hpra
      rw [hpra, h.cls x hx]
    · exact h.cls x hx
  · intro r
    rw [hfm' r]
    split_ifs
    · exact Nat.or_lt_two_pow (h.mskB _) (h.mskB _)
    · exact h.mskB r
  · intro r
    rw [hfl' r]
    split_ifs
    · rcases hv with rfl | rfl
      · exact h.flB _
      · exact h.flB _
    · exact h.flB r
  · -- masks
    intro x hx i hbit
    by_cases hr : st'.rep.getD x 0 = ra
    · rw [hr, hfm' ra, if_pos rfl, Nat.testBit_or, Bool.or_eq_true] at hbit
      rcases hbit with hbit | hbit
      · have hbit' : (st.fm.getD (st.rep.getD a 0) 0).testBit i = true := hbit
        obtain ⟨y, hy, hyc, hi, hyf⟩ := h.msk a ha i hbit'
        exact ⟨y, hy, by rw [hr]; exact hjoin y hy (Or.inl hyc), hi, hyf⟩
      · have hbit' : (st.fm.getD (st.rep.getD b 0) 0).testBit i = true := hbit
        obtain ⟨y, hy, hyc, hi, hyf⟩ := h.msk b hb i hbit'
        exact ⟨y, hy, by rw [hr]; exact hjoin y hy (Or.inr hyc), hi, hyf⟩
    · have hxb : st.rep.getD x 0 ≠ rb := fun e => hr (hjoin x hx (Or.inr e))
      have hx' := hkeep x hx hxb
      rw [hx'] at hbit hr ⊢
      rw [hfm' _, if_neg hr] at hbit
      obtain ⟨y, hy, hyc, hi, hyf⟩ := h.msk x hx i hbit
      refine ⟨y, hy, ?_, hi, hyf⟩
      rw [hkeep y hy (by rw [hyc]; exact hxb), hyc]
  · -- f-fields
    intro x hx hne
    by_cases hr : st'.rep.getD x 0 = ra
    · rw [hr, hfl' ra, if_pos rfl] at hne ⊢
      rcases hv with rfl | rfl
      · obtain ⟨y, hy, hyc, hyv, hyp⟩ := h.fl a ha hne
        exact ⟨y, hy, hjoin y hy (Or.inl hyc), hyv, hyp⟩
      · obtain ⟨y, hy, hyc, hyv, hyp⟩ := h.fl b hb hne
        exact ⟨y, hy, hjoin y hy (Or.inr hyc), hyv, hyp⟩
    · have hxb : st.rep.getD x 0 ≠ rb := fun e => hr (hjoin x hx (Or.inr e))
      have hx' := hkeep x hx hxb
      rw [hx'] at hne hr ⊢
      rw [hfl' _, if_neg hr] at hne ⊢
      obtain ⟨y, hy, hyc, hyv, hyp⟩ := h.fl x hx hne
      refine ⟨y, hy, ?_, hyv, hyp⟩
      rw [hkeep y hy (by rw [hyc]; exact hxb), hyc]

/-- **The forced merges keep the list invariant.** -/
theorem mergeAll_inv (hwb : lmWB m = true) :
    ∀ (ps : List (ℕ × ℕ)) (st st' : LS), (∀ p ∈ ps, p ∈ m.forced) → LSInv Rl st →
      mergeAll m (some st) ps = some st' → LSInv Rl st'
  | [], st, st', _, h, hm => by
    simp only [mergeAll, Option.some.injEq] at hm
    exact hm ▸ h
  | p :: ps, st, st', hps, h, hm => by
    have hpf := hps p List.mem_cons_self
    have hwb0 := hwb
    unfold lmWB at hwb
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hwb
    obtain ⟨ha, hb⟩ := hwb.1.1.2 p hpf
    unfold mergeAll at hm
    rcases hmm : lmMerge m st p.1 p.2 with _ | st2
    · rw [hmm] at hm
      cases ps <;> simp [mergeAll] at hm
    · rw [hmm] at hm
      have h2 := lmMerge_inv Rl h ha hb (Rl.hforced p.1 p.2 hpf) hmm
      exact mergeAll_inv hwb0 ps st2 st' (fun q hq => hps q (List.mem_cons_of_mem p hq)) h2 hm

/-- The forced merges keep the relation list. -/
theorem mergeAll_rel : ∀ (ps : List (ℕ × ℕ)) (st st' : LS), mergeAll m (some st) ps = some st' → st'.rel = st.rel
  | [], st, st', hm => by
    simp only [mergeAll, Option.some.injEq] at hm
    rw [hm]
  | p :: ps, st, st', hm => by
    unfold mergeAll at hm
    rcases hmm : lmMerge m st p.1 p.2 with _ | st2
    · rw [hmm] at hm
      cases ps <;> simp [mergeAll] at hm
    · rw [hmm] at hm
      rw [mergeAll_rel ps st2 st' hm]
      rcases lmMerge_cases hmm with rfl | ⟨-, -, -, hr⟩
      · rfl
      · exact hr

end Erdos64.Planar.L9

end

#print axioms Erdos64.Planar.L9.initLS_inv
#print axioms Erdos64.Planar.L9.lmMerge_inv
#print axioms Erdos64.Planar.L9.mergeAll_inv
