/-
Erdős Problem 64 for cubic planar graphs: LcSound, the converse mask and f-label facts of the base model (agent R3P,
2026-12-11): the class of a face label has the face in its mask, and the class of an f-label has an f-entry.
-/
module

public import Erdos64.Planar.L9.LcFail1

/-!
# The converse facts of the list state

* `lmMerge_cases2`: `lmMerge_cases` with the f-entry of the merged class (non-zero iff one of the two was).
* `LSC`: the class of a label on face `i` has bit `i` in its mask; the class of an f-label has a non-zero f-entry.
* `initLS_lsc`, `lsc_lmMerge`, `lsc_mergeAll`, `LSC.of_eq`.
-/

@[expose] public section

namespace Erdos64.Planar.L9

open SimpleGraph Erdos64.Planar

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {H : HK.HKData G} {m : LModel}

set_option maxHeartbeats 4000000 in
/-- **The outcomes of `lmMerge`**, with the f-entry of the merged class. -/
theorem lmMerge_cases2 {st st' : LS} {a b : ℕ} (h : lmMerge m st a b = some st') :
    st' = st ∨ (st'.rep = st.rep.map (fun r => if r == gR st b then gR st a else r) ∧
      st'.fm = st.fm.set (gR st a) (st.fm.getD (gR st a) 0 ||| st.fm.getD (gR st b) 0) ∧
      ∃ v, st'.fl = st.fl.set (gR st a) v ∧
        (v ≠ 0 ↔ (st.fl.getD (gR st a) 0 ≠ 0 ∨ st.fl.getD (gR st b) 0 ≠ 0))) := by
  unfold lmMerge at h
  dsimp only at h
  repeat' (split at h)
  all_goals first
    | (cases h; done)
    | (cases h; exact Or.inl rfl)
    | (cases h; refine Or.inr ⟨rfl, rfl, _, rfl, ?_⟩; simp_all)

/-- The converse facts of a list state. -/
structure LSC (m : LModel) (st : LS) : Prop where
  mskC : ∀ i < m.faces.length, ∀ x ∈ m.faces.getD i [], (st.fm.getD (st.rep.getD x 0) 0).testBit i = true
  flC : ∀ x p, (x, p) ∈ m.fpos → st.fl.getD (st.rep.getD x 0) 0 ≠ 0

theorem LSC.of_eq {st st' : LS} (h : LSC m st) (e1 : st'.rep = st.rep) (e2 : st'.fm = st.fm) (e3 : st'.fl = st.fl) :
    LSC m st' := by
  refine ⟨fun i hi x hx => ?_, fun x p hxp => ?_⟩
  · rw [e1, e2]
    exact h.mskC i hi x hx
  · rw [e1, e3]
    exact h.flC x p hxp

theorem fold_or_bit (c : ℕ → Bool) : ∀ (l : List ℕ) (acc i : ℕ), ((i ∈ l ∧ c i = true) ∨ acc.testBit i = true) →
    (l.foldl (fun acc j => if c j then acc ||| (1 <<< j) else acc) acc).testBit i = true
  | [], acc, i, h => by
    rcases h with ⟨h, -⟩ | h
    · exact absurd h List.not_mem_nil
    · exact h
  | j :: l, acc, i, h => by
    rw [List.foldl_cons]
    apply fold_or_bit c l
    rcases h with ⟨hm, hc⟩ | h
    · rcases List.mem_cons.1 hm with rfl | hm
      · right
        rw [if_pos hc, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow_self, Bool.or_true]
      · exact Or.inl ⟨hm, hc⟩
    · right
      split_ifs
      · rw [Nat.testBit_or, h, Bool.true_or]
      · exact h

theorem labMask_of_mem {x i : ℕ} (hi : i < m.faces.length) (hx : x ∈ m.faces.getD i []) :
    (labMask m x).testBit i = true := by
  unfold labMask
  exact fold_or_bit _ _ 0 i (Or.inl ⟨List.mem_range.2 hi, List.contains_iff_mem.2 hx⟩)

theorem initLS_lsc (hwb : lmWB m = true) : LSC m (initLS m) := by
  have hrep : ∀ x < m.nl, (initLS m).rep.getD x 0 = x := fun x hx => getD_range' hx
  refine ⟨fun i hi x hx => ?_, fun x p hxp => ?_⟩
  · have hxl := lab_lt hwb hx
    rw [hrep x hxl]
    show (((List.range m.nl).map (labMask m)).getD x 0).testBit i = true
    rw [getD_map_lt (by rw [List.length_range]; exact hxl), getD_range' hxl]
    exact labMask_of_mem hi hx
  · have hxl := fpos_lt hwb hxp
    rw [hrep x hxl]
    show ((List.range m.nl).map (fun x => if isFLab m x then x + 1 else 0)).getD x 0 ≠ 0
    rw [getD_map_lt (by rw [List.length_range]; exact hxl), getD_range' hxl]
    have hf : isFLab m x = true := List.any_eq_true.2 ⟨(x, p), hxp, by simp⟩
    rw [if_pos hf]
    omega

/-- **A merge keeps the converse facts.** -/
theorem lsc_lmMerge (hwb : lmWB m = true) {Rl : LmReal H m} {st st' : LS} (h : LSInv Rl st) (hc : LSC m st)
    {a b : ℕ} (ha : a < m.nl) (hb : b < m.nl) (hm : lmMerge m st a b = some st') : LSC m st' := by
  rcases lmMerge_cases2 hm with rfl | ⟨hrep, hfm, v, hfl, hv⟩
  · exact hc
  have hla : a < st.rep.length := by rw [h.len]; exact ha
  have hlb : b < st.rep.length := by rw [h.len]; exact hb
  rw [gR_eq hla, gR_eq hlb] at hrep hfm hv
  rw [gR_eq hla] at hfl
  set ra := st.rep.getD a 0 with hra_def
  set rb := st.rep.getD b 0 with hrb_def
  have hra : ra < m.nl := h.rep_lt a ha
  have hnew : ∀ x < m.nl, st'.rep.getD x 0 = if st.rep.getD x 0 = rb then ra else st.rep.getD x 0 := by
    intro x hx
    rw [hrep, getD_map_lt (by rw [h.len]; exact hx)]
    simp only [beq_iff_eq]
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
  refine ⟨fun i hi x hx => ?_, fun x p hxp => ?_⟩
  · have hxl := lab_lt hwb hx
    have h0 := hc.mskC i hi x hx
    rw [hnew x hxl]
    by_cases hxb : st.rep.getD x 0 = rb
    · rw [if_pos hxb, hfm' ra, if_pos rfl, Nat.testBit_or]
      rw [hxb] at h0
      rw [h0, Bool.or_true]
    · rw [if_neg hxb, hfm']
      split_ifs with hxa
      · rw [Nat.testBit_or]
        rw [hxa] at h0
        rw [h0, Bool.true_or]
      · exact h0
  · have hxl := fpos_lt hwb hxp
    have h0 := hc.flC x p hxp
    rw [hnew x hxl]
    by_cases hxb : st.rep.getD x 0 = rb
    · rw [if_pos hxb, hfl' ra, if_pos rfl]
      rw [hxb] at h0
      exact hv.2 (Or.inr h0)
    · rw [if_neg hxb, hfl']
      split_ifs with hxa
      · rw [hxa] at h0
        exact hv.2 (Or.inl h0)
      · exact h0

/-- **The forced merges keep the converse facts.** -/
theorem lsc_mergeAll (hwb : lmWB m = true) (Rl : LmReal H m) :
    ∀ (ps : List (ℕ × ℕ)) (st st' : LS), (∀ p ∈ ps, p ∈ m.forced) → LSInv Rl st → LSC m st →
      mergeAll m (some st) ps = some st' → LSC m st'
  | [], st, st', _, _, hc, hm => by
    simp only [mergeAll, Option.some.injEq] at hm
    exact hm ▸ hc
  | p :: ps, st, st', hps, h, hc, hm => by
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
      have hc2 := lsc_lmMerge hwb0 h hc ha hb hmm
      exact lsc_mergeAll hwb0 Rl ps st2 st' (fun q hq => hps q (List.mem_cons_of_mem p hq)) h2 hc2 hm

end Erdos64.Planar.L9

end

#print axioms Erdos64.Planar.L9.lmMerge_cases2
#print axioms Erdos64.Planar.L9.lsc_mergeAll
