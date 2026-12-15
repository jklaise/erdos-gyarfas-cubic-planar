/-
Erdős Problem 64 for cubic planar graphs: completeness of the arrangement model at |f| = 17 (agent ARRC,
2026-12-11), module 3: the word of the arrangement of a family, and the digits as face lengths (WordAt without the
constraints of `validArr`). Second version of `ARRCWord` (failed draft: `nbr_fdart` was ambiguous in `wordAt0`).
-/
module

public import Erdos64.Planar.Top.R10FWordB2

/-!
# The word of a family

* `wordOf ds n`: the word with the digits `ds 0, …, ds (n - 1)` (a fold of `setW`); `wordOf_spec`: its digits and
  `wordOf ds n < 2 ^ (4 n)`.
* `digOf H D r tw j`: the digit of the arrangement word at the position `j`: the template digit at a chain position
  (`getW tw j ≠ 1`), the gap class of the face across the edge `r + j` at a gap position. `digOf_lt`: below 16.
* `isGapVal_gapClass`: the gap class of a face length other than 1, 2, 3, 4, 5, 8 is a gap value.
* `wordAt0`: the proof of R10F's `wordAt` with only the parts of `validArr` it uses (the word conditions), so that it
  applies before the constraints are proved.
* `chainAt_slot`: the converse of `chainAt_some` (a position of the chain of a slot has a chain value);
  `build_ne_one`: there the template digit is not `1`.
-/

@[expose] public section

namespace Erdos64.Planar.Top.ARRC

open SimpleGraph Finset HK.S5 HK.S3 Erdos64.Planar.Top.Brg Erdos64.Planar.Top.R10F.Arr17K
  Erdos64.Planar.Top.R10F.Arr17C

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-! ### The word of given digits -/

/-- The word with the digits `ds 0, …, ds (n - 1)`. -/
def wordOf (ds : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => setW (wordOf ds n) n (ds n)

/-- **The digits of `wordOf`**, and its size. -/
theorem wordOf_spec (ds : ℕ → ℕ) (hds : ∀ j, ds j < 16) :
    ∀ n, (∀ q, getW (wordOf ds n) q = if q < n then ds q else 0) ∧ wordOf ds n < 2 ^ (4 * n)
  | 0 => by
    refine ⟨fun q => ?_, by simp [wordOf]⟩
    simp [wordOf, getW]
  | n + 1 => by
    obtain ⟨ih1, ih2⟩ := wordOf_spec ds hds n
    refine ⟨fun q => ?_, ?_⟩
    · show getW (setW (wordOf ds n) n (ds n)) q = _
      rw [getW_setW _ _ _ _ (hds n), ih1 q]
      by_cases hq : q = n
      · rw [if_pos hq, if_pos (by omega), hq]
      · rw [if_neg hq]
        by_cases hqn : q < n
        · rw [if_pos hqn, if_pos (by omega)]
        · rw [if_neg hqn, if_neg (by omega)]
    · show setW (wordOf ds n) n (ds n) < 2 ^ (4 * (n + 1))
      have h0 : getW (wordOf ds n) n = 0 := by rw [ih1 n, if_neg (Nat.lt_irrefl n)]
      unfold setW
      rw [h0, Nat.zero_xor, Nat.shiftLeft_eq]
      have hp : 2 ^ (4 * (n + 1)) = 16 * 2 ^ (4 * n) := by
        rw [show 4 * (n + 1) = 4 + 4 * n by ring, pow_add]
        norm_num
      apply Nat.xor_lt_two_pow
      · rw [hp]
        have hpos : 0 < 2 ^ (4 * n) := by positivity
        omega
      · rw [hp]
        exact Nat.mul_lt_mul_of_pos_right (hds n) (by positivity)

/-- The gap class of a face length is at most 10. -/
theorem gapClass_le (n : ℕ) : gapClass n ≤ 10 := by
  unfold gapClass
  split_ifs with h1 h2
  · omega
  · omega
  · omega

/-- The digit of the arrangement word at the position `j` (template word `tw`, offset `r`). -/
noncomputable def digOf (H : HK.HKData G) (D : G.Dart) (r tw j : ℕ) : ℕ :=
  if getW tw j = 1 then gapClass (H.ρ.faceLen (H.ρ.nbr D (r + j))) else getW tw j

theorem digOf_lt (H : HK.HKData G) (D : G.Dart) (r tw j : ℕ) : digOf H D r tw j < 16 := by
  unfold digOf
  split_ifs
  · have := gapClass_le (H.ρ.faceLen (H.ρ.nbr D (r + j)))
    omega
  · exact getW_lt _ _

/-- **The word of the arrangement**: its digits below 17 are `digOf`, and it is below `2 ^ 68`. -/
theorem word_spec (H : HK.HKData G) (D : G.Dart) (r tw : ℕ) :
    (∀ j < 17, getW (wordOf (digOf H D r tw) 17) j = digOf H D r tw j) ∧
      wordOf (digOf H D r tw) 17 < 2 ^ 68 := by
  obtain ⟨h1, h2⟩ := wordOf_spec (digOf H D r tw) (digOf_lt H D r tw) 17
  exact ⟨fun j hj => by rw [h1 j, if_pos hj], h2⟩

/-- The gap class of a face length other than 1, 2, 3, 4, 5, 8 is a gap value. -/
theorem isGapVal_gapClass {n : ℕ} (h3 : 3 ≤ n) (hn3 : n ≠ 3) (hn4 : n ≠ 4) (hn5 : n ≠ 5) (hn8 : n ≠ 8) :
    isGapVal (gapClass n) = true := by
  unfold gapClass
  split_ifs with h1 h2
  · rcases h1 with rfl | rfl | rfl | rfl <;> rfl
  · rfl
  · exfalso
    omega

/-! ### WordAt without the constraints -/

/-- **WordAt from the word conditions only**: the proof of `Arr17C.wordAt`, with the two word conditions of
`validArr` (gap values at gap positions, template digits at chain positions) as hypotheses. -/
theorem wordAt0 {H : HK.HKData G} {D : G.Dart} {R : Finset (Cluster H (H.ρ.face D))} {a : Arr}
    (hgapv : ∀ j < 17, getW (build a.cls a.ori a.gl).w j = 1 → isGapVal (getW a.word j) = true)
    (hchain : ∀ j < 17, getW (build a.cls a.ori a.gl).w j ≠ 1 →
      getW a.word j = getW (build a.cls a.ori a.gl).w j)
    {r : ℕ} {c : ℕ → Cluster H (H.ρ.face D)} (hR : RealisesWith H D R a r c) (j : ℕ) (hj : j < 17) :
    (getW a.word j ≠ 0 → H.ρ.faceLen (H.ρ.nbr D (r + j)) = getW a.word j) ∧
      (getW a.word j = 0 → 11 ≤ H.ρ.faceLen (H.ρ.nbr D (r + j))) := by
  obtain ⟨-, -, -, hcls, hgap⟩ := hR
  by_cases h1 : getW (build a.cls a.ori a.gl).w j = 1
  · exact gap_word (hgap j hj h1) (hgapv j hj h1)
  · have hw := hchain j hj h1
    rw [getW_build _ _ _ j hj] at h1 hw
    cases hca : chainAt a.cls a.ori a.gl 0 j with
    | none =>
      rw [hca] at h1
      exact (h1 rfl).elim
    | some v =>
      rw [hca] at hw
      change getW a.word j = v at hw
      obtain ⟨s, i, hs, -, -, hi, hq, hvv⟩ := chainAt_some _ _ _ 0 j v hca
      obtain ⟨hclass, hmir, hd0⟩ := hcls s hs
      have hne : chainOf (a.cls.getD s 99) ≠ [] := by
        intro h
        rw [h] at hi
        exact absurd hi (Nat.not_lt_zero _)
      obtain ⟨hk, hch⟩ := class_key (c s) hclass hne
      have hT := mirOf_spec (c s)
      have hP : (c s).T.path.length = (chainOf (a.cls.getD s 99)).length + 1 := by
        rw [hT, hch]
        exact pathLen17 _ hk _
      have hlen := nbr_len_row17 (c s) hk i (by rw [hP]; omega)
      have hrow : (c s).T.rowSizes.getD i 0 = (chainOf (a.cls.getD s 99)).getD
          (if mirOf (c s) then (chainOf (a.cls.getD s 99)).length - 1 - i else i) 0 := by
        rw [hT, hch]
        exact rowOri17 _ hk _ i (by rw [← hch]; exact hi)
      have e : i + (r + startOf a s) = r + j := by
        have hst : startOf a s = spos a.cls a.gl s := rfl
        omega
      have hnbr : H.ρ.nbr (c s).d₀ i = H.ρ.nbr D (r + j) := by
        rw [hd0, R10F.Arr17C.nbr_fdart, e]
      have hval : H.ρ.faceLen (H.ρ.nbr D (r + j)) = v := by
        rw [← hnbr, hlen, hrow, hmir, hvv]
        generalize a.ori.getD s true = o
        cases o <;> rfl
      have hv3 : v ≠ 0 := by
        have h3 : 3 ≤ v := by
          rw [hvv]
          apply chainOf_getD_ge3
          split <;> omega
        omega
      exact ⟨fun _ => by rw [hval, hw], fun h0 => absurd (hw.symm.trans h0) hv3⟩

/-! ### Chain positions of the template -/

/-- **A position of the chain of a slot has a chain value** (converse of `chainAt_some`). -/
theorem chainAt_slot : ∀ (cs : List ℕ) (os : List Bool) (gs : List ℕ) (p s i : ℕ), s < cs.length →
    s < os.length → s < gs.length → i < (chainOf (cs.getD s 99)).length →
    chainAt cs os gs p (p + spos cs gs s + i) ≠ none
  | c :: cs, o :: os, g :: gs, p, 0, i, _, _, _, hi => by
    have hi' : i < (chainOf c).length := by simpa using hi
    rw [spos_zero, chainAt, if_pos (by omega)]
    simp
  | c :: cs, o :: os, g :: gs, p, s + 1, i, h1, h2, h3, hi => by
    have hrec := chainAt_slot cs os gs (p + (chainOf c).length + g) s i (by simp at h1; omega)
      (by simp at h2; omega) (by simp at h3; omega) (by simpa using hi)
    rw [spos_succ, chainAt, if_neg (by omega)]
    rwa [show p + ((chainOf c).length + g + spos cs gs s) + i =
      p + (chainOf c).length + g + spos cs gs s + i by omega]
  | [], _, _, _, _, _, h1, _, _, _ => absurd h1 (Nat.not_lt_zero _)
  | _ :: _, [], _, _, _, _, _, h2, _, _ => absurd h2 (Nat.not_lt_zero _)
  | _ :: _, _ :: _, [], _, _, _, _, _, h3, _ => absurd h3 (Nat.not_lt_zero _)

/-- At a chain position the template digit is not `1`. -/
theorem build_ne_one (cs : List ℕ) (os : List Bool) (gs : List ℕ) (q : ℕ) (hq : q < 17)
    (h : chainAt cs os gs 0 q ≠ none) : getW (build cs os gs).w q ≠ 1 := by
  rw [getW_build _ _ _ q hq]
  cases hca : chainAt cs os gs 0 q with
  | none => exact absurd hca h
  | some v =>
    obtain ⟨s, i, -, -, -, hi, -, hvv⟩ := chainAt_some _ _ _ 0 q v hca
    have h3 : 3 ≤ v := by
      rw [hvv]
      apply chainOf_getD_ge3
      split <;> omega
    show v ≠ 1
    omega

/-- At a position that is in no chain the template digit is `1`. -/
theorem build_eq_one (cs : List ℕ) (os : List Bool) (gs : List ℕ) (q : ℕ) (hq : q < 17)
    (h : chainAt cs os gs 0 q = none) : getW (build cs os gs).w q = 1 := by
  rw [getW_build _ _ _ q hq, h, Option.getD_none]

end Erdos64.Planar.Top.ARRC

end

#print axioms Erdos64.Planar.Top.ARRC.wordOf_spec
#print axioms Erdos64.Planar.Top.ARRC.digOf_lt
#print axioms Erdos64.Planar.Top.ARRC.word_spec
#print axioms Erdos64.Planar.Top.ARRC.isGapVal_gapClass
#print axioms Erdos64.Planar.Top.ARRC.wordAt0
#print axioms Erdos64.Planar.Top.ARRC.chainAt_slot
#print axioms Erdos64.Planar.Top.ARRC.build_ne_one
#print axioms Erdos64.Planar.Top.ARRC.build_eq_one
