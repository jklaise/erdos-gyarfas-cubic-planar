/-
Erdős Problem 64 for cubic planar graphs: the word realisation lemma WordAt of the size-17 arrangement model (agent
R10F, 2026-12-10; second version of `R10FWordB`: `key_table` as a decidable disjunction, `validArr_spec` by `simpa`),
and the statement of the mirror normalisation. For a valid arrangement realised by a family (offset
`r`, slot map `c`), the digit `j` of the word is the length of the face across the edge `r + j` of `f` (exact for a
nonzero digit; at least 11 for the digit 0). Gap positions: `Realises` and `gapClass`. Chain positions: the template
word (`R10FWordA2`), the class and key of the slot cluster, its row sizes (`R10FRow17`, `rowOri17`).
-/
module

public import Erdos64.Planar.Top.R10FWordA2
public import Erdos64.Planar.Top.R10FRow17
public import Erdos64.Planar.Top.R10FKill17
public import Erdos64.Planar.Top.R10FOrient17

/-!
# WordAt

* `RealisesWith H D R a r c`: the body of `Realises` for the offset `r` and the slot map `c`
  (`Realises H D R a ↔ ∃ r c, RealisesWith H D R a r c`, `realises_iff`).
* `wordAt`: `validArr p a = true → RealisesWith H D R a r c → ∀ j < 17,
  (getW a.word j ≠ 0 → |nbr D (r + j)| = getW a.word j) ∧ (getW a.word j = 0 → 11 ≤ |nbr D (r + j)|)`.
* `wordAt_live`: the same for a live arrangement (`Live`, `R10FKill17`).
* Statement of the mirror normalisation: `Normal`, `symCls`, `MirrorNormAt`.
-/

@[expose] public section

namespace Erdos64.Planar.Top.R10F.Arr17C

open SimpleGraph Finset HK.S5 HK.S3 Erdos64.Planar.Top.Brg Erdos64.Planar.Top.R10F.Arr17K

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-! ### Finite facts -/

/-- The chain of a class code from 23 on is empty. -/
theorem chainOf_big (x : ℕ) (hx : 23 ≤ x) : chainOf x = [] := by
  unfold chainOf
  split <;> first | rfl | (exfalso; omega)

/-- A chain value at an index of the chain is at least 3. -/
theorem chainOf_getD_ge3 (x idx : ℕ) (h : idx < (chainOf x).length) : 3 ≤ (chainOf x).getD idx 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  exact chainOf_ge3 x _ (List.mem_of_getElem? (List.getElem?_eq_getElem h))

/-- A key below 37 is 1, 2, a key whose class has an empty chain, or a key of the model with the chain of the key. -/
theorem key_table : ∀ k < 37, k = 1 ∨ k = 2 ∨ chainOf (codeOfKey k) = [] ∨
    (k ∈ keys17 ∧ chainOf (codeOfKey k) = chainOf (codeOfKeyO k)) := by
  decide +kernel

/-- **Class and key**: a cluster whose class has a nonempty chain has a key of the model, and the chain of its class
is the chain of the key. -/
theorem class_key {H : HK.HKData G} {f : H.ρ.Face} (c : Cluster H f) {x : ℕ} (hx : classOf c = x)
    (hne : chainOf x ≠ []) : keyOf c ∈ keys17 ∧ chainOf x = chainOf (codeOfKeyO (keyOf c)) := by
  obtain ⟨-, h36, -⟩ := keyOf_spec c
  simp only [classOf] at hx
  by_cases k1 : keyOf c = 1
  · rw [if_pos k1] at hx
    have hx3 : x = 0 ∨ x = 1 ∨ x = 2 := by
      split_ifs at hx <;> omega
    rw [k1]
    refine ⟨by decide, ?_⟩
    rcases hx3 with rfl | rfl | rfl <;> rfl
  · rw [if_neg k1] at hx
    by_cases k2 : keyOf c = 2
    · rw [if_pos k2] at hx
      have hx3 : x = 3 ∨ x = 4 := by
        split_ifs at hx <;> omega
      rw [k2]
      refine ⟨by decide, ?_⟩
      rcases hx3 with rfl | rfl <;> rfl
    · rw [if_neg k2] at hx
      subst hx
      rcases key_table (keyOf c) (by omega) with h | h | h | h
      · exact absurd h k1
      · exact absurd h k2
      · exact absurd h hne
      · exact h

/-- The row sizes of the types of the model, in both orientations, against the chain of the key. -/
theorem rowOri17 : ∀ k ∈ keys17, ∀ m : Bool, ∀ i < (chainOf (codeOfKeyO k)).length,
    (Tree.tdxKeyT k m).rowSizes.getD i 0 =
      (chainOf (codeOfKeyO k)).getD (if m then (chainOf (codeOfKeyO k)).length - 1 - i else i) 0 := by
  decide +kernel

/-- The path of a type of the model has one vertex more than the chain of the key. -/
theorem pathLen17 : ∀ k ∈ keys17, ∀ m : Bool,
    (Tree.tdxKeyT k m).path.length = (chainOf (codeOfKeyO k)).length + 1 := by
  decide +kernel

/-! ### Faces and gap classes -/

theorem nbr_fdart (H : HK.HKData G) (d : G.Dart) (x i : ℕ) :
    H.ρ.nbr (H.ρ.fdart d x) i = H.ρ.nbr d (i + x) := by
  unfold RotationSystem.nbr RotationSystem.fdart
  rw [← Function.iterate_add_apply]

/-- A gap class that is a gap value: the exact length for a nonzero value, at least 11 for the value 0. -/
theorem gap_word {n v : ℕ} (hg : gapClass n = v) (hiv : isGapVal v = true) :
    (v ≠ 0 → n = v) ∧ (v = 0 → 11 ≤ n) := by
  unfold gapClass at hg
  split_ifs at hg with h1 h2
  · subst hg
    exact ⟨fun _ => rfl, fun h => by omega⟩
  · subst hg
    exact ⟨fun h => absurd rfl h, fun _ => h2⟩
  · subst hg
    exact absurd hiv (by decide)

/-- The parts of `validArr` that WordAt uses. -/
theorem validArr_spec {p : List ℕ} {a : Arr} (h : validArr p a = true) :
    a.cls.length = a.ori.length ∧ a.cls.length = a.gl.length ∧
      (∀ j < 17, getW (build a.cls a.ori a.gl).w j = 1 → isGapVal (getW a.word j) = true) ∧
      (∀ j < 17, getW (build a.cls a.ori a.gl).w j ≠ 1 →
        getW a.word j = getW (build a.cls a.ori a.gl).w j) := by
  simp only [validArr, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, h3⟩, h4⟩, -⟩, -⟩, -⟩, h8⟩, -⟩ := h
  exact ⟨h3, h4, fun j hj h1 => by simpa [h1] using h8 j hj, fun j hj h1 => by simpa [h1] using h8 j hj⟩

/-! ### WordAt -/

/-- The body of `Realises` for the offset `r` and the slot map `c`. -/
def RealisesWith (H : HK.HKData G) (D : G.Dart) (R : Finset (Cluster H (H.ρ.face D))) (a : Arr) (r : ℕ)
    (c : ℕ → Cluster H (H.ρ.face D)) : Prop :=
  (∀ s < a.cls.length, c s ∈ R) ∧
    (∀ s < a.cls.length, ∀ s' < a.cls.length, c s = c s' → s = s') ∧
    (∀ x ∈ R, ∃ s < a.cls.length, c s = x) ∧
    (∀ s < a.cls.length, classOf (c s) = a.cls.getD s 99 ∧ mirOf (c s) = !(a.ori.getD s true) ∧
      (c s).d₀ = H.ρ.fdart D (r + startOf a s)) ∧
    (∀ j < 17, getW (build a.cls a.ori a.gl).w j = 1 →
      gapClass (H.ρ.faceLen (H.ρ.nbr D (r + j))) = getW a.word j)

theorem realises_iff (H : HK.HKData G) (D : G.Dart) (R : Finset (Cluster H (H.ρ.face D))) (a : Arr) :
    Realises H D R a ↔ ∃ r c, RealisesWith H D R a r c := Iff.rfl

/-- **WordAt.** For a valid arrangement realised with the offset `r`, the digit `j` of the word is the length of the
face across the edge `r + j` of `f`: exact for a nonzero digit, at least 11 for the digit 0. -/
theorem wordAt {H : HK.HKData G} {D : G.Dart} {R : Finset (Cluster H (H.ρ.face D))} {a : Arr} {p : List ℕ}
    (hv : validArr p a = true) {r : ℕ} {c : ℕ → Cluster H (H.ρ.face D)} (hR : RealisesWith H D R a r c)
    (j : ℕ) (hj : j < 17) :
    (getW a.word j ≠ 0 → H.ρ.faceLen (H.ρ.nbr D (r + j)) = getW a.word j) ∧
      (getW a.word j = 0 → 11 ≤ H.ρ.faceLen (H.ρ.nbr D (r + j))) := by
  obtain ⟨-, -, hgapv, hchain⟩ := validArr_spec hv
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
        rw [hd0, nbr_fdart, e]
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

/-- **WordAt for a live arrangement.** -/
theorem wordAt_live {H : HK.HKData G} {D : G.Dart} {R : Finset (Cluster H (H.ρ.face D))} {a : Arr}
    (hL : Live H D R a) :
    ∃ r c, RealisesWith H D R a r c ∧ ∀ j < 17,
      (getW a.word j ≠ 0 → H.ρ.faceLen (H.ρ.nbr D (r + j)) = getW a.word j) ∧
        (getW a.word j = 0 → 11 ≤ H.ρ.faceLen (H.ρ.nbr D (r + j))) := by
  obtain ⟨-, ⟨p, hv⟩, r, c, hR⟩ := hL
  exact ⟨r, c, hR, fun j hj => wordAt hv hR j hj⟩

/-! ### Mirror normalisation (statement) -/

/-- An arrangement is normalised: every slot of a class with palindromic chain sizes has the forward orientation (the
orientation vectors of `orientsP`). -/
def Normal (a : Arr) : Prop :=
  ∀ s < a.cls.length, palin (a.cls.getD s 99) = true → a.ori.getD s true = true

/-- The classes with palindromic chain sizes that have a mirror automorphism and mirror-symmetric checker tables
(run 107): all except class 18 (S539335C, key 31), which no point of the 120 contains. -/
def symCls : List ℕ := [0, 1, 2, 5, 7, 8, 13, 14, 16, 19, 22]

/-- **Mirror normalisation (statement; R10F proves it).** Every live arrangement whose palindromic slots have classes
in `symCls` has a normalised live partner (another family `R'` of the same face) with the same classes, gap lengths and
word, the same orientation on the other slots, and the same kill outcome for every record kind: RUN and FAM (the same
Boolean for every parameter), MAX (a firing pattern of a slot gives a firing pattern of the same slot, both ways), and
the placeholder (the partner extends a task word of its template iff the arrangement extends it). -/
def MirrorNormAt (H : HK.HKData G) : Prop :=
  ∀ (D : G.Dart) (R : Finset (Cluster H (H.ρ.face D))) (a : Arr), Live H D R a →
    (∀ s < a.cls.length, palin (a.cls.getD s 99) = true → a.cls.getD s 99 ∈ symCls) →
    ∃ (R' : Finset (Cluster H (H.ρ.face D))) (a' : Arr), Live H D R' a' ∧ Normal a' ∧
      a'.cls = a.cls ∧ a'.gl = a.gl ∧ a'.word = a.word ∧
      (∀ s < a.cls.length, palin (a.cls.getD s 99) = false → a'.ori.getD s true = a.ori.getD s true) ∧
      (∀ i r, runKill (slots a'.cls a'.ori a'.gl 0) a'.word i r = runKill (slots a.cls a.ori a.gl 0) a.word i r) ∧
      (∀ obs, famKill (slots a'.cls a'.ori a'.gl 0) a'.word obs = famKill (slots a.cls a.ori a.gl 0) a.word obs) ∧
      (∀ s, (∃ pid, maxKill (slots a.cls a.ori a.gl 0) a.word s pid = true) ↔
        ∃ pid, maxKill (slots a'.cls a'.ori a'.gl 0) a'.word s pid = true) ∧
      (∀ w, Ext a'.cls a'.ori a'.gl w a' ↔ Ext a.cls a.ori a.gl w a)

end Erdos64.Planar.Top.R10F.Arr17C

end

#print axioms Erdos64.Planar.Top.R10F.Arr17C.class_key
#print axioms Erdos64.Planar.Top.R10F.Arr17C.rowOri17
#print axioms Erdos64.Planar.Top.R10F.Arr17C.pathLen17
#print axioms Erdos64.Planar.Top.R10F.Arr17C.validArr_spec
#print axioms Erdos64.Planar.Top.R10F.Arr17C.wordAt
#print axioms Erdos64.Planar.Top.R10F.Arr17C.wordAt_live
