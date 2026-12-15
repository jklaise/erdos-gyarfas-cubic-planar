/-
Erdős Problem 64 for cubic planar graphs: the invariant of the bitmask checker (Track S3T).

Layer three of the equality proof of `chkTopB`. The invariant `Inv P D S U1 U2` relates a decision list
`D` (most recent decision first) and the words `S`, `U1`, `U2` to the state `D ++ initState P` of the list
checker. The step lemma keeps the invariant when a node adds one decision. The candidate lists of the two
checkers agree under the invariant.
-/
module

public import Erdos64.Planar.HK.S3.TreeBitsInit

@[expose] public section

namespace Erdos64.Planar.HK.S3.Tree

/-- The invariant of the bitmask checker after the decisions `D`. -/
structure Inv (P : Pair) (D : State) (S U1 U2 : ℕ) : Prop where
  hkeys : D.reverse.map Prod.fst = P.order.take D.length
  hvalid : ∀ e ∈ D, ValidV P e.1.1 e.1.2
  hnd : ((D ++ initState P).map Prod.fst).Nodup
  hfld : ∀ s v, ValidV P s v → fld S (kid P s v) = enc (lkp (D ++ initState P) (s, v))
  hu1 : ∀ j, hasBit U1 j = true ↔ j ∈ usedBy (D ++ initState P) 1
  hu2 : ∀ j, hasBit U2 j = true ↔ j ∈ usedBy (D ++ initState P) 2
  hbnd : ∀ e ∈ D ++ initState P, e.2 < P.L + D.length

theorem init_inv {P : Pair} (h : PairOK P) :
    Inv P [] (initB P).1 (initB P).2.1 (initB P).2.2 where
  hkeys := by simp
  hvalid := fun _ he => absurd he List.not_mem_nil
  hnd := by rw [List.nil_append]; exact nd_init h
  hfld := fun s v hv => by rw [List.nil_append]; exact init_fld h s v hv
  hu1 := fun j => by rw [List.nil_append]; exact U1_init P j
  hu2 := fun j => by rw [List.nil_append]; exact U2_init h j
  hbnd := fun e he => by
    rw [List.nil_append] at he
    have := bnd_init h e he
    simpa using this

theorem mem_usedBy_cons (e : (ℕ × ℕ) × ℕ) (st : State) (s x : ℕ) :
    x ∈ usedBy (e :: st) s ↔ (e.1.1 = s ∧ e.2 = x) ∨ x ∈ usedBy st s := by
  rw [mem_usedBy_iff, mem_usedBy_iff]
  constructor
  · rintro ⟨f, hf, hs, hx⟩
    rcases List.mem_cons.1 hf with h | hf'
    · subst h
      exact Or.inl ⟨hs, hx⟩
    · exact Or.inr ⟨f, hf', hs, hx⟩
  · rintro (⟨hs, hx⟩ | ⟨f, hf, hs, hx⟩)
    · exact ⟨e, List.mem_cons_self, hs, hx⟩
    · exact ⟨f, List.mem_cons_of_mem _ hf, hs, hx⟩

theorem kid_ne_of_ne {P : Pair} {s v s' v' : ℕ} (h : ValidV P s v) (h' : ValidV P s' v')
    (hne : ¬ (s = s' ∧ v = v')) : kid P s v ≠ kid P s' v' := by
  intro heq
  obtain ⟨h1, h2⟩ := kid_inj h h' heq
  exact hne ⟨h1, h2⟩

theorem lkp_cons_eq (k : ℕ × ℕ) (x : ℕ) (st : State) (key : ℕ × ℕ) (h : k = key) :
    lkp ((k, x) :: st) key = some x := by
  simp [lkp, h]

theorem lkp_cons_ne (k : ℕ × ℕ) (x : ℕ) (st : State) (key : ℕ × ℕ) (h : ¬ k = key) :
    lkp ((k, x) :: st) key = lkp st key := by
  simp [lkp, h]

theorem enc_eq_zero_iff (x : Option ℕ) : enc x = 0 ↔ x = none := by
  cases x <;> simp [enc]

/-- A candidate label is unused by its side, and it is at most `L + n`. -/
theorem cands_mem_props {P : Pair} {st : State} {s n ℓ : ℕ} (hbnd : ∀ e ∈ st, e.2 < P.L + n)
    (hℓ : ℓ ∈ cands P st s n) : ℓ ∉ usedBy st s ∧ ℓ ≤ P.L + n := by
  unfold cands at hℓ
  rcases List.mem_append.1 hℓ with hAB | hC
  · rcases List.mem_append.1 hAB with hA | hB
    · rw [List.mem_filter] at hA
      obtain ⟨hA1, hA2⟩ := hA
      have hlt : ℓ < P.L := List.mem_range.1 hA1
      refine ⟨fun hm => ?_, by omega⟩
      have hc : (usedBy st s).contains ℓ = true := List.contains_iff_mem.2 hm
      rw [hc] at hA2
      simp at hA2
    · rw [List.mem_filter] at hB
      obtain ⟨hB1, hB2⟩ := hB
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hB1
      have heS : e ∈ st := (List.mem_filter.1 he).1
      have hlt := hbnd e heS
      refine ⟨fun hm => ?_, by omega⟩
      have hc : (usedBy st s).contains e.2 = true := List.contains_iff_mem.2 hm
      rw [hc] at hB2
      simp at hB2
  · rw [List.mem_singleton] at hC
    subst hC
    refine ⟨fun hm => ?_, le_refl _⟩
    obtain ⟨e, he, _, hx⟩ := (mem_usedBy_iff st s _).1 hm
    have := hbnd e he
    omega

theorem fld_zero_iff {P : Pair} {D : State} {S U1 U2 : ℕ} (hI : Inv P D S U1 U2) {s v : ℕ}
    (hv : ValidV P s v) : fld S (kid P s v) = 0 ↔ (s, v) ∉ (D ++ initState P).map Prod.fst := by
  rw [hI.hfld s v hv, enc_eq_zero_iff, lkp_none_iff]

/-- One decision keeps the invariant. The new label is a candidate of the vertex `sv`. -/
theorem inv_step {P : Pair} (h : PairOK P) {D : State} {S U1 U2 : ℕ} (hI : Inv P D S U1 U2)
    {sv : ℕ × ℕ} (hsv : P.order[D.length]? = some sv) (hv : ValidV P sv.1 sv.2)
    (hfree : fld S (kid P sv.1 sv.2) = 0) {ℓ : ℕ}
    (hℓ : ℓ ∈ cands P (D ++ initState P) sv.1 D.length) :
    Inv P ((sv, ℓ) :: D) (setFld S (kid P sv.1 sv.2) ℓ)
      (if sv.1 = 1 then addBit U1 ℓ else U1) (if sv.1 = 2 then addBit U2 ℓ else U2) := by
  have hlen : D.length < P.order.length := (List.getElem?_eq_some_iff.1 hsv).1
  obtain ⟨hμ, hle⟩ := cands_mem_props hI.hbnd hℓ
  have hsmall : ℓ < 255 := by
    have := h.small
    omega
  have hkey_new : sv ∉ (D ++ initState P).map Prod.fst := (fld_zero_iff hI hv).1 hfree
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have e1 : ((sv, ℓ) :: D).reverse.map Prod.fst = D.reverse.map Prod.fst ++ [sv] := by
      simp [List.reverse_cons]
    have e2 : P.order.take (D.length + 1) = P.order.take D.length ++ [sv] := by
      rw [List.take_succ, hsv]
      simp
    rw [e1, hI.hkeys, List.length_cons, e2]
  · intro e he
    rcases List.mem_cons.1 he with rfl | he'
    · exact hv
    · exact hI.hvalid e he'
  · rw [List.cons_append, List.map_cons]
    exact List.nodup_cons.2 ⟨hkey_new, hI.hnd⟩
  · intro s v hvsv
    rw [List.cons_append]
    by_cases hk : (s, v) = sv
    · subst hk
      rw [fld_setFld_self hfree hsmall, lkp_cons_eq _ _ _ _ rfl]
      rfl
    · have hne : kid P s v ≠ kid P sv.1 sv.2 :=
        kid_ne_of_ne hvsv hv (fun hh => hk (Prod.ext hh.1 hh.2))
      rw [fld_setFld_ne hne hfree hsmall, hI.hfld s v hvsv, lkp_cons_ne _ _ _ _ (fun hh => hk hh.symm)]
  · intro j
    rw [List.cons_append, mem_usedBy_cons]
    by_cases h1 : sv.1 = 1
    · have hμ1 : ℓ ∉ usedBy (D ++ initState P) 1 := by simpa [h1] using hμ
      have hU : hasBit U1 ℓ = false := by
        cases hb : hasBit U1 ℓ
        · rfl
        · exact absurd ((hI.hu1 ℓ).1 hb) hμ1
      rw [if_pos h1, hasBit_addBit_iff hU, hI.hu1 j]
      simp [h1, eq_comm]
    · rw [if_neg h1, hI.hu1 j]
      simp [h1]
  · intro j
    rw [List.cons_append, mem_usedBy_cons]
    by_cases h2 : sv.1 = 2
    · have hμ2 : ℓ ∉ usedBy (D ++ initState P) 2 := by simpa [h2] using hμ
      have hU : hasBit U2 ℓ = false := by
        cases hb : hasBit U2 ℓ
        · rfl
        · exact absurd ((hI.hu2 ℓ).1 hb) hμ2
      rw [if_pos h2, hasBit_addBit_iff hU, hI.hu2 j]
      simp [h2, eq_comm]
    · rw [if_neg h2, hI.hu2 j]
      simp [h2]
  · intro e he
    rw [List.cons_append] at he
    rw [List.length_cons]
    rcases List.mem_cons.1 he with rfl | he'
    · show ℓ < P.L + (D.length + 1)
      omega
    · have := hI.hbnd e he'
      omega

/-- The second segment of the bitmask candidates, by induction on the decision list. The list is most
recent first, so the head of `D` is the decision `D.length - 1`, which is the head of `(range n).reverse`. -/
theorem sec_claim (P : Pair) (S s : ℕ) (p : ℕ → Bool) :
    ∀ D : State, D.reverse.map Prod.fst = P.order.take D.length →
      (∀ e ∈ D, fld S (kid P e.1.1 e.1.2) = e.2 + 1) →
      ((D.filter (fun q => q.1.1 != s)).map (fun q => q.2)).filter p =
        (List.range D.length).reverse.filterMap (fun d =>
          match P.order[d]? with
          | none => none
          | some sv =>
            if sv.1 = s then none
            else
              let f := fld S (kid P sv.1 sv.2)
              if f = 0 then none
              else if p (f - 1) then some (f - 1) else none)
  | [], _, _ => by simp
  | x :: D', hk, hf => by
    have hsv : P.order[D'.length]? = some x.1 := by
      have h1 := congrArg (fun l : List (ℕ × ℕ) => l[D'.length]?) hk
      simp [List.reverse_cons, List.getElem?_take_of_succ] at h1
      exact h1.symm
    have hk' : D'.reverse.map Prod.fst = P.order.take D'.length := by
      have e1 : (x :: D').reverse.map Prod.fst = D'.reverse.map Prod.fst ++ [x.1] := by
        simp [List.reverse_cons]
      have e2 : P.order.take (x :: D').length = P.order.take D'.length ++ [x.1] := by
        rw [List.length_cons, List.take_succ, hsv]
        simp
      rw [e1, e2] at hk
      exact List.append_cancel_right hk
    have hf' : ∀ e ∈ D', fld S (kid P e.1.1 e.1.2) = e.2 + 1 :=
      fun e he => hf e (List.mem_cons_of_mem _ he)
    have hfx : fld S (kid P x.1.1 x.1.2) = x.2 + 1 := hf x List.mem_cons_self
    have hIH := sec_claim P S s p D' hk' hf'
    rw [List.length_cons, List.range_succ, List.reverse_append, List.filterMap_append, ← hIH]
    by_cases hs : x.1.1 = s
    · simp [hs, hsv]
    · by_cases hpx : p x.2
      · simp [hs, hpx, hsv, hfx]
      · simp [hs, hpx, hsv, hfx]

/-- The bitmask candidates equal the list candidates, under the invariant. -/
theorem candsB_eq {P : Pair} (h : PairOK P) {D : State} {S U1 U2 : ℕ} (hI : Inv P D S U1 U2)
    {s : ℕ} (hs : s = 1 ∨ s = 2) :
    candsB P S U1 U2 s D.length = cands P (D ++ initState P) s D.length := by
  have hbool : ∀ (a b : Bool), (a = true ↔ b = true) → (!a) = (!b) := by
    intro a b hab
    cases a <;> cases b <;> simp_all
  have hiff : ∀ j, hasBit (if s = 1 then U1 else U2) j = true ↔
      j ∈ usedBy (D ++ initState P) s := by
    intro j
    rcases hs with rfl | rfl
    · simpa using hI.hu1 j
    · simpa using hI.hu2 j
  unfold candsB cands
  dsimp only
  congr 1
  congr 1
  · apply List.filter_congr
    intro j _
    apply hbool
    rw [hiff j, List.contains_iff_mem]
  · -- the second segment
    have hinit : (((initState P).filter (fun q => q.1.1 != s)).map (fun q => q.2)).filter
        (fun ℓ => decide (P.L ≤ ℓ) && !(usedBy (D ++ initState P) s).contains ℓ) = [] := by
      rw [List.filter_eq_nil_iff]
      intro ℓ hℓ hp
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hℓ
      have hlt : e.2 < P.L := by
        have := bnd_init h e (List.mem_filter.1 he).1
        simpa using this
      have hnl : ¬ P.L ≤ e.2 := Nat.not_le.2 hlt
      simp [hnl] at hp
    rw [List.filter_append, List.map_append, List.filter_append, hinit, List.append_nil]
    have hfld : ∀ e ∈ D, fld S (kid P e.1.1 e.1.2) = e.2 + 1 := by
      intro e he
      rw [hI.hfld e.1.1 e.1.2 (hI.hvalid e he)]
      have hmem : (e.1, e.2) ∈ D ++ initState P := by
        rw [Prod.mk.eta]
        exact List.mem_append.2 (Or.inl he)
      rw [lkp_some_of_mem _ _ _ hI.hnd hmem]
      rfl
    have hp2 : (fun ℓ => decide (P.L ≤ ℓ) && !(usedBy (D ++ initState P) s).contains ℓ) =
        (fun ℓ => decide (P.L ≤ ℓ) && !hasBit (if s = 1 then U1 else U2) ℓ) := by
      funext ℓ
      congr 1
      apply hbool
      rw [List.contains_iff_mem, hiff ℓ]
    rw [hp2]
    exact (sec_claim P S s (fun ℓ => decide (P.L ≤ ℓ) && !hasBit (if s = 1 then U1 else U2) ℓ)
      D hI.hkeys hfld).symm

end Erdos64.Planar.HK.S3.Tree
