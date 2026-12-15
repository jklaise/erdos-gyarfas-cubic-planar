/-
Erdős Problem 64 for cubic planar graphs: LcSound, the tree induction (agent R3P, 2026-12-11). A certificate check
that holds contradicts any invariant along which (A) some option survives at every node, (B) no leaf check holds at a
complete node, and (C) the witness prune fails.
-/
module

public import Erdos64.Planar.L9.LcSplit

/-!
# The tree induction

* `nextPS m s k o`: the state after the option `o` at node `k`.
* `chkKidsLC_get`: a kid check that holds gives the check of each kid against its option.
* `chkOneLC_nonfm`: for a kid that is no failure witness, the check is the subtree check at the next state.
* `tree_sound`: with an invariant `Inv` and the three properties (A), (B), (C), no certificate check holds.
-/

@[expose] public section

namespace Erdos64.Planar.L9

/-- The state after the option `o` at node `k`. -/
def nextPS (m : LModel) (s : PS) (k : Nat) : Option ((Nat × Nat) × (Nat × Nat)) → PS
  | none => setNon s (m.order.getD k (0, 0))
  | some ab => chordPost (chordPre m s (m.order.getD k (0, 0)) ab) ab

theorem chkKidsLC_get {m : LModel} {pre : Prep} {k : Nat} {s : PS} :
    ∀ {os : List (Option ((Nat × Nat) × (Nat × Nat)))} {cs : List LC}, chkKidsLC m pre k s os cs = true →
      ∀ t (ht : t < os.length), ∃ ht' : t < cs.length, chkOneLC m pre k s os[t] cs[t] = true
  | [], _, _, t, ht => absurd ht (by simp)
  | o :: os, [], h, t, _ => by cases o <;> simp [chkKidsLC] at h
  | o :: os, c :: cs, h, t, ht => by
    rw [chkKidsLC_cons, Bool.and_eq_true] at h
    cases t with
    | zero => exact ⟨by simp, h.1⟩
    | succ t =>
      obtain ⟨h1, h2⟩ := chkKidsLC_get h.2 t (by simpa using ht)
      exact ⟨by simpa using h1, h2⟩

theorem chkOneLC_nonfm {m : LModel} {pre : Prep} {k : Nat} {s : PS} (o : Option ((Nat × Nat) × (Nat × Nat)))
    (c : LC) (hc : ∀ code d, c ≠ LC.fm code d) :
    chkOneLC m pre k s o c = chkLC m pre (k + 1) (nextPS m s k o) c := by
  cases o <;> cases c <;> first | rfl | exact absurd rfl (hc _ _)

/-- **The tree induction.** -/
theorem tree_sound {m : LModel} {pre : Prep} (Inv : Nat → PS → Prop)
    (hA : ∀ k s, Inv k s → k < m.order.length → ∃ o ∈ optsOf m pre s k,
      (∀ code d, chkOneLC m pre k s o (LC.fm code d) = false) ∧ Inv (k + 1) (nextPS m s k o))
    (hB : ∀ k s, Inv k s → m.order.length ≤ k →
      (∀ cyc ed, t7Ok m s cyc ed = false) ∧ (∀ v ws ed, t3Ok m s v ws ed = false) ∧
        (∀ r vs d, t6Ok m s r vs d = false))
    (hC : ∀ k s, Inv k s → witPruneP m pre s k = false) :
    ∀ n k s c, m.order.length + 1 - k ≤ n → Inv k s → chkLC m pre k s c = true → False := by
  intro n
  induction n with
  | zero =>
    intro k s c hn hI hc
    cases c with
    | node ch =>
      simp only [chkLC, Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨hk, -⟩ := hc
      omega
    | fm code d => simp [chkLC] at hc
    | t7 cyc ed =>
      simp only [chkLC, Bool.and_eq_true, decide_eq_true_eq] at hc
      rw [(hB k s hI hc.1).1 cyc ed] at hc
      exact absurd hc.2 (by simp)
    | t3 v ws ed =>
      simp only [chkLC, Bool.and_eq_true, decide_eq_true_eq] at hc
      rw [(hB k s hI hc.1).2.1 v ws ed] at hc
      exact absurd hc.2 (by simp)
    | t6 r vs d =>
      simp only [chkLC, Bool.and_eq_true, decide_eq_true_eq] at hc
      rw [(hB k s hI hc.1).2.2 r vs d] at hc
      exact absurd hc.2 (by simp)
    | pr =>
      simp only [chkLC] at hc
      rw [hC k s hI] at hc
      exact absurd hc (by simp)
  | succ n ih =>
    intro k s c hn hI hc
    cases c with
    | node ch =>
      simp only [chkLC, Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨hk, hkids⟩ := hc
      obtain ⟨o, ho, hfail, hnext⟩ := hA k s hI hk
      obtain ⟨t, ht, hto⟩ := List.getElem_of_mem ho
      obtain ⟨ht', hone⟩ := chkKidsLC_get hkids t ht
      rw [hto] at hone
      by_cases hfm : ∃ code d, ch[t] = LC.fm code d
      · obtain ⟨code, d, hcd⟩ := hfm
        rw [hcd, hfail code d] at hone
        exact absurd hone (by simp)
      · push_neg at hfm
        rw [chkOneLC_nonfm o _ hfm] at hone
        exact ih (k + 1) _ _ (by omega) hnext hone
    | fm code d => simp [chkLC] at hc
    | t7 cyc ed =>
      simp only [chkLC, Bool.and_eq_true, decide_eq_true_eq] at hc
      rw [(hB k s hI hc.1).1 cyc ed] at hc
      exact absurd hc.2 (by simp)
    | t3 v ws ed =>
      simp only [chkLC, Bool.and_eq_true, decide_eq_true_eq] at hc
      rw [(hB k s hI hc.1).2.1 v ws ed] at hc
      exact absurd hc.2 (by simp)
    | t6 r vs d =>
      simp only [chkLC, Bool.and_eq_true, decide_eq_true_eq] at hc
      rw [(hB k s hI hc.1).2.2 r vs d] at hc
      exact absurd hc.2 (by simp)
    | pr =>
      simp only [chkLC] at hc
      rw [hC k s hI] at hc
      exact absurd hc (by simp)

/-- **The certificate at the root.** -/
theorem lcRefuted_false {m : LModel} {c : LC} (Inv : Nat → PS → Prop)
    (h0 : ∀ pre, lmPrep m = some pre → Inv 0 (toPS pre.st))
    (hA : ∀ pre, lmPrep m = some pre → ∀ k s, Inv k s → k < m.order.length → ∃ o ∈ optsOf m pre s k,
      (∀ code d, chkOneLC m pre k s o (LC.fm code d) = false) ∧ Inv (k + 1) (nextPS m s k o))
    (hB : ∀ k s, Inv k s → m.order.length ≤ k →
      (∀ cyc ed, t7Ok m s cyc ed = false) ∧ (∀ v ws ed, t3Ok m s v ws ed = false) ∧
        (∀ r vs d, t6Ok m s r vs d = false))
    (hC : ∀ pre, lmPrep m = some pre → ∀ k s, Inv k s → witPruneP m pre s k = false)
    (h : lcRefuted m c = true) : False := by
  unfold lcRefuted at h
  rcases hp : lmPrep m with _ | pre
  · rw [hp] at h
    exact absurd h (by simp)
  · rw [hp] at h
    exact tree_sound Inv (hA pre hp) hB (hC pre hp) _ 0 _ c le_rfl (h0 pre hp) h

end Erdos64.Planar.L9

end

#print axioms Erdos64.Planar.L9.tree_sound
#print axioms Erdos64.Planar.L9.lcRefuted_false
