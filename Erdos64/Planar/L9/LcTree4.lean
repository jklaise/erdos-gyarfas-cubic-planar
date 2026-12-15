/-
Erdős Problem 64 for cubic planar graphs: LcSound, the tree induction with the r = 4 condition (agent R3P,
2026-12-11). As `LcTree.tree_sound`, but the leaf property (B) for t6 is only needed for r = 4 leaves that name an
f-label, and the certificate carries `lcF4`.
-/
module

public import Erdos64.Planar.L9.LcTree
public import Erdos64.Planar.L9.LcF4

/-!
# The tree induction with `lcF4`

* `lcF4L_get`: `lcF4L` gives `lcF4` for every kid.
* `lcF4_t6`: the condition at a t6 leaf.
* `tree_sound4`, `lcRefuted_false4`.
-/

@[expose] public section

namespace Erdos64.Planar.L9

theorem lcF4L_get {m : LModel} : ∀ {cs : List LC}, lcF4L m cs = true → ∀ t (ht : t < cs.length), lcF4 m cs[t] = true
  | [], _, t, ht => absurd ht (by simp)
  | c :: cs, h, t, ht => by
    rw [lcF4L_cons, Bool.and_eq_true] at h
    cases t with
    | zero => exact h.1
    | succ t => exact lcF4L_get h.2 t (by simpa using ht)

theorem lcF4_t6 {m : LModel} {r : ℕ} {vs d : List ℕ} (h : lcF4 m (LC.t6 r vs d) = true) :
    r = 4 → (vs.any fun x => m.fpos.any fun p => p.1 == x) = true := by
  intro hr
  rw [lcF4, hr] at h
  simpa using h

/-- **The tree induction with the r = 4 condition.** -/
theorem tree_sound4 {m : LModel} {pre : Prep} (Inv : Nat → PS → Prop)
    (hA : ∀ k s, Inv k s → k < m.order.length → ∃ o ∈ optsOf m pre s k,
      (∀ code d, chkOneLC m pre k s o (LC.fm code d) = false) ∧ Inv (k + 1) (nextPS m s k o))
    (hB : ∀ k s, Inv k s → m.order.length ≤ k →
      (∀ cyc ed, t7Ok m s cyc ed = false) ∧ (∀ v ws ed, t3Ok m s v ws ed = false) ∧
        (∀ r vs d, (r = 4 → (vs.any fun x => m.fpos.any fun p => p.1 == x) = true) → t6Ok m s r vs d = false))
    (hC : ∀ k s, Inv k s → witPruneP m pre s k = false) :
    ∀ n k s c, m.order.length + 1 - k ≤ n → Inv k s → lcF4 m c = true → chkLC m pre k s c = true → False := by
  intro n
  induction n with
  | zero =>
    intro k s c hn hI hf hc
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
      rw [(hB k s hI hc.1).2.2 r vs d (lcF4_t6 hf)] at hc
      exact absurd hc.2 (by simp)
    | pr =>
      simp only [chkLC] at hc
      rw [hC k s hI] at hc
      exact absurd hc (by simp)
  | succ n ih =>
    intro k s c hn hI hf hc
    cases c with
    | node ch =>
      simp only [chkLC, Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨hk, hkids⟩ := hc
      obtain ⟨o, ho, hfail, hnext⟩ := hA k s hI hk
      obtain ⟨t, ht, hto⟩ := List.getElem_of_mem ho
      obtain ⟨ht', hone⟩ := chkKidsLC_get hkids t ht
      rw [hto] at hone
      have hft : lcF4 m ch[t] = true := lcF4L_get (by rw [← lcF4_node]; exact hf) t ht'
      by_cases hfm : ∃ code d, ch[t] = LC.fm code d
      · obtain ⟨code, d, hcd⟩ := hfm
        rw [hcd, hfail code d] at hone
        exact absurd hone (by simp)
      · push_neg at hfm
        rw [chkOneLC_nonfm o _ hfm] at hone
        exact ih (k + 1) _ _ (by omega) hnext hft hone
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
      rw [(hB k s hI hc.1).2.2 r vs d (lcF4_t6 hf)] at hc
      exact absurd hc.2 (by simp)
    | pr =>
      simp only [chkLC] at hc
      rw [hC k s hI] at hc
      exact absurd hc (by simp)

/-- **The certificate at the root, with the r = 4 condition.** -/
theorem lcRefuted_false4 {m : LModel} {c : LC} (Inv : Nat → PS → Prop)
    (h0 : ∀ pre, lmPrep m = some pre → Inv 0 (toPS pre.st))
    (hA : ∀ pre, lmPrep m = some pre → ∀ k s, Inv k s → k < m.order.length → ∃ o ∈ optsOf m pre s k,
      (∀ code d, chkOneLC m pre k s o (LC.fm code d) = false) ∧ Inv (k + 1) (nextPS m s k o))
    (hB : ∀ k s, Inv k s → m.order.length ≤ k →
      (∀ cyc ed, t7Ok m s cyc ed = false) ∧ (∀ v ws ed, t3Ok m s v ws ed = false) ∧
        (∀ r vs d, (r = 4 → (vs.any fun x => m.fpos.any fun p => p.1 == x) = true) → t6Ok m s r vs d = false))
    (hC : ∀ pre, lmPrep m = some pre → ∀ k s, Inv k s → witPruneP m pre s k = false)
    (hf : lcF4 m c = true) (h : lcRefuted m c = true) : False := by
  unfold lcRefuted at h
  rcases hp : lmPrep m with _ | pre
  · rw [hp] at h
    exact absurd h (by simp)
  · rw [hp] at h
    exact tree_sound4 Inv (hA pre hp) hB (hC pre hp) _ 0 _ c le_rfl (h0 pre hp) hf h

end Erdos64.Planar.L9

end

#print axioms Erdos64.Planar.L9.tree_sound4
#print axioms Erdos64.Planar.L9.lcRefuted_false4
