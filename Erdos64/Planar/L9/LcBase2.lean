/-
Erdős Problem 64 for cubic planar graphs: LcSound, part 2b (agent R3P, 2026-12-11): the packed root state of `lmPrep`
satisfies the class invariant `SInv`.
-/
module

public import Erdos64.Planar.L9.LcBase

/-!
# The root state

* `toPS_sinv`: a list state with `LSInv` packs to a state with `SInv`; `fnd_toPS`: its classes are the
  representatives.
* `foldl_st_same`: the status fold of `lmPrep` keeps the representatives, masks and f-fields.
* `base_sinv`: `lmPrep m = some pre` gives `SInv Rl (toPS pre.st)` (with `lmWX`, `lmWB`).
-/

@[expose] public section

namespace Erdos64.Planar.L9

open SimpleGraph Erdos64.Planar

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {H : HK.HKData G} {m : LModel} {Rl : LmReal H m}

theorem mem_bound {l : List ℕ} {B : ℕ} (h : ∀ x < l.length, l.getD x 0 < B) : ∀ v ∈ l, v < B := by
  intro v hv
  obtain ⟨x, hx, rfl⟩ := List.mem_iff_getElem.1 hv
  have := h x hx
  rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hx] at this

theorem LSInv.par_eq {st : LS} (h : LSInv Rl st) (x : ℕ) : parOf (packL 7 st.rep) x = st.rep.getD x 0 := by
  unfold parOf
  apply pg_packL
  apply mem_bound
  intro y hy
  rw [h.len] at hy
  have := h.rep_lt y hy
  have h2 := h.nl
  have h128 : (2 : ℕ) ^ 7 = 128 := by norm_num
  rw [h128]
  omega

theorem LSInv.uf {st : LS} (h : LSInv Rl st) : UFInv (packL 7 st.rep) m.nl := by
  intro x hx
  refine ⟨by rw [h.par_eq]; exact h.rep_lt x hx, 1, ?_⟩
  simp only [Function.iterate_one]
  rw [h.par_eq, h.par_eq, h.rep_idem x hx]

theorem LSInv.fnd_eq {st : LS} (h : LSInv Rl st) {x : ℕ} (hx : x < m.nl) :
    fnd (toPS st) x = st.rep.getD x 0 := by
  have huf : UFInv (toPS st).par m.nl := h.uf
  rw [fnd_root huf (by have := h.nl; omega) hx]
  have hk : parOf (toPS st).par ((parOf (toPS st).par)^[1] x) = (parOf (toPS st).par)^[1] x := by
    show parOf (packL 7 st.rep) ((parOf (packL 7 st.rep))^[1] x) = (parOf (packL 7 st.rep))^[1] x
    simp only [Function.iterate_one]
    rw [h.par_eq, h.par_eq, h.rep_idem x hx]
  rw [rootOf_eq_iter huf hx hk]
  show (parOf (packL 7 st.rep))^[1] x = _
  simp only [Function.iterate_one]
  exact h.par_eq x

theorem LSInv.msk_eq {st : LS} (h : LSInv Rl st) (r : ℕ) : pg 16 (toPS st).msk r = st.fm.getD r 0 := by
  show pg 16 (packL 16 st.fm) r = _
  apply pg_packL
  apply mem_bound
  intro y _
  exact h.mskB y

theorem LSInv.fl_eq {st : LS} (h : LSInv Rl st) (r : ℕ) : pg 7 (toPS st).fl r = st.fl.getD r 0 := by
  show pg 7 (packL 7 st.fl) r = _
  apply pg_packL
  apply mem_bound
  intro y _
  exact h.flB y

/-- **The packed state of a sound list state is sound.** -/
theorem toPS_sinv {st : LS} (h : LSInv Rl st) : SInv Rl (toPS st) := by
  refine ⟨h.nl, h.uf, ?_, ?_, ?_⟩
  · intro x hx y hy hxy
    rw [h.fnd_eq hx, h.fnd_eq hy] at hxy
    rw [← h.cls x hx, ← h.cls y hy, hxy]
  · intro x hx i hbit
    rw [h.fnd_eq hx, h.msk_eq] at hbit
    obtain ⟨y, hy, hyc, hi, hyf⟩ := h.msk x hx i hbit
    exact ⟨y, hy, by rw [h.fnd_eq hy, h.fnd_eq hx, hyc], hi, hyf⟩
  · intro x hx hne
    rw [h.fnd_eq hx, h.fl_eq] at hne ⊢
    obtain ⟨y, hy, hyc, hyv, hyp⟩ := h.fl x hx hne
    exact ⟨y, hy, by rw [h.fnd_eq hy, hyc], hyv, hyp⟩

/-- The list invariant depends only on the representatives, masks and f-fields. -/
theorem LSInv.of_eq {st st' : LS} (h : LSInv Rl st) (h1 : st'.rep = st.rep) (h2 : st'.fm = st.fm)
    (h3 : st'.fl = st.fl) : LSInv Rl st' := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ := h
  rw [← h1, ← h2, ← h3] at *
  exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩

/-- **The status fold keeps the representatives, masks and f-fields.** -/
theorem foldl_st_same {β : Type} (f : Option (LS × β) → ℕ × ℕ → Option (LS × β))
    (hf : ∀ acc p, f acc p = none ∨ ∃ st u st' u', acc = some (st, u) ∧ f acc p = some (st', u') ∧
      st'.rep = st.rep ∧ st'.fm = st.fm ∧ st'.fl = st.fl) :
    ∀ (l : List (ℕ × ℕ)) (acc : Option (LS × β)) (st1 : LS) (u1 : β), l.foldl f acc = some (st1, u1) →
      ∃ st u, acc = some (st, u) ∧ st1.rep = st.rep ∧ st1.fm = st.fm ∧ st1.fl = st.fl
  | [], acc, st1, u1, h => ⟨st1, u1, h, rfl, rfl, rfl⟩
  | p :: l, acc, st1, u1, h => by
    rw [List.foldl_cons] at h
    obtain ⟨st2, u2, h2, e1, e2, e3⟩ := foldl_st_same f hf l (f acc p) st1 u1 h
    rcases hf acc p with hn | ⟨st, u, st', u', hacc, hfa, f1, f2, f3⟩
    · rw [hn] at h2
      cases h2
    · rw [hfa] at h2
      cases h2
      exact ⟨st, u, hacc, e1.trans f1, e2.trans f2, e3.trans f3⟩

/-- **The root state of `lmPrep` is sound.** -/
theorem base_sinv (Rl : LmReal H m) (hwx : lmWX m = true) (hwb : lmWB m = true) {pre : Prep}
    (hp : lmPrep m = some pre) : SInv Rl (toPS pre.st) := by
  unfold lmPrep at hp
  split at hp
  · cases hp
  · rename_i st0 hst0
    have h0 : LSInv Rl st0 := mergeAll_inv Rl hwb m.forced (initLS m) st0 (fun p hp => hp)
      (initLS_inv Rl hwx) hst0
    dsimp only at hp
    split at hp
    · cases hp
    · rename_i st1 unc hfold
      split_ifs at hp
      cases hp
      have hsame := foldl_st_same _ ?_ _ _ _ _ hfold
      · obtain ⟨st, u, hacc, e1, e2, e3⟩ := hsame
        cases hacc
        exact toPS_sinv (h0.of_eq e1 e2 e3)
      · intro acc q
        rcases acc with _ | ⟨st, u⟩
        · exact Or.inl rfl
        · dsimp only
          split_ifs
          · exact Or.inr ⟨st, u, _, u, rfl, rfl, rfl, rfl, rfl⟩
          · exact Or.inl rfl
          · exact Or.inl rfl
          · exact Or.inr ⟨st, u, _, u, rfl, rfl, rfl, rfl, rfl⟩
          · exact Or.inr ⟨st, u, st, _, rfl, rfl, rfl, rfl, rfl⟩

end Erdos64.Planar.L9

end

#print axioms Erdos64.Planar.L9.toPS_sinv
#print axioms Erdos64.Planar.L9.base_sinv
