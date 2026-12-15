/-
Erdős Problem 64 for cubic planar graphs: LcSound, part 1 (agent R3P, 2026-12-11): the class invariant of the
certificate states along the true path and its preservation by the state steps.
-/
module

public import Erdos64.Planar.L9.LcUF
public import Erdos64.Planar.L9.LmReal

/-!
# The class invariant `SInv`

For a realisation `Rl` of the model `m` and a state `s`:
* `uf`: the parent field is a union-find structure on the labels (`UFInv`), fewer than 128 labels;
* `cls`: labels of one class have one image under `psi`;
* `msk`: a mask bit `i` at the root of a class names a face `i` that carries a member of the class;
* `fl`: a nonzero f-field at the root of a class is `y + 1` for an f-label `y` of the class.
`sinv_setNon`, `sinv_chordPre`: kept by the relation steps; `sinv_umerge`: kept by the identification of two labels
with one image; `sinv_chordPost`: kept by a chord whose identified ends have equal images.
-/

@[expose] public section

namespace Erdos64.Planar.L9

open SimpleGraph Erdos64.Planar

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **The class invariant** of a state. -/
structure SInv {H : HK.HKData G} {m : LModel} (Rl : LmReal H m) (s : PS) : Prop where
  nl : m.nl < 128
  uf : UFInv s.par m.nl
  cls : ∀ x < m.nl, ∀ y < m.nl, fnd s x = fnd s y → Rl.psi x = Rl.psi y
  msk : ∀ x < m.nl, ∀ i, (pg 16 s.msk (fnd s x)).testBit i = true →
    ∃ y < m.nl, fnd s y = fnd s x ∧ i < m.faces.length ∧ y ∈ m.faces.getD i []
  fl : ∀ x < m.nl, pg 7 s.fl (fnd s x) ≠ 0 →
    ∃ y < m.nl, fnd s y = fnd s x ∧ pg 7 s.fl (fnd s x) = y + 1 ∧ ∃ p, (y, p) ∈ m.fpos

variable {H : HK.HKData G} {m : LModel} (Rl : LmReal H m)

theorem SInv.fnd_lt {Rl : LmReal H m} {s : PS} (h : SInv Rl s) {x : ℕ} (hx : x < m.nl) : fnd s x < m.nl := by
  rw [fnd_root h.uf (by have := h.nl; omega) hx]
  exact rootOf_lt h.uf hx

theorem sinv_setNon {s : PS} (h : SInv Rl s) (p : ℕ × ℕ) : SInv Rl (setNon s p) :=
  ⟨h.nl, h.uf, h.cls, h.msk, h.fl⟩

theorem sinv_chordPre {s : PS} (h : SInv Rl s) (p : ℕ × ℕ) (ab : (ℕ × ℕ) × (ℕ × ℕ)) :
    SInv Rl (chordPre m s p ab) :=
  ⟨h.nl, h.uf, h.cls, h.msk, h.fl⟩

theorem umerge_self {s : PS} {a b : ℕ} (hab : fnd s a = fnd s b) : umerge s a b = s := by
  unfold umerge
  dsimp only
  rw [if_pos (by simp [hab])]

/-- **Identifying two labels with one image keeps the invariant.** -/
theorem sinv_umerge {s : PS} (h : SInv Rl s) {a b : ℕ} (ha : a < m.nl) (hb : b < m.nl)
    (hpsi : Rl.psi a = Rl.psi b) : SInv Rl (umerge s a b) := by
  by_cases hab : fnd s a = fnd s b
  · rw [umerge_self hab]
    exact h
  have hN : m.nl ≤ 128 := by have := h.nl; omega
  obtain ⟨huf, hf⟩ := fnd_umerge h.uf hN ha hb
  have hmsk := umerge_msk s a b
  have hfl := umerge_fl s a b
  rw [if_neg hab] at hmsk hfl
  -- the new root of a label
  have hnew : ∀ x < m.nl, fnd (umerge s a b) x = fnd s a ↔ (fnd s x = fnd s a ∨ fnd s x = fnd s b) := by
    intro x hx
    rw [hf x hx]
    by_cases hxb : fnd s x = fnd s b
    · simp [hxb]
    · simp [hxb]
  have hold : ∀ x < m.nl, fnd (umerge s a b) x ≠ fnd s a → fnd (umerge s a b) x = fnd s x := by
    intro x hx hne
    rw [hf x hx] at hne ⊢
    by_cases hxb : fnd s x = fnd s b
    · rw [if_pos hxb] at hne
      exact absurd rfl hne
    · rw [if_neg hxb]
  refine ⟨h.nl, huf, ?_, ?_, ?_⟩
  · -- one image per class
    intro x hx y hy hxy
    rw [hf x hx, hf y hy] at hxy
    by_cases hxb : fnd s x = fnd s b <;> by_cases hyb : fnd s y = fnd s b
    · exact (h.cls x hx b hb hxb).trans (h.cls b hb y hy hyb.symm)
    · rw [if_pos hxb, if_neg hyb] at hxy
      exact (h.cls x hx b hb hxb).trans (hpsi.symm.trans (h.cls a ha y hy hxy))
    · rw [if_neg hxb, if_pos hyb] at hxy
      exact (h.cls x hx a ha hxy).trans (hpsi.trans (h.cls b hb y hy hyb.symm))
    · rw [if_neg hxb, if_neg hyb] at hxy
      exact h.cls x hx y hy hxy
  · -- masks
    intro x hx i hbit
    rw [hmsk] at hbit
    by_cases hr : fnd (umerge s a b) x = fnd s a
    · rw [hr, pg_ps_self _ _ (Nat.or_lt_two_pow (pg_lt _ _ _) (pg_lt _ _ _)), Nat.testBit_or,
        Bool.or_eq_true] at hbit
      rcases hbit with hbit | hbit
      · obtain ⟨y, hy, hyc, hi, hyf⟩ := h.msk a ha i hbit
        refine ⟨y, hy, ?_, hi, hyf⟩
        rw [hr]
        exact (hnew y hy).2 (Or.inl hyc)
      · obtain ⟨y, hy, hyc, hi, hyf⟩ := h.msk b hb i hbit
        refine ⟨y, hy, ?_, hi, hyf⟩
        rw [hr]
        exact (hnew y hy).2 (Or.inr hyc)
    · have hx' := hold x hx hr
      have hxn : ¬ (fnd s x = fnd s a ∨ fnd s x = fnd s b) := fun hc => hr ((hnew x hx).2 hc)
      have hra : fnd s x ≠ fnd s a := fun e => hxn (Or.inl e)
      rw [hx'] at hbit ⊢
      rw [pg_ps_ne _ (Nat.or_lt_two_pow (pg_lt _ _ _) (pg_lt _ _ _)) hra] at hbit
      obtain ⟨y, hy, hyc, hi, hyf⟩ := h.msk x hx i hbit
      refine ⟨y, hy, ?_, hi, hyf⟩
      have hyr : fnd (umerge s a b) y ≠ fnd s a := by
        intro hc
        apply hxn
        rw [← hyc]
        exact (hnew y hy).1 hc
      rw [hold y hy hyr, hyc]
  · -- f-labels
    intro x hx hnz
    rw [hfl] at hnz ⊢
    have hv : (if (pg 7 s.fl (fnd s a) != 0) = true then pg 7 s.fl (fnd s a) else pg 7 s.fl (fnd s b)) < 2 ^ 7 := by
      split_ifs
      · exact pg_lt _ _ _
      · exact pg_lt _ _ _
    by_cases hr : fnd (umerge s a b) x = fnd s a
    · rw [hr, pg_ps_self _ _ hv] at hnz ⊢
      by_cases hfa : (pg 7 s.fl (fnd s a) != 0) = true
      · rw [if_pos hfa] at hnz ⊢
        obtain ⟨y, hy, hyc, hyv, hyp⟩ := h.fl a ha hnz
        exact ⟨y, hy, (hnew y hy).2 (Or.inl hyc), hyv, hyp⟩
      · rw [if_neg hfa] at hnz ⊢
        obtain ⟨y, hy, hyc, hyv, hyp⟩ := h.fl b hb hnz
        exact ⟨y, hy, (hnew y hy).2 (Or.inr hyc), hyv, hyp⟩
    · have hx' := hold x hx hr
      have hxn : ¬ (fnd s x = fnd s a ∨ fnd s x = fnd s b) := fun hc => hr ((hnew x hx).2 hc)
      have hra : fnd s x ≠ fnd s a := fun e => hxn (Or.inl e)
      rw [hx'] at hnz ⊢
      rw [pg_ps_ne _ hv hra] at hnz ⊢
      obtain ⟨y, hy, hyc, hyv, hyp⟩ := h.fl x hx hnz
      refine ⟨y, hy, ?_, hyv, hyp⟩
      have hyr : fnd (umerge s a b) y ≠ fnd s a := by
        intro hc
        apply hxn
        rw [← hyc]
        exact (hnew y hy).1 hc
      rw [hold y hy hyr, hyc]

/-- **A chord whose identified ends have equal images keeps the invariant.** -/
theorem sinv_chordPost {s : PS} (h : SInv Rl s) {ab : (ℕ × ℕ) × (ℕ × ℕ)}
    (h0 : ab.1.1 < m.nl) (h1 : ab.2.1 < m.nl) (h2 : ab.1.2 < m.nl) (h3 : ab.2.2 < m.nl)
    (e0 : Rl.psi ab.1.1 = Rl.psi ab.2.1) (e1 : Rl.psi ab.1.2 = Rl.psi ab.2.2) : SInv Rl (chordPost s ab) :=
  sinv_umerge Rl (sinv_umerge Rl h h0 h1 e0) h2 h3 e1

end Erdos64.Planar.L9

end

#print axioms Erdos64.Planar.L9.sinv_umerge
#print axioms Erdos64.Planar.L9.sinv_chordPost
