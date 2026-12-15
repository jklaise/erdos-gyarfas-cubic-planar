/-
Erdős Problem 64 for cubic planar graphs: LcSound, the extra node facts (agent R3P, 2026-12-11): base classes stay
merged, and the converse mask and f-entry facts; kept by true identifications and by the steps that do not touch
the classes.
-/
module

public import Erdos64.Planar.L9.LcInvX1
public import Erdos64.Planar.L9.LcFreeT2

/-!
# The extra node facts

* `XInv m pre s`: labels in one base class are in one class; the class of a label on face `i` has bit `i`; the class
  of an f-label has a non-zero f-entry.
* `xinv_root`, `xinv_same` (same parents, masks and f-entries), `xinv_umerge`.
-/

@[expose] public section

namespace Erdos64.Planar.L9

open SimpleGraph Erdos64.Planar

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {H : HK.HKData G} {m : LModel}

/-- **The extra node facts.** -/
structure XInv (m : LModel) (pre : Prep) (s : PS) : Prop where
  base : ∀ x < m.nl, ∀ y < m.nl, gR pre.st x = gR pre.st y → fnd s x = fnd s y
  mskC : ∀ i < m.faces.length, ∀ x ∈ m.faces.getD i [], (pg 16 s.msk (fnd s x)).testBit i = true
  flC : ∀ x p, (x, p) ∈ m.fpos → pg 7 s.fl (fnd s x) ≠ 0

theorem fnd_of_par {s s' : PS} (h : s'.par = s.par) (x : ℕ) : fnd s' x = fnd s x := by
  unfold fnd
  rw [h]

/-- Steps that keep parents, masks and f-entries keep the facts. -/
theorem xinv_same {pre : Prep} {s s' : PS} (h : XInv m pre s) (hpar : s'.par = s.par) (hmsk : s'.msk = s.msk)
    (hfl : s'.fl = s.fl) : XInv m pre s' := by
  refine ⟨fun x hx y hy hxy => ?_, fun i hi x hx => ?_, fun x p hxp => ?_⟩
  · rw [fnd_of_par hpar, fnd_of_par hpar]
    exact h.base x hx y hy hxy
  · rw [fnd_of_par hpar, hmsk]
    exact h.mskC i hi x hx
  · rw [fnd_of_par hpar, hfl]
    exact h.flC x p hxp

theorem xinv_setNon {pre : Prep} {s : PS} (h : XInv m pre s) (p : ℕ × ℕ) : XInv m pre (setNon s p) :=
  xinv_same h rfl rfl rfl

theorem xinv_chordPre {pre : Prep} {s : PS} (h : XInv m pre s) (p : ℕ × ℕ) (ab : (ℕ × ℕ) × (ℕ × ℕ)) :
    XInv m pre (chordPre m s p ab) :=
  xinv_same h rfl rfl rfl

/-- **A true identification keeps the facts** (only the class structure of `s` is used). -/
theorem xinv_umerge (hwb : lmWB m = true) {Rl : LmReal H m} {pre : Prep} {s : PS} (hs : SInv Rl s)
    (h : XInv m pre s) {a b : ℕ} (ha : a < m.nl) (hb : b < m.nl) : XInv m pre (umerge s a b) := by
  have hN : m.nl ≤ 128 := by have := hs.nl; omega
  by_cases hab : fnd s a = fnd s b
  · rw [umerge_self hab]
    exact h
  obtain ⟨-, hf⟩ := fnd_umerge hs.uf hN ha hb
  have hor : pg 16 s.msk (fnd s a) ||| pg 16 s.msk (fnd s b) < 2 ^ 16 :=
    Nat.or_lt_two_pow (pg_lt _ _ _) (pg_lt _ _ _)
  have hflv : (if pg 7 s.fl (fnd s a) != 0 then pg 7 s.fl (fnd s a) else pg 7 s.fl (fnd s b)) < 2 ^ 7 := by
    split_ifs
    · exact pg_lt _ _ _
    · exact pg_lt _ _ _
  refine ⟨fun x hx y hy hxy => fnd_umerge_eq hs.uf hN ha hb hx hy (h.base x hx y hy hxy), fun i hi x hx => ?_,
    fun x p hxp => ?_⟩
  · have hxl := lab_lt hwb hx
    have h0 := h.mskC i hi x hx
    rw [umerge_msk, if_neg hab, hf x hxl]
    by_cases hxb : fnd s x = fnd s b
    · rw [if_pos hxb, pg_ps_self _ _ hor, Nat.testBit_or]
      rw [hxb] at h0
      rw [h0, Bool.or_true]
    · rw [if_neg hxb]
      by_cases hxa : fnd s x = fnd s a
      · rw [hxa, pg_ps_self _ _ hor, Nat.testBit_or]
        rw [hxa] at h0
        rw [h0, Bool.true_or]
      · rw [pg_ps_ne _ hor hxa]
        exact h0
  · have hxl := fpos_lt hwb hxp
    have h0 := h.flC x p hxp
    rw [umerge_fl, if_neg hab, hf x hxl]
    by_cases hxb : fnd s x = fnd s b
    · rw [if_pos hxb, pg_ps_self _ _ hflv]
      rw [hxb] at h0
      split_ifs with hfa
      · simpa using hfa
      · exact h0
    · rw [if_neg hxb]
      by_cases hxa : fnd s x = fnd s a
      · rw [hxa, pg_ps_self _ _ hflv]
        rw [hxa] at h0
        rw [if_pos (by simpa using h0)]
        exact h0
      · rw [pg_ps_ne _ hflv hxa]
        exact h0

/-- **The facts at the root.** -/
theorem xinv_root (Rl : LmReal H m) (hwx : lmWX m = true) (hwb : lmWB m = true) {pre : Prep}
    (hp : lmPrep m = some pre) : XInv m pre (toPS pre.st) := by
  obtain ⟨st0, unc, hst0, hfold, -, -⟩ := prep_spec hp
  have h0 : LSInv Rl st0 :=
    mergeAll_inv Rl hwb m.forced (initLS m) st0 (fun p hp => hp) (initLS_inv Rl hwx) hst0
  have hc0 : LSC m st0 :=
    lsc_mergeAll hwb Rl m.forced (initLS m) st0 (fun p hp => hp) (initLS_inv Rl hwx) (initLS_lsc hwb) hst0
  have hsame := foldl_st_same (stepF m) ?_ (prsOf m) (some (st0, [])) pre.st unc hfold
  · obtain ⟨st, u, hacc, e1, e2, e3⟩ := hsame
    simp only [Option.some.injEq, Prod.mk.injEq] at hacc
    obtain ⟨rfl, rfl⟩ := hacc
    have h1 : LSInv Rl pre.st := h0.of_eq e1 e2 e3
    have hc1 : LSC m pre.st := hc0.of_eq e1 e2 e3
    refine ⟨fun x hx y hy hxy => ?_, fun i hi x hx => ?_, fun x p hxp => ?_⟩
    · rw [h1.fnd_eq hx, h1.fnd_eq hy]
      rw [gR_eq (by rw [h1.len]; exact hx), gR_eq (by rw [h1.len]; exact hy)] at hxy
      exact hxy
    · rw [h1.fnd_eq (lab_lt hwb hx), h1.msk_eq]
      exact hc1.mskC i hi x hx
    · rw [h1.fnd_eq (fpos_lt hwb hxp), h1.fl_eq]
      exact hc1.flC x p hxp
  · intro acc q
    rcases acc with _ | ⟨st, u⟩
    · exact Or.inl rfl
    · rcases hs : stepF m (some (st, u)) q with _ | ⟨st', u'⟩
      · exact Or.inl rfl
      · rcases stepF_cases hs with ⟨_, _, _, _, _, hst, -⟩ | ⟨_, _, hst, -⟩ | ⟨_, hst, -⟩
        all_goals (right; exact ⟨st, u, st', u', rfl, rfl, by rw [hst], by rw [hst], by rw [hst]⟩)

end Erdos64.Planar.L9

end

#print axioms Erdos64.Planar.L9.xinv_umerge
#print axioms Erdos64.Planar.L9.xinv_root
