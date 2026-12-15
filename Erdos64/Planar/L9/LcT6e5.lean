/-
Erdős Problem 64 for cubic planar graphs: LcSound, the f rule r = 4 of closed cycles (agent R3P, 2026-12-11): when
the cycle has an f-class, the cycle face meets `f` in exactly the two ends of one edge of both; both are f-classes,
and that edge is the one cycle edge between f-classes at consecutive positions.
-/
module

public import Erdos64.Planar.L9.LcT6e4

/-!
# Closed cycles: rule r = 4

* `length_eq_two`, `length_eq_one`: lengths of nodup lists with known members.
* `t6_r4_false`: with an f-class on the cycle, rule r = 4 never holds.
-/

@[expose] public section

namespace Erdos64.Planar.L9

open SimpleGraph Erdos64.Planar

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {H : HK.HKData G} {m : LModel}

theorem length_eq_two {l : List ℕ} (hl : l.Nodup) {a b : ℕ} (hab : a ≠ b) (ha : a ∈ l) (hb : b ∈ l)
    (hall : ∀ x ∈ l, x = a ∨ x = b) : l.length = 2 := by
  have hsub : l ⊆ [a, b] := by
    intro x hx
    rcases hall x hx with e | e <;> simp [e]
  have h1 := List.Nodup.length_le_of_subset hl hsub
  have h2 := two_le_length_of ha hb hab
  simp at h1
  omega

theorem length_eq_one {l : List ℕ} (hl : l.Nodup) {a : ℕ} (ha : a ∈ l) (hall : ∀ x ∈ l, x = a) : l.length = 1 := by
  have hsub : l ⊆ [a] := by
    intro x hx
    rw [hall x hx]
    simp
  have h1 := List.Nodup.length_le_of_subset hl hsub
  have h2 : 0 < l.length := List.length_pos_of_mem ha
  simp at h1
  omega

theorem fposC_isSome {s : PS} {V : ℕ} : (fposC m s V).isSome = true ↔ pg 7 s.fl V ≠ 0 := by
  unfold fposC
  split_ifs with h <;> simp_all

theorem no_two_cycle {L a b : ℕ} (hL : 3 ≤ L) (ha : a < L) (hb : b < L) (h1 : (a + 1) % L = b)
    (h2 : (b + 1) % L = a) : False := by
  rcases Nat.lt_or_ge (a + 1) L with c1 | c1 <;> rcases Nat.lt_or_ge (b + 1) L with c2 | c2
  · rw [Nat.mod_eq_of_lt c1] at h1
    rw [Nat.mod_eq_of_lt c2] at h2
    omega
  · rw [Nat.mod_eq_of_lt c1] at h1
    rw [show b + 1 = L by omega, Nat.mod_self] at h2
    omega
  · rw [show a + 1 = L by omega, Nat.mod_self] at h1
    rw [Nat.mod_eq_of_lt c2] at h2
    omega
  · rw [show a + 1 = L by omega, Nat.mod_self] at h1
    rw [show b + 1 = L by omega, Nat.mod_self] at h2
    omega

/-- **Rule r = 4 never holds on a cycle with an f-class.** -/
theorem t6_r4_false (Rl : LmRealT H m) (hwf : lmWF m = true) (hwx : lmWX m = true) (hwb : lmWB m = true)
    {pre : Prep} {k : ℕ} {s : PS} (h : TInv Rl.toLmRealS.toLmReal k s) (hX : XInv m pre s)
    {Xs : List ℕ} {dU : G.Dart} (hS : ClosedSetup Rl.toLmRealS.toLmReal s Xs dU) (d : List ℕ) {t0 : ℕ}
    (ht0 : t0 < Xs.length) (hf0 : pg 7 s.fl (Xs.getD t0 0) ≠ 0) : t6Closed m s (leafEdges m s) 4 Xs d = false := by
  have hs := h.sinv
  have hK : m.K = 17 := (lmWF_parts hwf).1
  have hL : H.ρ.faceLen (H.ρ.face Rl.D) = 17 := by rw [Rl.hK, hK]
  set L := Xs.length with hLdef
  have hL3 := hS.len3
  have root : ∀ t < L, fnd s (Xs.getD t 0) = Xs.getD t 0 := fun t ht => fmem_root hwb hs (hS.fmem t ht)
  have lt : ∀ t < L, Xs.getD t 0 < m.nl := by
    intro t ht
    obtain ⟨i, hi, x, hx, hxe⟩ := hS.fmem t ht
    rw [← hxe]
    exact hs.fnd_lt (lab_lt hwb hx)
  -- an f-class is on f; f is not U
  have onF : ∀ t < L, pg 7 s.fl (Xs.getD t 0) ≠ 0 → Rl.psi (Xs.getD t 0) ∈ H.ρ.faceVerts (H.ρ.face Rl.D) := by
    intro t ht hf
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 (fposC_isSome.2 hf)
    obtain ⟨y, hy, e⟩ := fposC_spec Rl.toLmRealS.toLmReal hwf hs (lt t ht) (root t ht) hp
    rw [e]
    exact H.ρ.fvert_mem_faceVerts_ex Rl.D p
  have hFU : H.ρ.face Rl.D ≠ H.ρ.face dU := by
    have := hS.known t0 ht0 0 ⟨fun _ => hf0, fun h => absurd rfl h⟩
    unfold tagFace at this
    rwa [if_pos rfl] at this
  have onU : ∀ t < L, Rl.psi (Xs.getD t 0) ∈ H.ρ.faceVerts (H.ρ.face dU) :=
    fun t ht => (verts_of_faceEdge (hS.edge t ht)).1
  obtain ⟨a, b, hab, aF, aU, bF, bU, eF, eU, hall⟩ :=
    common_pair Rl.D dU hFU Rl.hnormf (onF t0 ht0 hf0) (onU t0 ht0)
  obtain ⟨ta, hta, rfl⟩ := hS.cover a aU
  obtain ⟨tb, htb, rfl⟩ := hS.cover b bU
  have fa : pg 7 s.fl (Xs.getD ta 0) ≠ 0 := fclass_of_on_f Rl hwf hwx hwb hs hX (hS.fmem ta hta) aF
  have fb : pg 7 s.fl (Xs.getD tb 0) ≠ 0 := fclass_of_on_f Rl hwf hwx hwb hs hX (hS.fmem tb htb) bF
  have hab' : ta ≠ tb := fun e => hab (by rw [e])
  -- the f-classes of the cycle are the classes of a and b
  have fcls : ∀ t < L, pg 7 s.fl (Xs.getD t 0) ≠ 0 → t = ta ∨ t = tb := by
    intro t ht hf
    rcases hall _ (onF t ht hf) (onU t ht) with e | e
    · exact Or.inl (hS.inj t ht ta hta e)
    · exact Or.inr (hS.inj t ht tb htb e)
  have hfv : (Xs.filter fun V => (fposC m s V).isSome).length = 2 := by
    refine length_eq_two (hS.nodup.filter _) (a := Xs.getD ta 0) (b := Xs.getD tb 0)
      (fun e => hab' (getD_inj_of_nodup hS.nodup hta htb e))
      (List.mem_filter.2 ⟨getD_mem_of_lt hta, fposC_isSome.2 fa⟩)
      (List.mem_filter.2 ⟨getD_mem_of_lt htb, fposC_isSome.2 fb⟩) ?_
    intro V hV
    obtain ⟨hV1, hV2⟩ := List.mem_filter.1 hV
    obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.1 hV1
    have hg : Xs.getD t 0 = Xs[t] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht, Option.getD_some]
    rw [← hg] at hV2 ⊢
    rcases fcls t ht (fposC_isSome.1 hV2) with e | e
    · exact Or.inl (by rw [e])
    · exact Or.inr (by rw [e])
  -- the cycle edge between a and b
  have hn := closed_nbrs hL3 (fun t => Rl.psi (Xs.getD t 0)) hS.inj dU hS.edge hta eU
  obtain ⟨tE, htE, hE⟩ : ∃ tE < L, (tE = ta ∧ (tE + 1) % L = tb) ∨ (tE = tb ∧ (tE + 1) % L = ta) := by
    rcases hn with e | e
    · have := hS.inj tb htb (prevI L ta) (Nat.mod_lt _ (by omega)) e
      exact ⟨tb, htb, Or.inr ⟨rfl, by rw [this, succ_prevI hta]⟩⟩
    · have := hS.inj tb htb ((ta + 1) % L) (Nat.mod_lt _ (by omega)) e
      exact ⟨ta, hta, Or.inl ⟨rfl, this.symm⟩⟩
  -- positions of f-classes
  have fpos_of : ∀ t < L, pg 7 s.fl (Xs.getD t 0) ≠ 0 →
      ∃ p, fposC m s (Xs.getD t 0) = some p ∧ p < 17 ∧ Rl.psi (Xs.getD t 0) = H.ρ.fvert Rl.D p := by
    intro t ht hf
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 (fposC_isSome.2 hf)
    obtain ⟨y, hy, e⟩ := fposC_spec Rl.toLmRealS.toLmReal hwf hs (lt t ht) (root t ht) hp
    exact ⟨p, hp, fpos_lt17 hwf hy, e⟩
  have hcons : ∀ pa pb, pa < 17 → pb < 17 →
      s(H.ρ.fvert Rl.D pa, H.ρ.fvert Rl.D pb) ∈ H.ρ.faceEdges (H.ρ.face Rl.D) →
      ((pa + m.K - pb) % m.K == 1 || (pb + m.K - pa) % m.K == 1) = true := by
    intro pa pb hpa hpb he
    rw [hK, Bool.or_eq_true, beq_iff_eq, beq_iff_eq]
    rcases edge_at_vertex Rl.D (by rw [hL]; exact hpa) he with e | e
    · rw [fvert_mod_len Rl.D (pa + 1), hL] at e
      have := H.ρ.fvert_injOn Rl.D (H.faceCycle _) (by rw [hL]; exact hpb) (by rw [hL]; exact Nat.mod_lt _ (by omega)) e
      right
      omega
    · rw [fvert_mod_len Rl.D (pa + _ - 1), hL] at e
      have := H.ρ.fvert_injOn Rl.D (H.faceCycle _) (by rw [hL]; exact hpb) (by rw [hL]; exact Nat.mod_lt _ (by omega)) e
      left
      omega
  -- the filter of the f-edge indices is [tE], for any predicate with that characterisation
  have gen1 : ∀ (P : ℕ → Bool), (∀ t < L, P t = true ↔ t = tE) → List.filter P (List.range L) = [tE] := by
    intro P hP
    have hnd : (List.filter P (List.range L)).Nodup := List.nodup_range.filter P
    have hmem : tE ∈ List.filter P (List.range L) := List.mem_filter.2 ⟨List.mem_range.2 htE, (hP tE htE).2 rfl⟩
    have hall' : ∀ x ∈ List.filter P (List.range L), x = tE := fun x hx =>
      (hP x (List.mem_range.1 (List.mem_filter.1 hx).1)).1 (List.mem_filter.1 hx).2
    have h1 := length_eq_one hnd hmem hall'
    rcases hl : List.filter P (List.range L) with _ | ⟨x, _ | ⟨y, r⟩⟩
    · simp only [hl, List.not_mem_nil] at hmem
    · simp only [hl, List.mem_singleton] at hmem
      rw [hmem]
    · simp only [hl, List.length_cons] at h1
      omega
  have c1 : (Xs.filter fun V => (fposC m s V).isSome).contains (Xs.getD tE 0) = true := by
    apply List.contains_iff_mem.2
    rcases hE with ⟨e1, -⟩ | ⟨e1, -⟩
    · exact List.mem_filter.2 ⟨getD_mem_of_lt htE, by rw [e1]; exact fposC_isSome.2 fa⟩
    · exact List.mem_filter.2 ⟨getD_mem_of_lt htE, by rw [e1]; exact fposC_isSome.2 fb⟩
  have c2 : (Xs.filter fun V => (fposC m s V).isSome).contains (Xs.getD ((tE + 1) % L) 0) = true := by
    apply List.contains_iff_mem.2
    rcases hE with ⟨-, e2⟩ | ⟨-, e2⟩
    · exact List.mem_filter.2 ⟨getD_mem_of_lt (Nat.mod_lt _ (by omega)), by rw [e2]; exact fposC_isSome.2 fb⟩
    · exact List.mem_filter.2 ⟨getD_mem_of_lt (Nat.mod_lt _ (by omega)), by rw [e2]; exact fposC_isSome.2 fa⟩
  rw [Bool.eq_false_iff]
  intro ht
  unfold t6Closed at ht
  simp only [show (4 == 3) = false from rfl, show (4 == 4) = true from rfl, if_true, Bool.false_eq_true,
    if_false] at ht
  rw [← hLdef] at ht
  rw [gen1 _ ?hP, hfv] at ht
  · rw [show [tE].getD 0 0 = tE from rfl, c1, c2, List.length_singleton] at ht
    revert ht
    decide
  · intro t ht'
    try dsimp only
    constructor
    · intro hm
      split at hm
      · rename_i pa pb hpa hpb
        have f1 : pg 7 s.fl (Xs.getD t 0) ≠ 0 := fposC_isSome.1 (by rw [hpa]; rfl)
        have f2 : pg 7 s.fl (Xs.getD ((t + 1) % L) 0) ≠ 0 := fposC_isSome.1 (by rw [hpb]; rfl)
        have ht1 : (t + 1) % L < L := Nat.mod_lt _ (by omega)
        have hne : t ≠ (t + 1) % L := by
          rcases Nat.lt_or_ge (t + 1) L with c | c
          · rw [Nat.mod_eq_of_lt c]; omega
          · rw [show t + 1 = L by omega, Nat.mod_self]; omega
        rcases fcls t ht' f1 with e1 | e1 <;> rcases fcls _ ht1 f2 with e2 | e2
        · exact absurd (e1.trans e2.symm) hne
        · rcases hE with ⟨g1, g2⟩ | ⟨g1, g2⟩
          · rw [e1, g1]
          · exfalso
            rw [e1] at e2
            exact no_two_cycle hL3 hta htb e2 (by rw [← g1]; exact g2)
        · rcases hE with ⟨g1, g2⟩ | ⟨g1, g2⟩
          · exfalso
            rw [e1] at e2
            exact no_two_cycle hL3 htb hta e2 (by rw [← g1]; exact g2)
          · rw [e1, g1]
        · exact absurd (e1.trans e2.symm) hne
      · exact absurd hm (by simp)
    · intro e
      rw [e]
      have hab2 : (Xs.getD tE 0 = Xs.getD ta 0 ∧ Xs.getD ((tE + 1) % L) 0 = Xs.getD tb 0) ∨
          (Xs.getD tE 0 = Xs.getD tb 0 ∧ Xs.getD ((tE + 1) % L) 0 = Xs.getD ta 0) := by
        rcases hE with ⟨e1, e2⟩ | ⟨e1, e2⟩
        · exact Or.inl ⟨by rw [e1], by rw [e2]⟩
        · exact Or.inr ⟨by rw [e1], by rw [e2]⟩
      have f1 : pg 7 s.fl (Xs.getD tE 0) ≠ 0 := by
        rcases hab2 with ⟨e, -⟩ | ⟨e, -⟩
        · rw [e]; exact fa
        · rw [e]; exact fb
      have f2 : pg 7 s.fl (Xs.getD ((tE + 1) % L) 0) ≠ 0 := by
        rcases hab2 with ⟨-, e⟩ | ⟨-, e⟩
        · rw [e]; exact fb
        · rw [e]; exact fa
      obtain ⟨pa, hpa, pa17, ea⟩ := fpos_of tE htE f1
      obtain ⟨pb, hpb, pb17, eb⟩ := fpos_of _ (Nat.mod_lt _ (by omega)) f2
      rw [hpa, hpb]
      dsimp only
      apply hcons pa pb pa17 pb17
      rw [← ea, ← eb]
      rcases hab2 with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · rw [e1, e2]
        exact eF
      · rw [e1, e2, Sym2.eq_swap]
        exact eF

end Erdos64.Planar.L9

end

#print axioms Erdos64.Planar.L9.t6_r4_false
