/-
Erdős Problem 64 for cubic planar graphs: LcSound, the size rule r = 3 of closed cycles (agent R3P, 2026-12-11):
a cycle edge on `f` makes the cycle face the face across that edge of `f`, whose size the model knows (`szat`).
-/
module

public import Erdos64.Planar.L9.LcT6e3

/-!
# Closed cycles: rule r = 3

* `fPosOf_eq`: the position of an f-label.
* `fposC_spec`: a class with an f-entry has an f-label at the position `fposC` gives, and its image is there on `f`.
* `t6_r3_false`.
-/

@[expose] public section

namespace Erdos64.Planar.L9

open SimpleGraph Erdos64.Planar

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {H : HK.HKData G} {m : LModel}

theorem lmWF_nodup1 (hwf : lmWF m = true) : (m.fpos.map (·.1)).Nodup := by
  unfold lmWF at hwf
  simp only [Bool.and_eq_true, beq_iff_eq] at hwf
  exact nodupN_nodup hwf.1.1.1.2

theorem fPosOf_eq (hwf : lmWF m = true) {y p : ℕ} (h : (y, p) ∈ m.fpos) : fPosOf m y = p := by
  unfold fPosOf lookupN
  split
  · rename_i q hq
    have hm := List.mem_of_find?_eq_some hq
    have hy := List.find?_some hq
    rw [beq_iff_eq] at hy
    have := List.inj_on_of_nodup_map (lmWF_nodup1 hwf) hm h hy
    rw [this]
    rfl
  · rename_i hn
    exact absurd (List.find?_eq_none.1 hn _ h) (by simp)

theorem fposC_spec (Rl : LmReal H m) (hwf : lmWF m = true) {s : PS} (hs : SInv Rl s) {A pa : ℕ} (hA : A < m.nl)
    (hAr : fnd s A = A) (h : fposC m s A = some pa) :
    ∃ y, (y, pa) ∈ m.fpos ∧ Rl.psi A = H.ρ.fvert Rl.D pa := by
  unfold fposC at h
  split_ifs at h with hf
  simp only [Option.some.injEq] at h
  rw [← hAr] at hf
  obtain ⟨y, hy, hyA, hyv, p, hp⟩ := hs.fl A hA (by simpa using hf)
  rw [hAr] at hyv hyA
  rw [hyv, Nat.add_sub_cancel, fPosOf_eq hwf hp] at h
  rw [h] at hp
  refine ⟨y, hp, ?_⟩
  rw [← Rl.hfpos y pa hp]
  exact hs.cls A hA y hy (by rw [hyA, hAr])

/-- **The size rule r = 3 never holds.** -/
theorem t6_r3_false (Rl : LmRealS H m) (hwf : lmWF m = true) (hwb : lmWB m = true) (hwc : lmWC m = true)
    {k : ℕ} {s : PS} (h : TInv Rl.toLmReal k s) {Xs : List ℕ} {dU : G.Dart}
    (hS : ClosedSetup Rl.toLmReal s Xs dU) (d : List ℕ) : t6Closed m s (leafEdges m s) 3 Xs d = false := by
  have hs := h.sinv
  have hK : m.K = 17 := (lmWF_parts hwf).1
  have hL : H.ρ.faceLen (H.ρ.face Rl.D) = 17 := by rw [Rl.hK, hK]
  rw [Bool.eq_false_iff]
  intro ht
  unfold t6Closed at ht
  simp only [show (3 == 3) = true from rfl, if_true, Bool.and_eq_true, decide_eq_true_eq] at ht
  obtain ⟨⟨htL, hone⟩, hm⟩ := ht
  rw [beq_iff_eq] at hone
  set t := d.getD 0 0 with htdef
  set L := Xs.length with hLdef
  have hL3 := hS.len3
  have ht1 : (t + 1) % L < L := Nat.mod_lt _ (by omega)
  have fA := hS.fmem t htL
  have fB := hS.fmem _ ht1
  have rA := fmem_root hwb hs fA
  have rB := fmem_root hwb hs fB
  have lA : Xs.getD t 0 < m.nl := by
    obtain ⟨i, hi, x, hx, hxe⟩ := fA
    rw [← hxe]
    exact hs.fnd_lt (lab_lt hwb hx)
  have lB : Xs.getD ((t + 1) % L) 0 < m.nl := by
    obtain ⟨i, hi, x, hx, hxe⟩ := fB
    rw [← hxe]
    exact hs.fnd_lt (lab_lt hwb hx)
  split at hm
  · rename_i pa pb hpa hpb
    obtain ⟨ya, hya, ea⟩ := fposC_spec Rl.toLmReal hwf hs lA rA hpa
    obtain ⟨yb, hyb, eb⟩ := fposC_spec Rl.toLmReal hwf hs lB rB hpb
    have pa17 := fpos_lt17 hwf hya
    have pb17 := fpos_lt17 hwf hyb
    -- the cycle edge t is an edge of f
    obtain ⟨g, hg, hg0⟩ := oneTag_spec (ae := leafEdges m s) (A := Xs.getD t 0) (B := Xs.getD ((t + 1) % L) 0)
      (by rw [hone]; rfl)
    rw [hone, Option.some.injEq] at hg0
    subst hg0
    have hm0 : 0 ∈ tagsE (leafEdges m s) (Xs.getD t 0) (Xs.getD ((t + 1) % L) 0) := by rw [hg]; simp
    obtain ⟨-, -, -, eF⟩ := entry_info Rl.toLmReal hwf hwb hwc hs (mem_tagsE.1 hm0)
    have hFU : tagFace Rl.toLmReal 0 ≠ H.ρ.face dU := hS.tags t htL 0 hm0
    unfold tagFace at eF hFU
    rw [if_pos rfl] at eF hFU
    rw [ea, eb] at eF
    have eU := hS.edge t htL
    rw [ea, eb] at eU
    -- consecutive positions
    have hcons : pb = (pa + 1) % 17 ∨ pa = (pb + 1) % 17 := by
      rcases edge_at_vertex Rl.D (by rw [hL]; exact pa17) eF with e | e
      · rw [fvert_mod_len Rl.D (pa + 1), hL] at e
        exact Or.inl (H.ρ.fvert_injOn Rl.D (H.faceCycle _) (by rw [hL]; exact pb17)
          (by rw [hL]; exact Nat.mod_lt _ (by omega)) e)
      · rw [fvert_mod_len Rl.D (pa + _ - 1), hL] at e
        have := H.ρ.fvert_injOn Rl.D (H.faceCycle _) (by rw [hL]; exact pb17)
          (by rw [hL]; exact Nat.mod_lt _ (by omega)) e
        right
        omega
    -- the start q of the f-edge, the face across it is U
    set q := if (pb + m.K - pa) % m.K == 1 then pa else pb with hq
    have hq' : (q = pa ∧ pb = (pa + 1) % 17) ∨ (q = pb ∧ pa = (pb + 1) % 17) := by
      rw [hq, hK]
      rcases hcons with c | c
      · left
        rw [if_pos (by rw [beq_iff_eq]; omega)]
        exact ⟨rfl, c⟩
      · right
        rw [if_neg (by rw [beq_iff_eq]; omega)]
        exact ⟨rfl, c⟩
    have hq17 : q < 17 := by rcases hq' with ⟨e, -⟩ | ⟨e, -⟩ <;> omega
    have hedge : (H.ρ.fdart Rl.D q).edge ∈ H.ρ.faceEdges (H.ρ.face dU) := by
      rw [H.ρ.edge_fdart, ← fvert_succ_mod Rl.D (by rw [hL]; exact hq17), hL]
      rcases hq' with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · rw [e1, ← e2]
        exact eU
      · rw [e1, ← e2, Sym2.eq_swap]
        exact eU
    have hUn : H.ρ.face dU = H.ρ.nbr Rl.D q := by
      rcases (H.ρ.mem_faceEdges_iff _ _).1 hedge with e | e
      · rw [H.ρ.face_fdart] at e
        exact absurd e.symm hFU
      · exact e
    -- the size at q
    have hfq : (m.fpos.any fun ip => ip.2 == q) = true := by
      rcases hq' with ⟨e1, -⟩ | ⟨e1, -⟩
      · exact List.any_eq_true.2 ⟨_, hya, by rw [e1]; simp⟩
      · exact List.any_eq_true.2 ⟨_, hyb, by rw [e1]; simp⟩
    have hfq1 : (m.fpos.any fun ip => ip.2 == (q + 1) % 17) = true := by
      rcases hq' with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · exact List.any_eq_true.2 ⟨_, hyb, by rw [e1, ← e2]; simp⟩
      · exact List.any_eq_true.2 ⟨_, hya, by rw [e1, ← e2]; simp⟩
    obtain ⟨hsz1, hsz0⟩ := Rl.hszat q hq17 hfq hfq1
    have hlen := hS.flen
    rw [hUn] at hlen
    simp only [Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq, decide_eq_true_eq] at hm
    rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact h2 (by rw [← hsz1 h1, hlen])
    · have := hsz0 h1
      omega
  · exact absurd hm (by simp)

end Erdos64.Planar.L9

end

#print axioms Erdos64.Planar.L9.t6_r3_false
