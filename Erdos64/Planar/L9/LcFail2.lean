/-
Erdős Problem 64 for cubic planar graphs: LcSound, the merge failure codes 1-6 never hold for a true
identification (agent R3P, 2026-12-11).
-/
module

public import Erdos64.Planar.L9.LcFail1

/-!
# Merge failures of true identifications

`mergeFail_false`: in a state with the node invariant, the identification of two labels with one image has no
failure witness: 1 (a face on both classes), 2 (two f-labels), 3 (a face that the f-label does not allow), 4 (more
than three faces), 5 (an edge on three faces), 6 (two faces with a violated relation).
-/

@[expose] public section

namespace Erdos64.Planar.L9

open SimpleGraph Erdos64.Planar

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {H : HK.HKData G} {m : LModel}

/-- **No failure witness for a true identification.** -/
theorem mergeFail_false (Rl : LmReal H m) (hwf : lmWF m = true) (hwb : lmWB m = true) {k : ℕ} {s : PS}
    (h : TInv Rl k s) {a b : ℕ} (ha : a < m.nl) (hb : b < m.nl) (hpsi : Rl.psi a = Rl.psi b)
    (code : ℕ) (d : List ℕ) : mergeFail m s a b code d = false := by
  have hs := h.sinv
  have hN : m.nl ≤ 128 := by have := hs.nl; omega
  have hcl : ∀ y < m.nl, (fnd s y = fnd s a ∨ fnd s y = fnd s b) → Rl.psi y = Rl.psi a := by
    intro y hy hc
    rcases hc with hc | hc
    · exact hs.cls y hy a ha hc
    · rw [hs.cls y hy b hb hc, hpsi]
  have hmsk : ∀ i, (pg 16 s.msk (fnd s a) ||| pg 16 s.msk (fnd s b)).testBit i = true →
      i < m.faces.length ∧ Rl.psi a ∈ H.ρ.faceVerts (H.ρ.face (Rl.Df i)) := by
    intro i hi
    rw [Nat.testBit_or, Bool.or_eq_true] at hi
    rcases hi with hi | hi
    · obtain ⟨y, hy, hya, hin, hyf⟩ := hs.msk a ha i hi
      refine ⟨hin, ?_⟩
      rw [← hcl y hy (Or.inl hya)]
      exact psi_mem_face Rl hin hyf
    · obtain ⟨y, hy, hyb, hin, hyf⟩ := hs.msk b hb i hi
      refine ⟨hin, ?_⟩
      rw [← hcl y hy (Or.inr hyb)]
      exact psi_mem_face Rl hin hyf
  have hfl : (if pg 7 s.fl (fnd s a) != 0 then pg 7 s.fl (fnd s a) else pg 7 s.fl (fnd s b)) ≠ 0 →
      ∃ y < m.nl, ∃ p, (y, p) ∈ m.fpos ∧ Rl.psi y = Rl.psi a ∧
        (if pg 7 s.fl (fnd s a) != 0 then pg 7 s.fl (fnd s a) else pg 7 s.fl (fnd s b)) = y + 1 := by
    intro hne
    by_cases hfa : pg 7 s.fl (fnd s a) = 0
    · rw [if_neg (by simp [hfa])] at hne ⊢
      obtain ⟨y, hy, hyb, hyv, p, hp⟩ := hs.fl b hb hne
      exact ⟨y, hy, p, hp, hcl y hy (Or.inr hyb), hyv⟩
    · rw [if_pos (by simp [hfa])] at hne ⊢
      obtain ⟨y, hy, hya, hyv, p, hp⟩ := hs.fl a ha hne
      exact ⟨y, hy, p, hp, hcl y hy (Or.inl hya), hyv⟩
  unfold mergeFail
  dsimp only
  by_cases c1 : code = 1
  · -- a face on both classes
    rw [if_pos (by simp [c1]), Bool.eq_false_iff]
    intro hX
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hX
    obtain ⟨⟨hne, h1⟩, h2⟩ := hX
    obtain ⟨y, hy, hya, hin, hyf⟩ := hs.msk a ha _ h1
    obtain ⟨y', hy', hyb, -, hyf'⟩ := hs.msk b hb _ h2
    have e := same_face Rl hin hyf hyf' (by rw [hcl y hy (Or.inl hya), hcl y' hy' (Or.inr hyb)])
    rw [e] at hya
    exact hne (hya.symm.trans hyb)
  rw [if_neg (by simp [c1])]
  by_cases c2 : code = 2
  · -- two f-labels
    rw [if_pos (by simp [c2]), Bool.eq_false_iff]
    intro hX
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hX
    obtain ⟨⟨hne, h1⟩, h2⟩ := hX
    obtain ⟨ya, hya, hyaa, -, pa, hpa⟩ := hs.fl a ha h1
    obtain ⟨yb, hyb, hybb, -, pb, hpb⟩ := hs.fl b hb h2
    have e : H.ρ.fvert Rl.D pa = H.ρ.fvert Rl.D pb := by
      rw [← psi_fpos Rl hpa, ← psi_fpos Rl hpb, hcl ya hya (Or.inl hyaa), hcl yb hyb (Or.inr hybb)]
    have hL : H.ρ.faceLen (H.ρ.face Rl.D) = 17 := by rw [Rl.hK, (lmWF_parts hwf).1]
    have hpp := H.ρ.fvert_injOn Rl.D (H.faceCycle _) (by rw [hL]; exact fpos_lt17 hwf hpa)
      (by rw [hL]; exact fpos_lt17 hwf hpb) e
    rw [hpp] at hpa
    have eyy := fpos_inj hwf hpa hpb
    rw [eyy] at hyaa
    exact hne (hyaa.symm.trans hybb)
  rw [if_neg (by simp [c2])]
  by_cases c3 : code = 3
  · -- a face that the f-label does not allow
    rw [if_pos (by simp [c3]), Bool.eq_false_iff]
    intro hX
    simp only [Bool.and_eq_true] at hX
    obtain ⟨⟨⟨-, hnfl⟩, hbit⟩, hall⟩ := hX
    obtain ⟨hf, hvf⟩ := hmsk _ hbit
    obtain ⟨y, hy, p, hp, hyv, hval⟩ := hfl (bne_iff_ne.1 hnfl)
    have hal := Rl.hallow _ y p hf hp (by rw [hyv]; exact hvf)
    rw [hval, Nat.add_sub_cancel, hal] at hall
    exact absurd hall (by simp)
  rw [if_neg (by simp [c3])]
  by_cases c4 : code = 4
  · -- more than three faces
    rw [if_pos (by simp [c4]), Bool.eq_false_iff]
    intro hX
    simp only [Bool.and_eq_true] at hX
    obtain ⟨-, hgt⟩ := hX
    rw [decide_eq_true_eq, popc_eq] at hgt
    have hLn : ((List.range m.faces.length).filter
        (fun i => (pg 16 s.msk (fnd s a) ||| pg 16 s.msk (fnd s b)).testBit i)).Nodup :=
      List.nodup_range.filter _
    have hLlt : ∀ i ∈ (List.range m.faces.length).filter
        (fun i => (pg 16 s.msk (fnd s a) ||| pg 16 s.msk (fnd s b)).testBit i), i < m.faces.length :=
      fun i hi => List.mem_range.1 (List.mem_filter.1 hi).1
    have hLv : ∀ i ∈ (List.range m.faces.length).filter
        (fun i => (pg 16 s.msk (fnd s a) ||| pg 16 s.msk (fnd s b)).testBit i),
        Rl.psi a ∈ H.ρ.faceVerts (H.ρ.face (Rl.Df i)) :=
      fun i hi => (hmsk i (List.mem_filter.1 hi).2).2
    have hF : ((if pg 7 s.fl (fnd s a) != 0 then pg 7 s.fl (fnd s a) else pg 7 s.fl (fnd s b)) != 0) = true →
        Rl.psi a ∈ H.ρ.faceVerts (H.ρ.face Rl.D) := by
      intro hfg
      obtain ⟨y, hy, p, hp, hyv, -⟩ := hfl (bne_iff_ne.1 hfg)
      rw [← hyv, psi_fpos Rl hp]
      exact H.ρ.fvert_mem_faceVerts_ex Rl.D p
    by_cases hL0 : (List.range m.faces.length).filter
        (fun i => (pg 16 s.msk (fnd s a) ||| pg 16 s.msk (fnd s b)).testBit i) = []
    · rw [hL0] at hgt
      split_ifs at hgt <;> simp at hgt
    · obtain ⟨i0, hi0⟩ := List.exists_mem_of_ne_nil _ hL0
      obtain ⟨j, -, hj⟩ := (H.ρ.mem_faceVerts_iff_exists (Rl.Df i0) _).1 (hLv i0 hi0)
      have key := faces_at_le Rl (H.ρ.fdart (Rl.Df i0) j) hj hLn hLlt hLv _ hF
      omega
  rw [if_neg (by simp [c4])]
  by_cases c5 : code = 5
  · -- an edge on three faces
    rw [if_pos (by simp [c5]), Bool.eq_false_iff]
    intro hX
    simp only [Bool.and_eq_true] at hX
    obtain ⟨⟨⟨⟨-, hnd⟩, w1⟩, w3⟩, w5⟩ := hX
    have hs2 := sinv_umerge Rl hs ha hb hpsi
    obtain ⟨-, -, -, -, v1, e1⟩ := edgeWP_sound Rl hwf hwb hs2 w1
    obtain ⟨-, -, -, -, v3, e3⟩ := edgeWP_sound Rl hwf hwb hs2 w3
    obtain ⟨-, -, -, -, v5, e5⟩ := edgeWP_sound Rl hwf hwb hs2 w5
    have hnd' := nodupN_nodup hnd
    rw [List.nodup_cons, List.nodup_cons] at hnd'
    obtain ⟨h1m, h3m, -⟩ := hnd'
    have h13 : d.getD 1 0 ≠ d.getD 3 0 := fun e => h1m (by rw [e]; simp)
    have h15 : d.getD 1 0 ≠ d.getD 5 0 := fun e => h1m (by rw [e]; simp)
    have h35 : d.getD 3 0 ≠ d.getD 5 0 := fun e => h3m (by rw [e]; simp)
    rcases edge_two_faces e1 e3 e5 (tagFace_ne Rl v1 v3 h13) with e | e
    · exact tagFace_ne Rl v5 v1 (fun e' => h15 e'.symm) e
    · exact tagFace_ne Rl v5 v3 (fun e' => h35 e'.symm) e
  rw [if_neg (by simp [c5])]
  by_cases c6 : code = 6
  · -- two faces with a violated relation
    rw [if_pos (by simp [c6]), Bool.eq_false_iff]
    intro hX
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hX
    obtain ⟨⟨⟨hxy, hbx⟩, hby⟩, hrel⟩ := hX
    have hs2 := sinv_umerge Rl hs ha hb hpsi
    obtain ⟨zx, hzx, hzxa, hxn, hzxf⟩ := hs2.msk a ha _ hbx
    obtain ⟨zy, hzy, hzya, hyn, hzyf⟩ := hs2.msk a ha _ hby
    have hpz : Rl.psi zx = Rl.psi zy := hs2.cls zx hzx zy hzy (hzxa.trans hzya.symm)
    rcases hrel with hR | hR
    · rw [umerge_relN] at hR
      exact h.relN _ _ hxn hyn hR (adj_of_common Rl hxn hyn (by omega) hzxf hzyf hpz)
    · simp only [bne_iff_ne, ne_eq] at hR
      obtain ⟨⟨he0, hn0⟩, hn1⟩ := hR
      rw [umerge_relE] at he0 hn0 hn1
      obtain ⟨l0, l1, hall⟩ := h.relE _ _ hxn hyn he0
      have hmem : Rl.psi zx ∈ H.ρ.faceVerts (H.ρ.face (Rl.Df (d.getD 1 0))) := by
        rw [hpz]
        exact psi_mem_face Rl hyn hzyf
      rcases hall zx hzxf hmem with e | e
      · exact hn0 ((fnd_umerge_eq hs.uf hN ha hb hzx l0 e).symm.trans hzxa)
      · exact hn1 ((fnd_umerge_eq hs.uf hN ha hb hzx l1 e).symm.trans hzxa)
  rw [if_neg (by simp [c6])]

end Erdos64.Planar.L9

end

#print axioms Erdos64.Planar.L9.mergeFail_false
