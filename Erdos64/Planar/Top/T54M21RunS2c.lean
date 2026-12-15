/-
Erdős Problem 64 for cubic planar graphs: S2 and the RUN kill obligation `RunSoundAt` of the size-17 certificates
(agent T54M, 2026-12-10; third version: T54M21RunS2 failed in round ec, T54M21RunS2b in round ed).
-/
module

public import Erdos64.Planar.Top.T54M21RunSb

/-!
# S2 and `runSoundAt_proved`

* `slotOK_live`: two positions of one slot that are not `adjQ` carry non-adjacent f-neighbours.
* `runSoundAt_proved : R10F.Arr17C.RunSoundAt H`.
-/

@[expose] public section

namespace Erdos64.Planar.Top.T54M

open SimpleGraph Finset HK.S5 HK.S3 Top.Brg Erdos64.Planar.Top.R10F.Arr17K

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **S2 for a live arrangement.** -/
theorem slotOK_live {H : HK.HKData G} {D : G.Dart} {R : Finset (Cluster H (H.ρ.face D))} {a : Arr}
    {p : List ℕ} (hf : H.ρ.faceLen (H.ρ.face D) = 17) (hv : validArr p a = true) {r0 : ℕ}
    {c : ℕ → Cluster H (H.ρ.face D)} (hR : R10F.Arr17C.RealisesWith H D R a r0 c)
    (hW : ∀ j < 17, (getW a.word j ≠ 0 → H.ρ.faceLen (H.ρ.nbr D (r0 + j)) = getW a.word j) ∧
      (getW a.word j = 0 → 11 ≤ H.ρ.faceLen (H.ρ.nbr D (r0 + j)))) :
    SlotOK H D r0 (R10F.Arr17C.slots a.cls a.ori a.gl 0) a.word := by
  intro q1 q2 h1 h2 hne hs0 hseq hadj
  obtain ⟨hlo, hlg, -, -⟩ := R10F.Arr17C.validArr_spec hv
  obtain ⟨hslen, hsg⟩ := slots_spec a.cls a.ori a.gl 0 hlo hlg
  obtain ⟨s, hs⟩ : ∃ s, R10F.Arr17C.slotOf (R10F.Arr17C.slots a.cls a.ori a.gl 0) q1 = s + 1 :=
    ⟨R10F.Arr17C.slotOf (R10F.Arr17C.slots a.cls a.ori a.gl 0) q1 - 1, by omega⟩
  have hs2 : R10F.Arr17C.slotOf (R10F.Arr17C.slots a.cls a.ori a.gl 0) q2 = s + 1 := hseq ▸ hs
  obtain ⟨hsl1, hp1, hq1⟩ := slotOf_some _ q1 s hs
  obtain ⟨-, hp2, hq2⟩ := slotOf_some _ q2 s hs2
  have hsc : s < a.cls.length := by rw [← hslen]; exact hsl1
  obtain ⟨hgc, hgo, hgp, hgL⟩ := hsg s hsc
  rw [hgp, Nat.zero_add] at hp1 hq1 hp2 hq2
  rw [hgL] at hq1 hq2
  obtain ⟨-, -, -, hcls, -⟩ := hR
  obtain ⟨hclass, hmir, hd0⟩ := hcls s hsc
  have hd0' : (c s).d₀ = H.ρ.fdart D (r0 + spos a.cls a.gl s) := hd0
  -- the class and the type of the member
  have hne0 : chainOf (a.cls.getD s 99) ≠ [] := fun h => by
    rw [h] at hq1
    simp at hq1
    omega
  have hc23 : a.cls.getD s 99 < 23 := by
    by_contra h
    exact hne0 (R10F.Arr17C.chainOf_big _ (by omega))
  have hkey : keyOf (c s) = taKey (a.cls.getD s 99) := by
    have h := (v17_facts (c s)).2
    rw [v17_lt (c s) (by rw [hclass]; exact hc23), hclass] at h
    rw [← h]
    unfold keyOfVar taKey
    rw [if_pos hc23]
  have hT : (c s).T = Tree.tdxKeyT (taKey (a.cls.getD s 99)) (mirOf (c s)) := by
    rw [mirOf_spec (c s), hkey]
  have hpl : (c s).T.path.length = (chainOf (a.cls.getD s 99)).length + 1 := by
    have h := taChain_check
    simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨-, -⟩, hpf⟩, hpt⟩ := h _ hc23
    rw [hT]
    cases mirOf (c s)
    · exact hpf
    · exact hpt
  have hk17 := (R10F.Arr17C.class_key (c s) hclass hne0).1
  have hchk : S1315.rowChkP (c s).T := by
    rw [mirOf_spec (c s)]
    exact R10F.Arr17C.rowChk17 _ hk17 _
  -- the row faces at the two positions
  have rowF : ∀ k, k < (chainOf (a.cls.getD s 99)).length → ∃ ρ : ℕ, ρ < (c s).T.faces.length ∧
      (∃ hρ : ρ < (c s).T.faces.length, H.ρ.face ((c s).dart ⟨ρ, hρ⟩) =
        H.ρ.nbr D (r0 + (spos a.cls a.gl s + k))) ∧
      holdsD (taFace (c s).T ρ) (taPath (c s).T (k + 1)) (taPath (c s).T k) = true := by
    intro k hk
    obtain ⟨ρ, -, i, i', hii, hh1, hh2⟩ := hchk ⟨k, by omega⟩ ⟨k + 1, by omega⟩ rfl
    refine ⟨ρ.val, ρ.isLt, ⟨ρ.isLt, ?_⟩, holds_of_rowChk (c s).T ρ ⟨k, by omega⟩ ⟨k + 1, by omega⟩ rfl i i' hii
      hh1 hh2⟩
    rw [S1315.row_face_nbr_w (c s) ρ i i' hii ⟨k, by omega⟩ ⟨k + 1, by omega⟩ rfl hh1 hh2,
      nbr_offP H D (c s) hd0' k, Nat.add_assoc]
  obtain ⟨k1, rfl⟩ : ∃ k1, q1 = spos a.cls a.gl s + k1 := ⟨q1 - spos a.cls a.gl s, by omega⟩
  obtain ⟨k2, rfl⟩ : ∃ k2, q2 = spos a.cls a.gl s + k2 := ⟨q2 - spos a.cls a.gl s, by omega⟩
  have hk1 : k1 < (chainOf (a.cls.getD s 99)).length := by omega
  have hk2 : k2 < (chainOf (a.cls.getD s 99)).length := by omega
  obtain ⟨ρ1, hρ1, ⟨hρ1', hF1⟩, hh1⟩ := rowF k1 hk1
  obtain ⟨ρ2, hρ2, ⟨hρ2', hF2⟩, hh2⟩ := rowF k2 hk2
  have hfar := adjQ_far hadj
  intro hadjF
  rw [← hF1, ← hF2] at hadjF
  have hsh12 := share_of_faceAdj (c s) ⟨ρ1, hρ1'⟩ ⟨ρ2, hρ2'⟩ hadjF
  have hsh21 := share_of_faceAdj (c s) ⟨ρ2, hρ2'⟩ ⟨ρ1, hρ1'⟩ (H.faceAdj_comm hadjF)
  have hρne : ρ1 ≠ ρ2 := by
    intro h
    have hFF : H.ρ.nbr D (r0 + (spos a.cls a.gl s + k1)) = H.ρ.nbr D (r0 + (spos a.cls a.gl s + k2)) := by
      rw [← hF1, ← hF2]
      congr 2
      exact Fin.ext h
    have := nbr_pos17 H D hf hFF
    exact hne (by omega)
  simp only at hsh12 hsh21
  rw [hT] at hh1 hh2 hsh12 hsh21 hρ1 hρ2
  -- the orientation and the indices of `fnOf`
  have hpl' : (Tree.tdxKeyT (taKey (a.cls.getD s 99)) (mirOf (c s))).path.length =
      (chainOf (a.cls.getD s 99)).length + 1 := by rw [← hT]; exact hpl
  -- `adjQ` from the table
  have key : ∀ x y : ℕ, (∃ e ∈ R10F.Arr17C.typeAdj (a.cls.getD s 99),
      (e.1 = x ∧ e.2 = y) ∨ (e.1 = y ∧ e.2 = x)) →
      x = R10F.Arr17C.fnOf (R10F.Arr17C.slots a.cls a.ori a.gl 0) (spos a.cls a.gl s + k1) →
      y = R10F.Arr17C.fnOf (R10F.Arr17C.slots a.cls a.ori a.gl 0) (spos a.cls a.gl s + k2) →
      R10F.Arr17C.adjQ (R10F.Arr17C.slots a.cls a.ori a.gl 0) a.word (spos a.cls a.gl s + k1)
        (spos a.cls a.gl s + k2) = true := by
    intro x y hxy hx hy
    unfold R10F.Arr17C.adjQ
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, List.any_eq_true]
    right
    refine ⟨⟨by rw [hs]; omega, by rw [hs, hs2]⟩, ?_⟩
    rw [hs, Nat.add_sub_cancel, hgc]
    obtain ⟨e, he, hexy⟩ := hxy
    refine ⟨e, he, ?_⟩
    rw [← hx, ← hy]
    exact hexy
  have hfn : ∀ k, k < (chainOf (a.cls.getD s 99)).length →
      R10F.Arr17C.slotOf (R10F.Arr17C.slots a.cls a.ori a.gl 0) (spos a.cls a.gl s + k) = s + 1 →
      R10F.Arr17C.fnOf (R10F.Arr17C.slots a.cls a.ori a.gl 0) (spos a.cls a.gl s + k) =
        (if mirOf (c s) then (chainOf (a.cls.getD s 99)).length + 1 - 1 - 1 - k else k) := by
    intro k hk hsk
    unfold R10F.Arr17C.fnOf
    simp only
    rw [hsk, Nat.add_sub_cancel, hgo, hgp, hgL, Nat.zero_add]
    have ho : a.ori.getD s true = !mirOf (c s) := by rw [hmir]; simp
    rw [ho]
    cases mirOf (c s)
    · simp
    · simp only [Bool.not_true, Bool.false_eq_true, if_false, if_true]
      omega
  -- the middle position of two faces that flank a 3-row carries the digit 3
  have mid3 : ∀ k, k + 1 < (chainOf (a.cls.getD s 99)).length → spos a.cls a.gl s + k < 17 →
      (Tree.tdxKeyT (taKey (a.cls.getD s 99)) (mirOf (c s))).rowSizes.getD k 0 = 3 →
      R10F.Arr17C.is3 (R10F.Arr17C.slots a.cls a.ori a.gl 0) a.word (spos a.cls a.gl s + k) = true := by
    intro k hk hq h3
    have hlen := row_lenP H D (c s) hd0' k (by rw [hpl]; omega)
    rw [hT, h3] at hlen
    have hw3 : getW a.word (spos a.cls a.gl s + k) = 3 := by
      have h := hW (spos a.cls a.gl s + k) hq
      by_cases h0 : getW a.word (spos a.cls a.gl s + k) = 0
      · have := h.2 h0
        rw [← Nat.add_assoc, hlen] at this
        omega
      · have := h.1 h0
        rw [← Nat.add_assoc, hlen] at this
        omega
    unfold R10F.Arr17C.is3
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq]
    refine ⟨slotOf_ne_zero _ _ s hsl1 ?_ ?_, hw3⟩
    · rw [hgp]
      omega
    · rw [hgp, hgL]
      omega
  rcases Nat.lt_or_gt_of_ne (show k1 ≠ k2 by intro h; exact hne (by rw [h])) with hlt | hgt
  · -- `k1 < k2`
    have hk12 : k1 + 2 ≤ k2 := by
      by_contra h
      have : k2 = k1 + 1 := by omega
      apply hfar.1
      rw [this]
      omega
    rcases ta2_apply _ hc23 (mirOf (c s)) ρ1 ρ2 k1 k2 hρ1 hρ2 (by omega) (by omega) hk12 hρne hh1 hh2 hsh12 with
      hta | ⟨hk2', h3⟩
    · have h := key _ _ hta (by rw [hfn k1 hk1 hs, hpl']) (by rw [hfn k2 hk2 hs2, hpl'])
      rw [h] at hadj
      exact absurd hadj (by decide)
    · have h := mid3 (k1 + 1) (by omega) (by omega) h3
      have h' : R10F.Arr17C.adjQ (R10F.Arr17C.slots a.cls a.ori a.gl 0) a.word (spos a.cls a.gl s + k1)
          (spos a.cls a.gl s + k2) = true := by
        unfold R10F.Arr17C.adjQ
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
        left; left; left; right
        refine ⟨by omega, ?_⟩
        rw [show (spos a.cls a.gl s + k1 + 1) % 17 = spos a.cls a.gl s + (k1 + 1) by omega]
        exact h
      rw [h'] at hadj
      exact absurd hadj (by decide)
  · -- `k2 < k1`
    have hk21 : k2 + 2 ≤ k1 := by
      by_contra h
      have : k1 = k2 + 1 := by omega
      apply hfar.2
      rw [this]
      omega
    rcases ta2_apply _ hc23 (mirOf (c s)) ρ2 ρ1 k2 k1 hρ2 hρ1 (by omega) (by omega) hk21 (Ne.symm hρne) hh2 hh1
      hsh21 with hta | ⟨hk1', h3⟩
    · obtain ⟨e, he, hexy⟩ := hta
      have h := key _ _ ⟨e, he, hexy.symm⟩ (by rw [hfn k1 hk1 hs, hpl']) (by rw [hfn k2 hk2 hs2, hpl'])
      rw [h] at hadj
      exact absurd hadj (by decide)
    · have h := mid3 (k2 + 1) (by omega) (by omega) h3
      have h' : R10F.Arr17C.adjQ (R10F.Arr17C.slots a.cls a.ori a.gl 0) a.word (spos a.cls a.gl s + k1)
          (spos a.cls a.gl s + k2) = true := by
        unfold R10F.Arr17C.adjQ
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
        left; left; right
        refine ⟨by omega, ?_⟩
        rw [show (spos a.cls a.gl s + k2 + 1) % 17 = spos a.cls a.gl s + (k2 + 1) by omega]
        exact h
      rw [h'] at hadj
      exact absurd hadj (by decide)

/-- **The RUN kill obligation of R10F's interface.** -/
theorem runSoundAt_proved (H : HK.HKData G) : R10F.Arr17C.RunSoundAt H := by
  intro D R a i r hL hk
  obtain ⟨r0, c, hR, hW⟩ := R10F.Arr17C.wordAt_live hL
  obtain ⟨⟨hf, -⟩, ⟨p, hv⟩, -⟩ := hL
  exact runKill_sound_S H D hf r0 _ _ (wordOK_live hv hW) (slotOK_live hf hv hR hW) i r hk

end Erdos64.Planar.Top.T54M

end

#print axioms Erdos64.Planar.Top.T54M.slotOK_live
#print axioms Erdos64.Planar.Top.T54M.runSoundAt_proved
