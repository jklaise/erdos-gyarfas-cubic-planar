/-
Erdős Problem 64 for cubic planar graphs: `famSoundN_proved`, the narrowed FAM kill at length 17 (agent T54M,
2026-12-10).
-/
module

public import Erdos64.Planar.Top.T54M22FamN5

/-!
# `famSoundN_proved`

The objects of a FAM kill give blocks at the dart `fdart D (r0 + t)`, `t` the start of the first object (`objData`).
The pair condition of the kill gives: no block passes the position 16 after the rebase, two blocks are separated by
at least one edge, and the faces of two blocks are not adjacent (`cna_nadj`). The values sum to 15 or 47, and
`famBlocks_false` closes.
-/

@[expose] public section

namespace Erdos64.Planar.Top.T54M

open SimpleGraph Finset HK.S5 HK.S3 Top.Brg Erdos64.Planar.Top.R10F.Arr17K

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The facts of a FAM kill. -/
theorem famKill_facts {sl : List R10F.Arr17C.Slot} {w : ℕ} {obs : List ℕ}
    (h : R10F.Arr17C.famKill sl w obs = true) :
    (∀ o ∈ R10F.Arr17C.chunks4 obs, ∃ v, R10F.Arr17C.objVal sl w o = some v) ∧
    (((R10F.Arr17C.chunks4 obs).map fun o => (R10F.Arr17C.objVal sl w o).getD 0).sum = 15 ∨
      ((R10F.Arr17C.chunks4 obs).map fun o => (R10F.Arr17C.objVal sl w o).getD 0).sum = 47) ∧
    (R10F.Arr17C.chunks4 obs).Pairwise fun o o' => ∀ p ∈ R10F.Arr17C.objPos sl o,
      ∀ q ∈ R10F.Arr17C.objPos sl o', p ≠ q ∧ (q + 17 - p) % 17 ≠ 1 ∧ (q + 17 - p) % 17 ≠ 16 ∧
        R10F.Arr17C.cnaQ sl w p q = true := by
  unfold R10F.Arr17C.famKill at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨hnone, htot⟩, hpair⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · intro o ho
    have h1 := hnone
    rw [Bool.not_eq_true'] at h1
    have h2 := List.any_eq_false.1 h1 _ (List.mem_map_of_mem ho)
    cases hx : R10F.Arr17C.objVal sl w o with
    | none => rw [hx] at h2; exact absurd rfl h2
    | some v => exact ⟨v, rfl⟩
  · simp only [Bool.or_eq_true, beq_iff_eq] at htot
    rw [foldl_add_getD, Nat.zero_add, List.map_map] at htot
    exact htot
  · rw [List.pairwise_iff_getElem]
    intro i j hi hj hij p hp q hq
    rw [List.all_eq_true] at hpair
    have h1 := hpair i (List.mem_range.2 hi)
    rw [List.all_eq_true] at h1
    have h2 := h1 j (List.mem_range.2 hj)
    rw [if_pos hij, List.all_eq_true] at h2
    have hgi : (R10F.Arr17C.chunks4 obs).getD i (0, 0, 0, 0) = (R10F.Arr17C.chunks4 obs)[i] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    have hgj : (R10F.Arr17C.chunks4 obs).getD j (0, 0, 0, 0) = (R10F.Arr17C.chunks4 obs)[j] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
    rw [hgi, hgj] at h2
    have h3 := h2 p hp
    rw [List.all_eq_true] at h3
    have h4 := h3 q hq
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h4
    obtain ⟨⟨⟨h5, h6⟩, h7⟩, h8⟩ := h4
    exact ⟨h5, h6, h7, h8⟩

/-- **The narrowed FAM kill is sound.** -/
theorem famSoundN_proved (H : HK.HKData G) : FamSoundN H := by
  intro D R a obs hL hocc hk
  obtain ⟨r0, c, hR, hW0⟩ := R10F.Arr17C.wordAt_live hL
  obtain ⟨⟨hf, -⟩, ⟨p, hv⟩, -⟩ := hL
  have hW := wordOK_live hv hW0
  have hS := slotOK_live hf hv hR hW0
  obtain ⟨hval, htot, hP⟩ := famKill_facts hk
  unfold famOccurs at hocc
  rw [List.all_eq_true] at hocc
  generalize hos : R10F.Arr17C.chunks4 obs = os at hval htot hP hocc
  have hdata : ∀ o ∈ os, ∃ st len, st < 17 ∧ 1 ≤ len ∧ len ≤ 16 ∧
      (∀ i < len, (st + i) % 17 ∈ R10F.Arr17C.objPos (R10F.Arr17C.slots a.cls a.ori a.gl 0) o) ∧
      ∀ t < 17, ∃ B : FaceBlock V, B.OK H (H.ρ.fdart D (r0 + t)) ∧ B.s = (st + 17 - t) % 17 ∧
        B.p = len + 1 ∧
        B.W.length - B.p = (R10F.Arr17C.objVal (R10F.Arr17C.slots a.cls a.ori a.gl 0) a.word o).getD 0 ∧
        ∀ x ∈ B.W, (∃ k ∈ List.range' B.s (B.p - 1), x ∈ H.ρ.faceVerts (H.ρ.nbr (H.ρ.fdart D (r0 + t)) k)) ∨
          ∃ y1 y2, y1 ≠ y2 ∧ G.Adj x y1 ∧ G.Adj x y2 ∧
            (∃ k ∈ List.range' B.s (B.p - 1), y1 ∈ H.ρ.faceVerts (H.ρ.nbr (H.ρ.fdart D (r0 + t)) k)) ∧
            (∃ k ∈ List.range' B.s (B.p - 1), y2 ∈ H.ρ.faceVerts (H.ρ.nbr (H.ρ.fdart D (r0 + t)) k)) := by
    intro o ho
    obtain ⟨v, hov⟩ := hval o ho
    obtain ⟨st, len, h1, h2, h3, h4, h5⟩ :=
      objData hf hR hv hW hS o.1 o.2.1 o.2.2.1 o.2.2.2 v hov (hocc o ho)
    refine ⟨st, len, h1, h2, h3, h4, fun t ht => ?_⟩
    obtain ⟨B, hB1, hB2, hB3, hB4, hB5⟩ := h5 t ht
    refine ⟨B, hB1, hB2, hB3, ?_, hB5⟩
    rw [hB4, hov, Option.getD_some]
  choose! ST LEN hSL using hdata
  have hne : os ≠ [] := by
    intro h
    rw [h] at htot
    simp at htot
  obtain ⟨o0, rest, hcons⟩ := List.exists_cons_of_ne_nil hne
  have ho0 : o0 ∈ os := by rw [hcons]; exact List.mem_cons_self
  obtain ⟨t, ht_def⟩ : ∃ t, t = ST o0 := ⟨_, rfl⟩
  obtain ⟨ht, h20, h30, h40, -⟩ := hSL o0 ho0
  rw [← ht_def] at ht
  have hp0 : (ST o0 + 0) % 17 ∈ R10F.Arr17C.objPos (R10F.Arr17C.slots a.cls a.ori a.gl 0) o0 :=
    h40 0 (by omega)
  have hP' := hP
  rw [hcons] at hP'
  have hP0 := (List.pairwise_cons.1 hP').1
  -- no block passes the position 16
  have hendo : ∀ o ∈ os, (ST o + 17 - t) % 17 + LEN o ≤ 16 := by
    intro o ho
    obtain ⟨h1, h2, h3, h4, -⟩ := hSL o ho
    have ho' := ho
    rw [hcons] at ho'
    rcases List.mem_cons.1 ho' with h0 | hr
    · rw [h0]
      rw [h0] at h3
      omega
    · by_contra hcon
      have hi : 16 - (ST o + 17 - t) % 17 < LEN o := by omega
      have hq := h4 _ hi
      have := (hP0 o hr _ hp0 _ hq).2.2.1
      apply this
      omega
  have hB : ∀ o ∈ os, ∃ B : FaceBlock V, B.OK H (H.ρ.fdart D (r0 + t)) ∧ B.s = (ST o + 17 - t) % 17 ∧
      B.p = LEN o + 1 ∧
      B.W.length - B.p = (R10F.Arr17C.objVal (R10F.Arr17C.slots a.cls a.ori a.gl 0) a.word o).getD 0 ∧
      ∀ x ∈ B.W, (∃ k ∈ List.range' B.s (B.p - 1), x ∈ H.ρ.faceVerts (H.ρ.nbr (H.ρ.fdart D (r0 + t)) k)) ∨
        ∃ y1 y2, y1 ≠ y2 ∧ G.Adj x y1 ∧ G.Adj x y2 ∧
          (∃ k ∈ List.range' B.s (B.p - 1), y1 ∈ H.ρ.faceVerts (H.ρ.nbr (H.ρ.fdart D (r0 + t)) k)) ∧
          (∃ k ∈ List.range' B.s (B.p - 1), y2 ∈ H.ρ.faceVerts (H.ρ.nbr (H.ρ.fdart D (r0 + t)) k)) :=
    fun o ho => (hSL o ho).2.2.2.2 t ht
  haveI : Nonempty (FaceBlock V) := ⟨⟨0, 0, []⟩⟩
  choose! BL hBL using hB
  have hf2 : H.ρ.faceLen (H.ρ.face (H.ρ.fdart D (r0 + t))) = 17 := by rw [H.ρ.face_fdart]; exact hf
  refine famBlocks_false H (H.ρ.fdart D (r0 + t)) hf2 (os.map BL) (fun b => List.range' b.s (b.p - 1))
    ?_ ?_ ?_ ?_ ?_
  · intro b hb
    obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hb
    exact (hBL o ho).1
  · intro b hb
    obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hb
    obtain ⟨-, hs, hp, -⟩ := hBL o ho
    rw [hs, hp]
    have := hendo o ho
    omega
  · intro b hb x hx
    obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hb
    exact (hBL o ho).2.2.2.2 x hx
  · rw [List.pairwise_map]
    refine hP.imp_of_mem fun {o o'} ho ho' hR0 => ⟨?_, ?_⟩
    · obtain ⟨-, hs, hp, -⟩ := hBL o ho
      obtain ⟨-, hs', hp', -⟩ := hBL o' ho'
      rw [hs, hp, hs', hp']
      obtain ⟨h1, h2, h3, h4, -⟩ := hSL o ho
      obtain ⟨h1', h2', h3', h4', -⟩ := hSL o' ho'
      have e1 := hendo o ho
      have e2 := hendo o' ho'
      by_cases hle : (ST o + 17 - t) % 17 ≤ (ST o' + 17 - t) % 17
      · left
        by_contra hcon
        by_cases hin : (ST o' + 17 - t) % 17 < (ST o + 17 - t) % 17 + LEN o
        · have := (hR0 _ (h4 ((ST o' + 17 - t) % 17 - (ST o + 17 - t) % 17) (by omega)) _
            (h4' 0 (by omega))).1
          apply this
          omega
        · have := (hR0 _ (h4 (LEN o - 1) (by omega)) _ (h4' 0 (by omega))).2.1
          apply this
          omega
      · right
        by_contra hcon
        by_cases hin : (ST o + 17 - t) % 17 < (ST o' + 17 - t) % 17 + LEN o'
        · have := (hR0 _ (h4 0 (by omega)) _
            (h4' ((ST o + 17 - t) % 17 - (ST o' + 17 - t) % 17) (by omega))).1
          apply this
          omega
        · have := (hR0 _ (h4 0 (by omega)) _ (h4' (LEN o' - 1) (by omega))).2.2.1
          apply this
          omega
    · intro k hk k' hk'
      obtain ⟨-, hs, hp, -⟩ := hBL o ho
      obtain ⟨-, hs', hp', -⟩ := hBL o' ho'
      have hk2 : k ∈ List.range' (BL o).s ((BL o).p - 1) := hk
      have hk2' : k' ∈ List.range' (BL o').s ((BL o').p - 1) := hk'
      rw [hs, hp, List.mem_range'_1] at hk2
      rw [hs', hp', List.mem_range'_1] at hk2'
      obtain ⟨h1, -, -, h4, -⟩ := hSL o ho
      obtain ⟨h1', -, -, h4', -⟩ := hSL o' ho'
      have hpk := h4 (k - (ST o + 17 - t) % 17) (by omega)
      have hqk := h4' (k' - (ST o' + 17 - t) % 17) (by omega)
      have hc := (hR0 _ hpk _ hqk).2.2.2
      have hna := cna_nadj H D hf r0 _ a.word hW hS _ _ (Nat.mod_lt _ (by norm_num))
        (Nat.mod_lt _ (by norm_num)) hc
      rw [nbr_rebase H D hf r0 t k ((ST o + (k - (ST o + 17 - t) % 17)) % 17) (by omega),
        nbr_rebase H D hf r0 t k' ((ST o' + (k' - (ST o' + 17 - t) % 17)) % 17) (by omega)]
      exact hna
  · rw [List.map_map]
    have heq : os.map ((fun b : FaceBlock V => b.W.length - b.p) ∘ BL) =
        os.map fun o => (R10F.Arr17C.objVal (R10F.Arr17C.slots a.cls a.ori a.gl 0) a.word o).getD 0 :=
      List.map_congr_left fun o ho => (hBL o ho).2.2.2.1
    rw [heq]
    exact htot

end Erdos64.Planar.Top.T54M

end

#print axioms Erdos64.Planar.Top.T54M.famKill_facts
#print axioms Erdos64.Planar.Top.T54M.famSoundN_proved
