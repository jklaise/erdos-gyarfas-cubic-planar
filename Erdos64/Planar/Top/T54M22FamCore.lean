/-
Erdős Problem 64 for cubic planar graphs: the FAM core with the cross non-adjacency as a parameter (agent T54M,
2026-12-10).
-/
module

public import Erdos64.Planar.Top.T54M22FamN6
public import Erdos64.Planar.Top.T54M22Occ

/-!
# `famCore`

`famCore`: a live arrangement, a realisation `hR` (start `r0`, clusters `c`), and a FAM record whose objects have
values (`hval`) summing to 15 or 47 (`hsum`), with occurring cluster pairs (`hocc`), and pairwise: positions
distinct, not next to each other, faces NOT adjacent (`hNA`, the parameter): False.
* `famSoundN_of_core`: the instance with `cnaQ` (`cna_nadj`) gives `FamSoundN` again.
* `famOccurs_eq_L`: `famOccurs` is the light `famOccursL` (Top/T54M22Occ.lean), by `rfl`.
-/

@[expose] public section

namespace Erdos64.Planar.Top.T54M

open SimpleGraph Finset HK.S5 HK.S3 Top.Brg Erdos64.Planar.Top.R10F.Arr17K

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem famOccurs_eq_L (sl : List R10F.Arr17C.Slot) (obs : List ℕ) : famOccurs sl obs = famOccursL sl obs := rfl

/-- **The FAM core** (cross non-adjacency as the parameter `hNA`). -/
theorem famCore (H : HK.HKData G) (D : G.Dart) (R : Finset (Cluster H (H.ρ.face D))) (a : Arr)
    (hL : R10F.Arr17C.Live H D R a) {r0 : ℕ} {c : ℕ → Cluster H (H.ρ.face D)}
    (hR : R10F.Arr17C.RealisesWith H D R a r0 c) (obs : List ℕ)
    (hocc : famOccurs (R10F.Arr17C.slots a.cls a.ori a.gl 0) obs = true)
    (hval : ∀ o ∈ R10F.Arr17C.chunks4 obs, ∃ v, R10F.Arr17C.objVal (R10F.Arr17C.slots a.cls a.ori a.gl 0) a.word o = some v)
    (hsum : ((R10F.Arr17C.chunks4 obs).map fun o => (R10F.Arr17C.objVal (R10F.Arr17C.slots a.cls a.ori a.gl 0) a.word o).getD 0).sum = 15 ∨
      ((R10F.Arr17C.chunks4 obs).map fun o => (R10F.Arr17C.objVal (R10F.Arr17C.slots a.cls a.ori a.gl 0) a.word o).getD 0).sum = 47)
    (hNA : (R10F.Arr17C.chunks4 obs).Pairwise fun o o' => ∀ p ∈ R10F.Arr17C.objPos (R10F.Arr17C.slots a.cls a.ori a.gl 0) o,
      ∀ q ∈ R10F.Arr17C.objPos (R10F.Arr17C.slots a.cls a.ori a.gl 0) o', p ≠ q ∧ (q + 17 - p) % 17 ≠ 1 ∧ (q + 17 - p) % 17 ≠ 16 ∧
        ¬ H.FaceAdj (H.ρ.nbr D (r0 + p)) (H.ρ.nbr D (r0 + q))) : False := by
  obtain ⟨⟨hf, -⟩, ⟨p, hv⟩, -⟩ := hL
  have hW0 : ∀ j < 17, (getW a.word j ≠ 0 → H.ρ.faceLen (H.ρ.nbr D (r0 + j)) = getW a.word j) ∧
      (getW a.word j = 0 → 11 ≤ H.ρ.faceLen (H.ρ.nbr D (r0 + j))) :=
    fun j hj => R10F.Arr17C.wordAt hv hR j hj
  have hW := wordOK_live hv hW0
  have hS := slotOK_live hf hv hR hW0
  unfold famOccurs at hocc
  rw [List.all_eq_true] at hocc
  generalize hos : R10F.Arr17C.chunks4 obs = os at hval hsum hNA hocc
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
    rw [h] at hsum
    simp at hsum
  obtain ⟨o0, rest, hcons⟩ := List.exists_cons_of_ne_nil hne
  have ho0 : o0 ∈ os := by rw [hcons]; exact List.mem_cons_self
  obtain ⟨t, ht_def⟩ : ∃ t, t = ST o0 := ⟨_, rfl⟩
  obtain ⟨ht, h20, h30, h40, -⟩ := hSL o0 ho0
  rw [← ht_def] at ht
  have hp0 : (ST o0 + 0) % 17 ∈ R10F.Arr17C.objPos (R10F.Arr17C.slots a.cls a.ori a.gl 0) o0 :=
    h40 0 (by omega)
  have hP' := hNA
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
    refine hNA.imp_of_mem fun {o o'} ho ho' hR0 => ⟨?_, ?_⟩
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
      have hna := (hR0 _ hpk _ hqk).2.2.2
      rw [nbr_rebase H D hf r0 t k ((ST o + (k - (ST o + 17 - t) % 17)) % 17) (by omega),
        nbr_rebase H D hf r0 t k' ((ST o' + (k' - (ST o' + 17 - t) % 17)) % 17) (by omega)]
      exact hna
  · rw [List.map_map]
    have heq : os.map ((fun b : FaceBlock V => b.W.length - b.p) ∘ BL) =
        os.map fun o => (R10F.Arr17C.objVal (R10F.Arr17C.slots a.cls a.ori a.gl 0) a.word o).getD 0 :=
      List.map_congr_left fun o ho => (hBL o ho).2.2.2.1
    rw [heq]
    exact hsum

/-- The positions of an object with a value are below 17. -/
theorem objPos_lt {p0 : List ℕ} {a : Arr} (hv : validArr p0 a = true) (o : ℕ × ℕ × ℕ × ℕ) (v : ℕ)
    (hov : R10F.Arr17C.objVal (R10F.Arr17C.slots a.cls a.ori a.gl 0) a.word o = some v) : ∀ q ∈ R10F.Arr17C.objPos (R10F.Arr17C.slots a.cls a.ori a.gl 0) o, q < 17 := by
  obtain ⟨k, a', b, v'⟩ := o
  intro q hq
  by_cases hk0 : k = 0
  · subst hk0
    rw [objPos_face, List.mem_singleton] at hq
    rw [objVal_face, Option.ite_none_right_eq_some] at hov
    obtain ⟨hkn, -⟩ := hov
    rw [hq]
    by_contra hc
    have h0 := getW_big (word_lt hv) (show 17 ≤ a' by omega)
    unfold R10F.Arr17C.known at hkn
    rw [h0] at hkn
    exact absurd hkn (by decide)
  by_cases hk1 : k = 1
  · subst hk1
    rw [objPos_run, List.mem_map] at hq
    obtain ⟨i, -, rfl⟩ := hq
    exact Nat.mod_lt _ (by norm_num)
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
  rw [objPos_clu, List.mem_filter, List.mem_range] at hq
  exact hq.1

/-- **The CNA instance of `famCore`** gives `FamSoundN` again. -/
theorem famSoundN_of_core (H : HK.HKData G) : FamSoundN H := by
  intro D R a obs hL hocc hk
  obtain ⟨r0, c, hR, hW0⟩ := R10F.Arr17C.wordAt_live hL
  have hL' := hL
  obtain ⟨⟨hf, -⟩, ⟨p0, hv⟩, -⟩ := hL'
  have hW := wordOK_live hv hW0
  have hS := slotOK_live hf hv hR hW0
  obtain ⟨hval, htot, hP⟩ := famKill_facts hk
  refine famCore H D R a hL hR obs hocc hval htot ?_
  refine hP.imp_of_mem fun {o o'} ho ho' h => fun p hp q hq => ?_
  obtain ⟨h1, h2, h3, h4⟩ := h p hp q hq
  obtain ⟨v, hov⟩ := hval o ho
  obtain ⟨v', hov'⟩ := hval o' ho'
  exact ⟨h1, h2, h3, cna_nadj H D hf r0 _ a.word hW hS p q (objPos_lt hv o v hov p hp) (objPos_lt hv o' v' hov' q hq) h4⟩

end Erdos64.Planar.Top.T54M

end

#print axioms Erdos64.Planar.Top.T54M.famCore
#print axioms Erdos64.Planar.Top.T54M.famSoundN_of_core
