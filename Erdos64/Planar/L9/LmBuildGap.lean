/-
Erdős Problem 64 for cubic planar graphs: builder soundness of the local models, part 6 (agent R3P, 2026-12-10):
the gap-face layout (`psiL` reads every position of a modelled gap face).
-/
module

public import Erdos64.Planar.L9.LmBuildCtx

/-!
# Builder soundness, part 6: the gap-face layout

`gap_layout`: for a modelled gap face `p` (gap position of the template, known class, cycle defined), the face
across the f-edge `p`, read from the reversed f-dart, has the length of the model cycle and at every position the
vertex `psiL` of the model label: `v (p+1)`, `v p`, the forced arc R of the slot ending at `p` (or the spoke end at
`p`), the fresh labels, the forced arc L of the slot starting at `p + 1` read backwards (or the spoke end at
`p + 1`).
-/

@[expose] public section

namespace Erdos64.Planar.L9

open SimpleGraph Erdos64.Planar HK.S3
open Erdos64.Planar.Top.R10F.Arr17K (Arr startOf chainOf getW build gapClass)

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem endAt_spec {a : Arr} {p s : ℕ} (h : endAt a p = some s) :
    s < a.cls.length ∧ (startOf a s + slotL a s) % 17 = p := by
  unfold endAt at h
  refine ⟨List.mem_range.1 (List.mem_of_find?_eq_some h), ?_⟩
  have := List.find?_some h
  simpa using this

theorem startAt_spec {a : Arr} {q s : ℕ} (h : startAt a q = some s) :
    s < a.cls.length ∧ startOf a s % 17 = q := by
  unfold startAt at h
  refine ⟨List.mem_range.1 (List.mem_of_find?_eq_some h), ?_⟩
  have := List.find?_some h
  simpa using this

theorem gapClass_known {m v : ℕ} (hv : gapKnown v = true) (h : gapClass m = v) : m = v := by
  unfold gapKnown at hv
  simp only [Bool.or_eq_true, beq_iff_eq] at hv
  unfold gapClass at h
  split_ifs at h with h1 h2
  · exact h
  · omega
  · omega

theorem gapClass_zero {m : ℕ} (h : gapClass m = 0) : 11 ≤ m := by
  unfold gapClass at h
  split_ifs at h with h1 h2
  · omega
  · exact h2

theorem gapCyc_some {a : Arr} {p : ℕ} {cyc : List Lab} (h : gapCyc a p = some cyc) :
    ∃ l r, leftSide a p = some l ∧ rightSide a p = some r ∧ 2 + l.length + r.length ≤ getW a.word p ∧
      cyc = [Lab.f ((p + 1) % 17), Lab.f p] ++ l ++
        (List.range (getW a.word p - 2 - l.length - r.length)).map (Lab.g p) ++ r.reverse := by
  unfold gapCyc at h
  rcases hL : leftSide a p with _ | l <;> rcases hR : rightSide a p with _ | r <;> rw [hL, hR] at h
  · simp at h
  · simp at h
  · simp at h
  · simp only at h
    by_cases hfit : 2 + l.length + r.length ≤ getW a.word p
    · rw [if_pos hfit] at h
      exact ⟨l, r, rfl, rfl, hfit, (Option.some.inj h).symm⟩
    · rw [if_neg hfit] at h
      cases h

namespace RCtx

variable {H : HK.HKData G} {D : G.Dart} {a : Arr}

/-- The labels after `v p` on the gap face `p`. -/
theorem left_layout (X : RCtx H D a) {p : ℕ} (hp : p < 17) (hok : ∀ s < a.cls.length, slotOK a s = true)
    {l : List Lab} (hL : leftSide a p = some l) {j : ℕ} (hj : j < l.length) :
    H.ρ.fvert (H.ρ.fdart D p).symm (2 + j) = X.psiL (l.getD j default) := by
  unfold leftSide at hL
  by_cases hg : isGapPos a ((p + 16) % 17) = true
  · rw [if_pos hg] at hL
    cases hL
    simp only [List.length_cons, List.length_nil] at hj
    obtain rfl : j = 0 := by omega
    show H.ρ.fvert (H.ρ.fdart D p).symm (2 + 0) = (H.ρ.spoke D p).snd
    exact gap_fvert2 H D p
  · rw [if_neg hg] at hL
    obtain ⟨s, hs, hl⟩ := Option.map_eq_some_iff.1 hL
    subst hl
    try dsimp only at hj ⊢
    obtain ⟨hsl, hsp⟩ := endAt_spec hs
    obtain ⟨-, hpl, -, hR, -⟩ := slotOK_parts (hok s hsl)
    have hR' : arcOKR (X.c s).T = true := by rw [X.hT s hsl]; exact hR
    simp only [List.length_map, List.length_tail] at hj
    have hj' : j + 1 < (arcR (X.c s).T).length := by rw [X.hT s hsl]; omega
    obtain ⟨-, h2⟩ := gap_arcR (X.c s) hR' j hj'
    have he : H.ρ.fdart (X.c s).d₀ ((X.c s).T.path.length - 1) = H.ρ.fdart D p := by
      rw [X.fdart_slot hsl, X.hT s hsl, hpl]
      apply X.fdart_mod17
      omega
    rw [he] at h2
    have hjl : j < ((arcR (slotT a s)).tail.map (labOf a s)).length := by simp; omega
    rw [show 2 + j = j + 1 + 1 by omega, ← H.ρ.snd_fdart, h2,
      getD_eq_getElem' _ _ hjl, List.getElem_map, List.getElem_tail, X.psiL_labOf hsl]
    congr 1
    rw [X.hT s hsl]
    exact getD_eq_getElem' _ _ (by omega)

/-- The labels after `v (p + 1)` on the gap face `p`, read backwards from the end of the cycle. -/
theorem right_layout (X : RCtx H D a) {p : ℕ} (hp : p < 17) (hok : ∀ s < a.cls.length, slotOK a s = true)
    {r : List Lab} (hR : rightSide a p = some r) {n : ℕ} (hn : H.ρ.faceLen (H.ρ.nbr D p) = n)
    (hrn : r.length + 2 ≤ n) {j : ℕ} (hj : j < r.length) :
    H.ρ.fvert (H.ρ.fdart D p).symm (n - 1 - j) = X.psiL (r.getD j default) := by
  unfold rightSide at hR
  by_cases hg : isGapPos a ((p + 1) % 17) = true
  · rw [if_pos hg] at hR
    cases hR
    simp only [List.length_cons, List.length_nil] at hj
    obtain rfl : j = 0 := by omega
    have h := gap_fvert_last H D p
    rw [hn] at h
    show H.ρ.fvert (H.ρ.fdart D p).symm (n - 1 - 0) = (H.ρ.spoke D ((p + 1) % 17)).snd
    rw [Nat.sub_zero, h, X.spoke_mod (i := p + 1) (j := (p + 1) % 17) (by omega)]
  · rw [if_neg hg] at hR
    obtain ⟨s, hs, hr⟩ := Option.map_eq_some_iff.1 hR
    subst hr
    try dsimp only at hj ⊢
    obtain ⟨hsl, hsp⟩ := startAt_spec hs
    obtain ⟨-, -, -, -, hL⟩ := slotOK_parts (hok s hsl)
    have hL' : arcOKL (X.c s).T = true := by rw [X.hT s hsl]; exact hL
    simp only [List.length_map, List.length_tail] at hj hrn
    have hj' : j + 1 < (arcL (X.c s).T).length := by rw [X.hT s hsl]; omega
    obtain ⟨d, hd1, -, hd3⟩ := gap_arcL (X.c s) hL' j hj'
    have he : (H.ρ.fdart (X.c s).d₀ (H.ρ.faceLen (H.ρ.face (X.c s).d₀) - 1)).symm = (H.ρ.fdart D p).symm := by
      rw [X.faceLen_slot s, X.fdart_slot hsl]
      congr 1
      apply X.fdart_mod17
      omega
    rw [he] at hd3
    have hfl : H.ρ.faceLen (H.ρ.face (H.ρ.fdart D p).symm) = n := hn
    have hsub := fdart_sub_of H hd3 (by rw [hfl]; omega)
    rw [hfl] at hsub
    rw [show n - 1 - j = n - (j + 1) by omega]
    show (H.ρ.fdart (H.ρ.fdart D p).symm (n - (j + 1))).fst = _
    have hjl : j < ((arcL (slotT a s)).tail.map (labOf a s)).length := by simp; omega
    rw [hsub, hd1, getD_eq_getElem' _ _ hjl, List.getElem_map, List.getElem_tail,
      X.psiL_labOf hsl]
    congr 1
    rw [X.hT s hsl]
    exact getD_eq_getElem' _ _ (by omega)

/-- **The gap-face layout.** -/
theorem gap_layout (X : RCtx H D a) {p : ℕ} (hp : p < 17) (hok : ∀ s < a.cls.length, slotOK a s = true)
    {cyc : List Lab} (hcyc : gapCyc a p = some cyc) (hgp : isGapPos a p = true)
    (hkn : gapKnown (getW a.word p) = true) :
    H.ρ.faceLen (H.ρ.face (H.ρ.fdart D p).symm) = cyc.length ∧
      ∀ k < cyc.length, H.ρ.fvert (H.ρ.fdart D p).symm k = X.psiL (cyc.getD k default) := by
  obtain ⟨l, r, hL, hR, hfit, rfl⟩ := gapCyc_some hcyc
  have hn : H.ρ.faceLen (H.ρ.nbr D p) = getW a.word p := gapClass_known hkn (X.hgap p hp hgp)
  have hlenc : ([Lab.f ((p + 1) % 17), Lab.f p] ++ l ++
      (List.range (getW a.word p - 2 - l.length - r.length)).map (Lab.g p) ++ r.reverse).length =
      getW a.word p := by
    simp only [List.length_append, List.length_cons, List.length_nil, List.length_map, List.length_range,
      List.length_reverse]
    omega
  refine ⟨by rw [hlenc]; exact hn, ?_⟩
  apply getD_app4 (P := fun k x => H.ρ.fvert (H.ρ.fdart D p).symm k = X.psiL x)
  · intro k hk
    simp only [List.length_cons, List.length_nil] at hk
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
    · show H.ρ.fvert (H.ρ.fdart D p).symm 0 = H.ρ.fvert D ((p + 1) % 17)
      rw [gap_fvert0, X.fvert_mod]
    · show H.ρ.fvert (H.ρ.fdart D p).symm 1 = H.ρ.fvert D p
      exact gap_fvert1 H D p
  · intro j hj
    show H.ρ.fvert (H.ρ.fdart D p).symm (2 + j) = _
    exact X.left_layout hp hok hL hj
  · intro j hj
    have hjl : j < ((List.range (getW a.word p - 2 - l.length - r.length)).map (Lab.g p)).length := hj
    simp only [List.length_map, List.length_range] at hj
    rw [getD_eq_getElem' _ _ hjl, List.getElem_map, List.getElem_range]
    show H.ρ.fvert (H.ρ.fdart D p).symm (2 + l.length + j) =
      H.ρ.fvert (H.ρ.fdart D p).symm (2 + ((leftSide a p).getD []).length + j)
    rw [hL, Option.getD_some]
  · intro j hj
    have e : [Lab.f ((p + 1) % 17), Lab.f p].length + l.length +
        ((List.range (getW a.word p - 2 - l.length - r.length)).map (Lab.g p)).length + r.length - 1 - j =
        getW a.word p - 1 - j := by
      simp only [List.length_cons, List.length_nil, List.length_map, List.length_range]
      omega
    show H.ρ.fvert (H.ρ.fdart D p).symm _ = _
    rw [e]
    exact X.right_layout hp hok hR hn (by omega) hj

end RCtx

end Erdos64.Planar.L9

end

#print axioms Erdos64.Planar.L9.RCtx.left_layout
#print axioms Erdos64.Planar.L9.RCtx.right_layout
#print axioms Erdos64.Planar.L9.RCtx.gap_layout
