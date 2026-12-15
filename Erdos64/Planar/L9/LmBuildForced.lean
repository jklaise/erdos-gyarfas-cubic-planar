/-
Erdős Problem 64 for cubic planar graphs: builder soundness of the local models, part 9 (agent R3P, 2026-12-10):
the common-end identifications (S17B R-f) hold in G.
-/
module

public import Erdos64.Planar.L9.LmBuildFaces

/-!
# Builder soundness, part 9: the forced identifications

`forced_sound`: for a slot with a common end `z` whose two end flanks are modelled, the vertex after `z` on the
flank after the slot equals the vertex before `z` on the flank before it (both are the third neighbour of `z`):
the arcs R and L end at `z` (`gap_arcR`, `gap_arcL`), and the inner type face at `z` fixes the turn there
(`rot_fstep`), so both flanks leave `z` by its third edge.
-/

@[expose] public section

namespace Erdos64.Planar.L9

open SimpleGraph Erdos64.Planar HK.S3
open Erdos64.Planar.Top.R10F.Arr17K (Arr startOf chainOf getW build gapClass)

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem arcOKL_len {T : ClusterType} (h : arcOKL T = true) : 2 ≤ (arcL T).length := by
  unfold arcOKL at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.1.1.1.1

theorem arcOKR_len {T : ClusterType} (h : arcOKR T = true) : 2 ≤ (arcR T).length := by
  unfold arcOKR at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.1.1.1.1

theorem rightSide_len {a : Arr} {p : ℕ} {r : List Lab} (hslot : ∀ s < a.cls.length, slotOK a s = true)
    (h : rightSide a p = some r) : 1 ≤ r.length := by
  unfold rightSide at h
  by_cases hg : isGapPos a ((p + 1) % 17) = true
  · rw [if_pos hg] at h
    cases h
    simp
  · rw [if_neg hg] at h
    obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨hsl, -⟩ := startAt_spec hs
    have := arcOKL_len (RCtx.slotOK_parts (hslot s hsl)).2.2.2.2
    simp only [List.length_map, List.length_tail]
    omega

theorem gp_mem {a : Arr} {W : List ℕ} {p : ℕ} (h : FD.gp p ∈ descs a W) : p ∈ W ∧ gapIn a p = true := by
  rcases mem_descs h with ⟨s, m, -, -, he⟩ | ⟨q, hq, hg, he⟩
  · cases he
  · cases he
    exact ⟨hq, hg⟩

theorem getD_mem_of_lt' {α : Type} {l : List α} {k : ℕ} (d : α) (hk : k < l.length) : l.getD k d ∈ l := by
  rw [getD_eq_getElem' _ _ hk]
  exact List.getElem_mem hk

namespace RCtx

variable {H : HK.HKData G} {D : G.Dart} {a : Arr}

/-- **The third neighbour of the common end**, read on both end flanks of the slot. -/
theorem common_end_geo (X : RCtx H D a) (hslot : ∀ s < a.cls.length, slotOK a s = true) {s : ℕ}
    (hs : s < a.cls.length) (hce : ceOK (slotT a s) = true) {nA : ℕ}
    (hnA : H.ρ.faceLen (H.ρ.nbr D ((startOf a s + 16) % 17)) = nA)
    (hbig : (arcL (slotT a s)).length + 1 ≤ nA) :
    H.ρ.fvert (H.ρ.fdart D ((startOf a s + slotL a s) % 17)).symm ((arcR (slotT a s)).length + 1) =
      H.ρ.fvert (H.ρ.fdart D ((startOf a s + 16) % 17)).symm (nA - (arcL (slotT a s)).length) := by
  obtain ⟨-, hpl, -, hR, hL⟩ := slotOK_parts (hslot s hs)
  have hTs := X.hT s hs
  rw [← hTs] at hce hbig hpl hR hL ⊢
  unfold ceOK at hce
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Option.isSome_iff_exists] at hce
  obtain ⟨⟨⟨h2L, h2R⟩, hz⟩, ⟨mf, kf⟩, hft⟩ := hce
  -- the flank after the slot (arc R)
  have heB : (H.ρ.fdart (X.c s).d₀ ((X.c s).T.path.length - 1)).symm =
      (H.ρ.fdart D ((startOf a s + slotL a s) % 17)).symm := by
    rw [X.fdart_slot hs, hpl]
    congr 1
    apply X.fdart_mod17
    omega
  obtain ⟨g1, g2⟩ := gap_arcR (X.c s) hR ((arcR (X.c s).T).length - 2) (by omega)
  rw [heB] at g1 g2
  rw [show (arcR (X.c s).T).length - 2 + 1 = (arcR (X.c s).T).length - 1 by omega] at g1 g2
  have hB : H.ρ.fvert (H.ρ.fdart D ((startOf a s + slotL a s) % 17)).symm ((arcR (X.c s).T).length + 1) =
      (H.ρ.rot (H.ρ.fdart (H.ρ.fdart D ((startOf a s + slotL a s) % 17)).symm
        ((arcR (X.c s).T).length - 1)).symm).snd := by
    rw [show (arcR (X.c s).T).length + 1 = (arcR (X.c s).T).length - 1 + 1 + 1 by omega, ← H.ρ.snd_fdart,
      H.ρ.fdart_succ, H.ρ.facePerm_apply]
  -- the flank before the slot (arc L)
  have heA : (H.ρ.fdart (X.c s).d₀ (H.ρ.faceLen (H.ρ.face (X.c s).d₀) - 1)).symm =
      (H.ρ.fdart D ((startOf a s + 16) % 17)).symm := by
    rw [X.faceLen_slot s, X.fdart_slot hs]
    congr 1
    apply X.fdart_mod17
    omega
  obtain ⟨d, hd1, hd2, hd3⟩ := gap_arcL (X.c s) hL ((arcL (X.c s).T).length - 2) (by omega)
  rw [heA] at hd3
  rw [show (arcL (X.c s).T).length - 2 + 1 = (arcL (X.c s).T).length - 1 by omega] at hd1 hd3
  have hfl : H.ρ.faceLen (H.ρ.face (H.ρ.fdart D ((startOf a s + 16) % 17)).symm) = nA := hnA
  have hsub := fdart_sub_of H hd3 (by rw [hfl]; omega)
  rw [hfl] at hsub
  have hpd : H.ρ.rot (H.ρ.fdart (H.ρ.fdart D ((startOf a s + 16) % 17)).symm
      (nA - (arcL (X.c s).T).length)).symm = d := by
    rw [← H.ρ.facePerm_apply, ← H.ρ.fdart_succ,
      show nA - (arcL (X.c s).T).length + 1 = nA - ((arcL (X.c s).T).length - 1) by omega]
    exact hsub
  have hA : H.ρ.fvert (H.ρ.fdart D ((startOf a s + 16) % 17)).symm (nA - (arcL (X.c s).T).length) =
      (H.ρ.rot (H.ρ.rot d)).snd := by
    rw [← hpd, H.ρ.rot_rot_rot H.cubic]
    rfl
  -- the inner type face at the common end
  obtain ⟨hmf, t0, t1, t2⟩ := tri_fvert (X.c s) (findTri_spec hft)
  have hrot : H.ρ.rot d = (H.ρ.fdart (H.ρ.fdart D ((startOf a s + slotL a s) % 17)).symm
      ((arcR (X.c s).T).length - 1)).symm := by
    apply rot_fstep H ((X.c s).dart ⟨mf, hmf⟩) kf
    · rw [hd1, t1]
    · rw [hd2, t0]
    · show (H.ρ.fdart (H.ρ.fdart D ((startOf a s + slotL a s) % 17)).symm ((arcR (X.c s).T).length - 1)).snd = _
      rw [g2, t1, hz]
    · show (H.ρ.fdart (H.ρ.fdart D ((startOf a s + slotL a s) % 17)).symm ((arcR (X.c s).T).length - 1)).fst = _
      rw [g1, t2]
  rw [hB, hA, hrot]

/-- **The forced identifications hold.** -/
theorem forced_sound (X : RCtx H D a) {W : List ℕ} (hok : lmOK a W = true) {x y : Lab}
    (h : (x, y) ∈ forcedPairs a W (descs a W)) :
    X.psiL x = X.psiL y ∧ (∃ d ∈ descs a W, x ∈ fdCyc a d) ∧ (∃ d ∈ descs a W, y ∈ fdCyc a d) := by
  obtain ⟨hW, hslot, -, -, -, -, hkn, -⟩ := lmOK_parts hok
  unfold forcedPairs at h
  obtain ⟨s, hsc, hfs⟩ := List.mem_filterMap.1 h
  have hs := mem_cinOf hsc
  simp only at hfs
  split at hfs
  · rename_i hc
    simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, beq_iff_eq] at hc
    obtain ⟨⟨⟨⟨⟨⟨hce, hAm⟩, hBm⟩, hgs⟩, hst⟩, hgB⟩, hen⟩ := hc
    rcases hcA : gapCyc a ((startOf a s + 16) % 17) with _ | cA <;>
      rcases hcB : gapCyc a ((startOf a s + slotL a s) % 17) with _ | cB <;>
      rw [hcA, hcB] at hfs <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at hfs
    obtain ⟨rfl, rfl⟩ := hfs
    have hAd : FD.gp ((startOf a s + 16) % 17) ∈ descs a W := List.mem_of_elem_eq_true hAm
    have hBd : FD.gp ((startOf a s + slotL a s) % 17) ∈ descs a W := List.mem_of_elem_eq_true hBm
    obtain ⟨hpAW, hgA⟩ := gp_mem hAd
    obtain ⟨hpBW, hgB'⟩ := gp_mem hBd
    have hisA : isGapPos a ((startOf a s + 16) % 17) = true := by
      have h' := hgA
      unfold gapIn at h'
      simp only [Bool.and_eq_true] at h'
      exact h'.1.1
    have hisB : isGapPos a ((startOf a s + slotL a s) % 17) = true := by
      have h' := hgB'
      unfold gapIn at h'
      simp only [Bool.and_eq_true] at h'
      exact h'.1.1
    obtain ⟨hlenA, hposA⟩ := X.gap_layout (hW _ hpAW) hslot hcA hisA (hkn _ hpAW hgA)
    obtain ⟨hlenB, hposB⟩ := X.gap_layout (hW _ hpBW) hslot hcB hisB (hkn _ hpBW hgB')
    obtain ⟨lA, rA, -, hrA, -, hcAeq⟩ := gapCyc_some hcA
    obtain ⟨lB, rB, hlB, hrB, -, hcBeq⟩ := gapCyc_some hcB
    have hrA' : rA = (arcL (slotT a s)).tail.map (labOf a s) := by
      unfold rightSide at hrA
      rw [show ((startOf a s + 16) % 17 + 1) % 17 = startOf a s % 17 by omega, hgs, hst] at hrA
      simp [← List.map_tail] at hrA
      exact hrA.symm
    have hlB' : lB = (arcR (slotT a s)).tail.map (labOf a s) := by
      unfold leftSide at hlB
      rw [hgB, hen] at hlB
      simp [← List.map_tail] at hlB
      exact hlB.symm
    have hrB1 := rightSide_len hslot hrB
    obtain ⟨-, -, -, hR, hL⟩ := slotOK_parts (hslot s hs)
    have h2L := arcOKL_len hL
    have h2R := arcOKR_len hR
    have hcAlen : cA.length = 2 + lA.length +
        (getW a.word ((startOf a s + 16) % 17) - 2 - lA.length - rA.length) + rA.length := by
      rw [hcAeq]
      simp only [List.length_append, List.length_cons, List.length_nil, List.length_map, List.length_range,
        List.length_reverse] <;> omega
    have hcBlen : cB.length = 2 + lB.length +
        (getW a.word ((startOf a s + slotL a s) % 17) - 2 - lB.length - rB.length) + rB.length := by
      rw [hcBeq]
      simp only [List.length_append, List.length_cons, List.length_nil, List.length_map, List.length_range,
        List.length_reverse] <;> omega
    rw [hrA'] at hcAlen
    rw [hlB'] at hcBlen
    simp only [List.length_map, List.length_tail] at hcAlen hcBlen
    have hidxB : (arcR (slotT a s)).length + 1 < cB.length := by omega
    have hidxA : cA.length - (arcL (slotT a s)).length < cA.length := by omega
    refine ⟨?_, ⟨_, hBd, ?_⟩, ⟨_, hAd, ?_⟩⟩
    · rw [← hposB _ hidxB, ← hposA _ hidxA]
      exact X.common_end_geo hslot hs hce hlenA (by omega)
    · show _ ∈ (gapCyc a ((startOf a s + slotL a s) % 17)).getD []
      rw [hcB, Option.getD_some]
      exact getD_mem_of_lt' _ hidxB
    · show _ ∈ (gapCyc a ((startOf a s + 16) % 17)).getD []
      rw [hcA, Option.getD_some]
      exact getD_mem_of_lt' _ hidxA
  · simp at hfs

end RCtx

end Erdos64.Planar.L9

end

#print axioms Erdos64.Planar.L9.RCtx.common_end_geo
#print axioms Erdos64.Planar.L9.RCtx.forced_sound
