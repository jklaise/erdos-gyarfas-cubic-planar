/-
Erdős Problem 64 for cubic planar graphs: key 16 at 16/3 (Rule 5(b) off at both 3-rows) and I-72 for key 16
(agent T54M, 2026-12-03).
-/
module

public import Erdos64.Planar.Top.T54MRel
public import Erdos64.Planar.Top.T54MK31

/-!
# Key 16 at the value of Table 5.4

`hk16` is mirror-symmetric: the relabelling `0↔5, 1↔4, 2↔3, 6↔9, 7↔10, 8↔14, 11↔13` (12 fixed) maps it onto
`hk16.mirror` with the path in the same order. So a cluster of `Π_f` of one orientation gives a cluster of `Π_f` of
the other orientation with the same start dart and the same faces (`rel_iso`). Rule 5(b) is off at the 3-row on the
side `{10, 11, 14}` of each orientation (`k16f_r5`: row 3 of `hk16`, `k16t_r5`: row 1 of `hk16.mirror`), hence at
both 3-rows of each orientation: `chf ≤ 16/3` at every length `≥ 11` (`t54m_key16`). With rows `5, 3, 9, 3, 5` (no
inner 10-face) and `Exc10`: `16/3 + 1/6 + 1/6 = 17/3` (`l72_i72_k16X`).
-/

@[expose] public section

namespace Erdos64.Planar.Top.T54M

open SimpleGraph Finset HK.S5 HK.S3 Top.Brg L72

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The mirror type of a key is an oriented type. -/
theorem tdx_keyT_mem_t {k : ℕ} (h1 : 1 ≤ k) (h36 : k ≤ 36) : Tree.tdxKeyT k true ∈ orientedTypes := by
  have hlen : typeList.length = 36 := typeList_length
  have hk : k - 1 < typeList.length := by omega
  show (typeList.getD (k - 1) hk01).mirror ∈ orientedTypes
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
  exact List.mem_append_right _ (List.mem_map_of_mem (List.getElem_mem hk))

/-- The plain type of a key is an oriented type. -/
theorem tdx_keyT_mem_f {k : ℕ} (h1 : 1 ≤ k) (h36 : k ≤ 36) : Tree.tdxKeyT k false ∈ orientedTypes := by
  have hlen : typeList.length = 36 := typeList_length
  have hk : k - 1 < typeList.length := by omega
  show typeList.getD (k - 1) hk01 ∈ orientedTypes
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
  exact List.mem_append_left _ (List.getElem_mem hk)

/-- Key 16, plain: Rule 5(b) is off at row 1 (through the mirror relabelling and `k16t_r5`). -/
theorem k16f_r5b (H : HK.HKData G) {f : H.ρ.Face} (c : Cluster H f) (hc : c ∈ PiF H f)
    (h11 : 11 ≤ H.ρ.faceLen f) (hT : c.T = Tree.tdxKeyT 16 false) : ¬ R5bcond H (H.ρ.fdart c.d₀ 1).symm := by
  obtain ⟨c', hT', hd, hc'⟩ := rel_iso H c hc (Tree.tdxKeyT 16 true) (tdx_keyT_mem_t (by norm_num) (by norm_num))
    [5, 4, 3, 2, 1, 0, 9, 10, 14, 6, 7, 13, 12, 11, 8] [4, 3, 2, 1, 0] [3, 1, 7, 1, 3]
    (by rw [hT]; decide +kernel) (by rw [hT]; decide +kernel) (by rw [hT]; decide +kernel)
    (by rw [hT]; decide +kernel) (by rw [hT]; decide +kernel) (by rw [hT]; decide +kernel)
  rw [← hd]
  exact k16t_r5 H c' hc' h11 hT'

/-- Key 16, mirror: Rule 5(b) is off at row 3 (through the relabelling and `k16f_r5`). -/
theorem k16t_r5b (H : HK.HKData G) {f : H.ρ.Face} (c : Cluster H f) (hc : c ∈ PiF H f)
    (h11 : 11 ≤ H.ρ.faceLen f) (hT : c.T = Tree.tdxKeyT 16 true) : ¬ R5bcond H (H.ρ.fdart c.d₀ 3).symm := by
  obtain ⟨c', hT', hd, hc'⟩ := rel_iso H c hc (Tree.tdxKeyT 16 false) (tdx_keyT_mem_f (by norm_num) (by norm_num))
    [5, 4, 3, 2, 1, 0, 9, 10, 14, 6, 7, 13, 12, 11, 8] [4, 3, 2, 1, 0] [2, 2, 2, 2, 2]
    (by rw [hT]; decide +kernel) (by rw [hT]; decide +kernel) (by rw [hT]; decide +kernel)
    (by rw [hT]; decide +kernel) (by rw [hT]; decide +kernel) (by rw [hT]; decide +kernel)
  rw [← hd]
  exact k16f_r5 H c' hc' h11 hT'

/-- **Key 16 at the value of Table 5.4**: `chf ≤ 16/3` at every length `≥ 11` (both orientations). -/
theorem t54m_key16 (H : HK.HKData G) (d₀ : G.Dart) (hn : 11 ≤ H.ρ.faceLen (H.ρ.face d₀))
    (c : Cluster H (H.ρ.face d₀)) (hc : c ∈ PiF H (H.ρ.face d₀)) (m : Bool)
    (hT : c.T = Tree.tdxKeyT 16 m) : chf H c ≤ 16 / 3 := by
  have hS := pairsB H (H.ρ.faceLen (H.ρ.face d₀))
  have hcov := hcovB (H := H) (f := H.ρ.face d₀) 16 (by norm_num) (by norm_num) (by norm_num)
  have hlc : ∀ i < c.T.path.length, lnk H (H.ρ.spoke c.d₀ i).symm ≤ (fun _ => (1 : ℚ)) i :=
    fun i _ => S1315.lnk_le_one H _
  have hw0 : ∀ s, ([false, false, false, false, false] : List Bool).getD s false = false := by
    intro s
    rcases s with _ | _ | _ | _ | _ | s <;> rfl
  cases m
  · refine chf_driveX H d₀ hn _ hS c hc 16 false hT hcov [5, 3, 9, 3, 5] [true, true, true, true, true, true]
      [true, true, true, true, true] [false, false, false, false, false] [true, false, true, true, false]
      [true, false, true, true, false] (fun _ => 1) [false, true, false, true, false] (16 / 3)
      (fun ⟨s, hs⟩ => absurd hs (by rw [hw0]; decide)) hlc ?_ t54mdat_16f (by decide +kernel)
    intro j hj h3 h5
    have hj1 : j = 1 ∨ j = 3 := by
      rcases j with _ | _ | _ | _ | _ | j <;> simp at h5 ⊢
    rcases hj1 with rfl | rfl
    · exact k16f_r5b H c hc hn hT
    · exact k16f_r5 H c hc hn hT
  · refine chf_driveX H d₀ hn _ hS c hc 16 true hT hcov [5, 3, 9, 3, 5] [true, true, true, true, true, true]
      [true, true, true, true, true] [false, false, false, false, false] [true, false, true, true, false]
      [true, false, true, true, false] (fun _ => 1) [false, true, false, true, false] (16 / 3)
      (fun ⟨s, hs⟩ => absurd hs (by rw [hw0]; decide)) hlc ?_ t54mdat_16t (by decide +kernel)
    intro j hj h3 h5
    have hj1 : j = 1 ∨ j = 3 := by
      rcases j with _ | _ | _ | _ | _ | j <;> simp at h5 ⊢
    rcases hj1 with rfl | rfl
    · exact k16t_r5 H c hc hn hT
    · exact k16t_r5b H c hc hn hT

/-- **I-72 for key 16** (`CnsI72Key H 16`, the L72 named input), given `Exc10 H`. -/
theorem l72_i72_k16X (H : HK.HKData G) (hE : Exc10 H) : CnsI72Key H 16 := by
  intro d₀ hn c hc m hT
  have hle := t54m_key16 H d₀ (by omega) c hc m hT
  have hn1 : 1 ≤ H.ρ.faceLen (H.ρ.face d₀) := by omega
  have hp : c.T.path.length = 6 := by cases m <;> (rw [hT]; decide)
  have hrs : c.T.rowSizes = [5, 3, 9, 3, 5] := by cases m <;> (rw [hT]; decide)
  have hrow : S1315.rowChkP c.T := by
    cases m
    · rw [hT]; exact t54mdat_16f.1.2.2.2.1
    · rw [hT]; exact t54mdat_16t.1.2.2.2.1
  have hin : ∀ k, k + 1 < c.T.path.length → H.ρ.faceLen (H.ρ.nbr c.d₀ k) ≠ 10 := by
    intro k hk
    rw [S1315.nbr_len_row c hrow k hk, hrs]
    have hk' : k < 5 := by omega
    interval_cases k <;> decide
  have hb := block_le H hE d₀ c (by omega) hn1 hin
  have h0 := wv_le (H.ρ.faceLen (H.ρ.nbr c.d₀ (H.ρ.faceLen (H.ρ.face d₀) - 1)))
  have hk0 := wv_le (H.ρ.faceLen (H.ρ.nbr c.d₀ (c.T.path.length - 1)))
  unfold CnsI72
  rw [hp]
  rw [hp] at hb hk0
  push_cast
  linarith

end Erdos64.Planar.Top.T54M

end

#print axioms Erdos64.Planar.Top.T54M.k16f_r5b
#print axioms Erdos64.Planar.Top.T54M.k16t_r5b
#print axioms Erdos64.Planar.Top.T54M.t54m_key16
#print axioms Erdos64.Planar.Top.T54M.l72_i72_k16X
