/-
Erdős Problem 64 for cubic planar graphs: key 27 at faces of length at least 72, from the named input
`Key27End6` (agent L72, 2026-12-02).
-/
module

public import Erdos64.Planar.Top.L72Key32

/-!
# Key 27 without any (27,27) pair fact

Key 27 (`(6^3 6,6,3)`, rows `6, 6, 6, 3` in the plain orientation) cannot use the pairs `(27, 27)` at faces of
length 72 to 114 (two key-27 clusters of `Π_f` can overlap there, at the survivor placement of P341). The bound
used here needs no such pair:
* the links at the two spokes between a row touching the 3-face `TRI` (or the 3-row) and another 6-face are zero:
  the sender would be a 3-face next to a 6-face that already touches a 3-face of the type, so it is that 3-face
  (`item23_three`), a face of `c`; or a 5-face (Rule 11), whose maximal cluster contains a 5-face and so has a key
  other than 27, and the PROVED pair `(27, k')` puts the sender into `F(c)`; then `S1315.lnk_zero_of_free`;
* the end face next to the 3-row end is not a 6-face: the named input `Key27End6`;
* everything else as in `i72_gen` (own amounts, `T3`, links `lkBd`, R10 weights given `Exc10`), and the finite
  check `FinP` (maximum `13/3 ≤ 85/18`).
-/

@[expose] public section

namespace Erdos64.Planar.Top.L72

open SimpleGraph Finset HK.S5 HK.S3 Top.Brg

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **Named input `Key27End6`** (the 6-part of claim E of the M27 report, at faces of length at least `72`).
For every face `f` of length at least `72` and every cluster `c ∈ Π_f` of key 27, the face of `G` across the edge
of `f` next to the 3-row end of the path is not a 6-face: the edge after the path in the plain orientation (rows
`6, 6, 6, 3`), the edge before the path in the mirror orientation (rows `3, 6, 6, 6`).
Support (COMPUTED, not in Lean): if that face were a 6-face, it and the 3-row would form a cluster of type `(6,3)`
or `(3,6)`; its maximal cluster `Y ∈ Π_f` meets the path of `c`. If `Y` has a key other than 27, the PROVED pair
`(27, key Y)` gives `F(c) = F(Y)`, which the type 27 excludes (window W1). If `Y` has key 27, the two clusters
overlap at the `(27,27)` placement `(o = 1, a = 3)` of `TdxPairAt` (canonical placement `(a = 7, d = -1)` of the
M27 report), which P341 refuted at every length (M27 report section 10.1, step 6); agent S17B confirmed this
independently at `k = 17` only. It is not the survivor placement `(2, -1)`. -/
def Key27End6 (H : HK.HKData G) : Prop :=
  ∀ d₀ : G.Dart, 72 ≤ H.ρ.faceLen (H.ρ.face d₀) → ∀ c ∈ PiF H (H.ρ.face d₀),
    (c.T = Tree.tdxKeyT 27 false → H.ρ.faceLen (H.ρ.nbr c.d₀ (c.T.path.length - 1)) ≠ 6) ∧
    (c.T = Tree.tdxKeyT 27 true → H.ρ.faceLen (H.ρ.nbr c.d₀ (H.ρ.faceLen (H.ρ.face d₀) - 1)) ≠ 6)

/-! ### The tail of the driver, with the facts as hypotheses -/

theorem i72_tail (H : HK.HKData G) (hE : Exc10 H) (d₀ : G.Dart) (hn : 11 ≤ H.ρ.faceLen (H.ρ.face d₀))
    (c : Cluster H (H.ρ.face d₀)) (rs : List ℕ) (sf o4 w0 wk : List Bool)
    (hrs : c.T.rowSizes = rs) (hpl : c.T.path.length = rs.length + 1) (hl1 : 1 ≤ rs.length)
    (hrow : S1315.rowChkP c.T) (hno10 : ∀ j < rs.length, rs.getD j 0 ≠ 10)
    (hsf : ∀ i < c.T.path.length, sf.getD i false = true → lnk H (H.ρ.spoke c.d₀ i).symm = 0)
    (hO : ∀ j, j + 1 < c.T.path.length → c.T.rowSizes.getD j 0 = 5 → o4.getD j false = true →
      dir H (H.ρ.fdart c.d₀ j).symm ≤ 1 / 3)
    (hA : AllowP rs w0 wk (cl (H.ρ.faceLen (H.ρ.nbr c.d₀ (H.ρ.faceLen (H.ρ.face d₀) - 1))))
      (cl (H.ρ.faceLen (H.ρ.nbr c.d₀ (c.T.path.length - 1)))))
    (hfin : FinP rs sf o4 w0 wk) : CnsI72 H d₀ c := by
  have hp : 2 ≤ c.T.path.length := by omega
  have hno10' : ∀ j, j + 1 < c.T.path.length → c.T.rowSizes.getD j 0 ≠ 10 := by
    intro j hj
    rw [hrs]
    exact hno10 j (by omega)
  have hgen := i72_gen H hE d₀ hn c sf o4 hp hrow hno10' hsf hO
  have htab : ∀ x y : ℕ, tabR c.T.rowSizes c.T.path.length sf o4 x y = tabR rs (rs.length + 1) sf o4 x y := by
    intro x y
    rw [hrs, hpl]
  rw [htab] at hgen
  have hx0 := H.three_le_faceLen (H.ρ.nbr c.d₀ (H.ρ.faceLen (H.ρ.face d₀) - 1))
  have hxk := H.three_le_faceLen (H.ρ.nbr c.d₀ (c.T.path.length - 1))
  have ha : cl (H.ρ.faceLen (H.ρ.nbr c.d₀ (H.ρ.faceLen (H.ρ.face d₀) - 1))) - 3 + 3 =
      cl (H.ρ.faceLen (H.ρ.nbr c.d₀ (H.ρ.faceLen (H.ρ.face d₀) - 1))) := by unfold cl; omega
  have hb : cl (H.ρ.faceLen (H.ρ.nbr c.d₀ (c.T.path.length - 1))) - 3 + 3 =
      cl (H.ρ.faceLen (H.ρ.nbr c.d₀ (c.T.path.length - 1))) := by unfold cl; omega
  unfold FinP at hfin
  have hf := hfin (cl (H.ρ.faceLen (H.ρ.nbr c.d₀ (H.ρ.faceLen (H.ρ.face d₀) - 1))) - 3) (by unfold cl; omega)
    (cl (H.ρ.faceLen (H.ρ.nbr c.d₀ (c.T.path.length - 1))) - 3) (by unfold cl; omega) (by rw [ha, hb]; exact hA)
  rw [ha, hb] at hf
  unfold CnsI72
  have hpq : ((c.T.path.length : ℕ) : ℚ) = ((rs.length + 1 : ℕ) : ℚ) := by rw [hpl]
  rw [hpq]
  linarith

/-! ### The sender of a link and the faces of the spoke -/

/-- The sender of the link at the spoke `x.symm` is adjacent to the face of `x`. -/
theorem sender_adj_first (H : HK.HKData G) (x : G.Dart) :
    H.FaceAdj (H.ρ.face x) (H.ρ.face (H.ρ.rot (H.ρ.rot x))) := by
  refine ⟨(H.ρ.rot (H.ρ.rot x)).edge, ?_, H.ρ.edge_mem_faceEdges _⟩
  have e : H.ρ.face (H.ρ.rot (H.ρ.rot x)).symm = H.ρ.face x := by
    rw [← H.ρ.face_rot, H.ρ.rot_rot_rot H.cubic]
  rw [← e]
  exact H.ρ.edge_mem_faceEdges_symm _

/-- The sender of the link at the spoke `x.symm` is adjacent to the face of `x.symm`. -/
theorem sender_adj_last (H : HK.HKData G) (x : G.Dart) (len : ℕ)
    (hlen : H.ρ.faceLen (H.ρ.face (H.ρ.rot (H.ρ.rot x))) = len + 1) :
    H.FaceAdj (H.ρ.face x.symm) (H.ρ.face (H.ρ.rot (H.ρ.rot x))) := by
  have hp : H.ρ.facePerm (H.ρ.fdart (H.ρ.rot (H.ρ.rot x)) len) = H.ρ.rot (H.ρ.rot x) := by
    rw [← H.ρ.fdart_succ]
    have h2 := H.ρ.fdart_faceLen (H.ρ.rot (H.ρ.rot x))
    rw [hlen] at h2
    exact h2
  rw [H.ρ.facePerm_apply] at hp
  have hq : (H.ρ.fdart (H.ρ.rot (H.ρ.rot x)) len).symm = H.ρ.rot x := by
    have h3 := congrArg (fun y => H.ρ.rot (H.ρ.rot y)) hp
    simp only [H.ρ.rot_rot_rot H.cubic] at h3
    exact h3
  refine ⟨(H.ρ.fdart (H.ρ.rot (H.ρ.rot x)) len).edge, ?_, ?_⟩
  · have h := H.ρ.edge_mem_faceEdges_symm (H.ρ.fdart (H.ρ.rot (H.ρ.rot x)) len)
    rw [hq, H.ρ.face_rot] at h
    exact h
  · have h := H.ρ.edge_mem_faceEdges (H.ρ.fdart (H.ρ.rot (H.ρ.rot x)) len)
    rw [H.ρ.face_fdart] at h
    exact h

/-- Two type faces whose darts are reverses are adjacent. -/
theorem faceAdj_of_tdart {H : HK.HKData G} {F : H.ρ.Face} (c : Cluster H F) (m m' : Fin c.T.faces.length)
    (i j : ℕ) (h : H.ρ.fdart (c.dart m) i = (H.ρ.fdart (c.dart m') j).symm) :
    H.FaceAdj (H.ρ.face (c.dart m)) (H.ρ.face (c.dart m')) := by
  refine ⟨(H.ρ.fdart (c.dart m) i).edge, ?_, ?_⟩
  · have h1 := H.ρ.edge_mem_faceEdges (H.ρ.fdart (c.dart m) i)
    rw [H.ρ.face_fdart] at h1
    exact h1
  · rw [h, SimpleGraph.Dart.edge_symm]
    have h1 := H.ρ.edge_mem_faceEdges (H.ρ.fdart (c.dart m') j)
    rw [H.ρ.face_fdart] at h1
    exact h1

theorem sort27 (k' : ℕ) (h1' : 1 ≤ k') (h36' : k' ≤ 36) (hk : k' ≠ 27) : Tree.cnsSort 27 k' ∈ Tree.cnsSetB := by
  unfold Tree.cnsSort Tree.cnsSetB
  split_ifs with h
  · simp only [Set.mem_setOf_eq, ne_eq, Prod.mk.injEq, not_and]
    exact ⟨by norm_num, h, h36', fun _ e => hk e⟩
  · simp only [Set.mem_setOf_eq, ne_eq, Prod.mk.injEq, not_and]
    exact ⟨h1', by omega, by norm_num, fun e _ => hk e⟩

/-- **Link attribution for key 27 without `(27,27)`.** At a spoke one of whose faces is a 6-face `R` touching a
3-face `TR ∈ F(c)`, the sender of a non-zero link is a face of `c`. -/
theorem lnk27_attr (H : HK.HKData G) (n : ℕ) {f : H.ρ.Face} (hL : H.ρ.faceLen f = n) (h72 : 72 ≤ n)
    (c : Cluster H f) (hc : c ∈ PiF H f) (m : Bool) (hT : c.T = Tree.tdxKeyT 27 m) (i : ℕ)
    (hi : i < c.T.path.length) (R TR : H.ρ.Face) (hR6 : H.ρ.faceLen R = 6) (hTR : TR ∈ c.faceSet)
    (hTR3 : H.ρ.faceLen TR = 3) (hRT : H.FaceAdj R TR)
    (hside : R = H.ρ.face (H.ρ.spoke c.d₀ i).symm ∨ R = H.ρ.face (H.ρ.spoke c.d₀ i)) :
    lnk H (H.ρ.spoke c.d₀ i).symm ≠ 0 →
      H.ρ.face (H.ρ.rot (H.ρ.rot (H.ρ.spoke c.d₀ i).symm)) ∈ c.faceSet := by
  intro hx
  obtain ⟨-, hcase⟩ := m3b_lnk_cases H _ hx
  have hadj : ∀ len, H.ρ.faceLen (H.ρ.face (H.ρ.rot (H.ρ.rot (H.ρ.spoke c.d₀ i).symm))) = len + 1 →
      H.FaceAdj R (H.ρ.face (H.ρ.rot (H.ρ.rot (H.ρ.spoke c.d₀ i).symm))) := by
    intro len hlen
    rcases hside with hR | hR
    · rw [hR]
      exact sender_adj_first H _
    · have h := sender_adj_last H (H.ρ.spoke c.d₀ i).symm len hlen
      rw [SimpleGraph.Dart.symm_symm] at h
      rw [hR]
      exact h
  rcases hcase with ⟨h3, -⟩ | ⟨h3, -⟩ | ⟨h5, -⟩
  · have e := H.item23_three R TR _ hR6 hTR3 h3 hRT (hadj 2 (by rw [h3]))
    rw [← e]
    exact hTR
  · have e := H.item23_three R TR _ hR6 hTR3 h3 hRT (hadj 2 (by rw [h3]))
    rw [← e]
    exact hTR
  · have hdf : H.ρ.face (H.ρ.fdart c.d₀ i) = f := (H.ρ.face_fdart c.d₀ i).trans c.face_d₀
    obtain ⟨c', hc', hs, hu⟩ := S1315.link_sender H (H.ρ.fdart c.d₀ i) hdf (by omega) hx
    obtain ⟨k', hk1', hk36', m', hT'⟩ := Tree.tdx_type_cases c'.T c'.mem
    by_cases hk27 : k' = 27
    · exfalso
      obtain ⟨mm, hmm⟩ := (c'.mem_faceSet_iff _).1 hs
      have hlen : H.ρ.faceLen (H.ρ.face (Tree.m3bD H (H.ρ.fdart c.d₀ i))) ∈ c'.T.faces.map List.length := by
        rw [← hmm, c'.dart_len mm]
        exact List.mem_map.2 ⟨_, List.get_mem _ _, rfl⟩
      rw [hT', hk27] at hlen
      have h27 : ∀ mm' : Bool, ∀ x ∈ (Tree.tdxKeyT 27 mm').faces.map List.length, x ≠ 5 := by decide
      exact h27 m' _ hlen h5
    · have hx0 : (H.ρ.fdart c.d₀ i).fst ∈ c.pathVerts := S12.fvert_mem_pathVerts c i hi
      have hfs := brg_bridge_S H n Tree.cnsSetB (pairsB H n) hL c c' hc hc' _ hx0 hu 27 k' m m' hT hT'
        (sort27 k' hk1' hk36' hk27)
      rw [hfs]
      exact hs

/-! ### Key 27 -/

theorem k27_dat (m : Bool) : (Tree.tdxKeyT 27 m).faces.length = 6 ∧ (Tree.tdxKeyT 27 m).path.length = 5 ∧
    S1315.rowChkP (Tree.tdxKeyT 27 m) := by
  cases m <;> decide +kernel

theorem l72fin_27f : FinP [6, 6, 6, 3] [true, false, true, false, false] [false, false, false, false]
    [false, false, false, false, false] [false, false, true, false, false] := by
  decide +kernel

theorem l72fin_27t : FinP [3, 6, 6, 6] [false, false, true, false, true] [false, false, false, false]
    [false, false, true, false, false] [false, false, false, false, false] := by
  decide +kernel

/-- **I-72 for key 27, orientation `false`** (rows `6, 6, 6, 3`), given `Exc10` and `Key27End6`. -/
theorem l72_i72_k27f (H : HK.HKData G) (hE : Exc10 H) (hK : Key27End6 H) (d₀ : G.Dart)
    (hn : 72 ≤ H.ρ.faceLen (H.ρ.face d₀)) (c : Cluster H (H.ρ.face d₀)) (hc : c ∈ PiF H (H.ρ.face d₀))
    (hT : c.T = Tree.tdxKeyT 27 false) : CnsI72 H d₀ c := by
  obtain ⟨hl, hp, hrowT⟩ := k27_dat false
  rw [← hT] at hl hp hrowT
  have hrs : c.T.rowSizes = [6, 6, 6, 3] := by rw [hT]; decide
  have h0 : 0 < c.T.faces.length := by omega
  have h1 : 1 < c.T.faces.length := by omega
  have h3 : 3 < c.T.faces.length := by omega
  -- the rows LF (face 0), MID (face 1) and the 3-face TRI (face 3)
  have hLF : H.ρ.nbr c.d₀ 0 = H.ρ.face (c.dart ⟨0, h0⟩) := by
    have h := path_dart_symm c 0 h0 4 0 (by omega) (by rw [hT]; decide) (by rw [hT]; decide)
    show H.ρ.face (H.ρ.fdart c.d₀ 0).symm = _
    rw [← h, H.ρ.face_fdart]
  have hMID : H.ρ.nbr c.d₀ 1 = H.ρ.face (c.dart ⟨1, h1⟩) := by
    have h := path_dart_symm c 1 h1 4 1 (by omega) (by rw [hT]; decide) (by rw [hT]; decide)
    show H.ρ.face (H.ρ.fdart c.d₀ 1).symm = _
    rw [← h, H.ρ.face_fdart]
  have hLF6 : H.ρ.faceLen (H.ρ.face (c.dart ⟨0, h0⟩)) = 6 := by
    rw [face_len_tv c 0 h0, hT]; decide
  have hMID6 : H.ρ.faceLen (H.ρ.face (c.dart ⟨1, h1⟩)) = 6 := by
    rw [face_len_tv c 1 h1, hT]; decide
  have hTRI3 : H.ρ.faceLen (H.ρ.face (c.dart ⟨3, h3⟩)) = 3 := by
    rw [face_len_tv c 3 h3, hT]; decide
  have hadjLF : H.FaceAdj (H.ρ.face (c.dart ⟨0, h0⟩)) (H.ρ.face (c.dart ⟨3, h3⟩)) :=
    faceAdj_of_tdart c _ _ 2 2 (tdart_symm c 0 3 h0 h3 2 2 (by rw [hT]; decide) (by rw [hT]; decide)
      (by rw [hT]; decide))
  have hadjMID : H.FaceAdj (H.ρ.face (c.dart ⟨1, h1⟩)) (H.ρ.face (c.dart ⟨3, h3⟩)) :=
    faceAdj_of_tdart c _ _ 0 1 (tdart_symm c 1 3 h1 h3 0 1 (by rw [hT]; decide) (by rw [hT]; decide)
      (by rw [hT]; decide))
  have hTRI : H.ρ.face (c.dart ⟨3, h3⟩) ∈ c.faceSet := c.face_dart_mem_faceSet _
  -- the links at the spokes 0 and 2 are zero
  have hsf : ∀ i < c.T.path.length, [true, false, true, false, false].getD i false = true →
      lnk H (H.ρ.spoke c.d₀ i).symm = 0 := by
    intro i hi hf
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 by omega) with rfl | rfl | rfl | rfl | rfl
    · exact S1315.lnk_zero_of_free H c 0 hi
        (lnk27_attr H _ rfl hn c hc false hT 0 hi _ _ hLF6 hTRI hTRI3 hadjLF
          (Or.inr (by rw [H.ρ.face_spoke, hLF])))
        (S1315.spokeFreeB_spec (by rw [hT]; decide))
    · simp at hf
    · exact S1315.lnk_zero_of_free H c 2 hi
        (lnk27_attr H _ rfl hn c hc false hT 2 hi _ _ hMID6 hTRI hTRI3 hadjMID
          (Or.inl ((H.ρ.face_spoke_succ_symm c.d₀ H.cubic 1).trans hMID).symm))
        (S1315.spokeFreeB_spec (by rw [hT]; decide))
    · simp at hf
    · simp at hf
  have hO : ∀ j, j + 1 < c.T.path.length → c.T.rowSizes.getD j 0 = 5 → [false, false, false, false].getD j false = true →
      dir H (H.ρ.fdart c.d₀ j).symm ≤ 1 / 3 := by
    intro j hj h5 _
    exfalso
    rw [hrs] at h5
    have hj4 : j < 4 := by omega
    interval_cases j <;> simp at h5
  have hK6 := (hK d₀ hn c hc).1 hT
  have hA : AllowP [6, 6, 6, 3] [false, false, false, false, false] [false, false, true, false, false]
      (cl (H.ρ.faceLen (H.ρ.nbr c.d₀ (H.ρ.faceLen (H.ρ.face d₀) - 1))))
      (cl (H.ρ.faceLen (H.ρ.nbr c.d₀ (c.T.path.length - 1)))) := by
    unfold AllowP
    exact ⟨Or.inl rfl, Or.inl rfl, Or.inl rfl, Or.inl rfl, Or.inl rfl, Or.inl rfl, Or.inl rfl,
      Or.inr (Or.inr (cl_ne _ _ (by norm_num) hK6)), Or.inl rfl, Or.inl rfl⟩
  exact i72_tail H hE d₀ (by omega) c [6, 6, 6, 3] _ _ _ _ hrs (by rw [hp]; rfl) (by norm_num) hrowT
    (by decide) hsf hO hA l72fin_27f

/-- **I-72 for key 27, orientation `true`** (rows `3, 6, 6, 6`), given `Exc10` and `Key27End6`. -/
theorem l72_i72_k27t (H : HK.HKData G) (hE : Exc10 H) (hK : Key27End6 H) (d₀ : G.Dart)
    (hn : 72 ≤ H.ρ.faceLen (H.ρ.face d₀)) (c : Cluster H (H.ρ.face d₀)) (hc : c ∈ PiF H (H.ρ.face d₀))
    (hT : c.T = Tree.tdxKeyT 27 true) : CnsI72 H d₀ c := by
  obtain ⟨hl, hp, hrowT⟩ := k27_dat true
  rw [← hT] at hl hp hrowT
  have hrs : c.T.rowSizes = [3, 6, 6, 6] := by rw [hT]; decide
  have h0 : 0 < c.T.faces.length := by omega
  have h2 : 2 < c.T.faces.length := by omega
  have h3 : 3 < c.T.faces.length := by omega
  have h5 : 5 < c.T.faces.length := by omega
  -- the rows RIGHT' (face 2) and LF' (face 0), the 3-faces T3R' (face 5) and TRI' (face 3)
  have hRT : H.ρ.nbr c.d₀ 1 = H.ρ.face (c.dart ⟨2, h2⟩) := by
    have h := path_dart_symm c 2 h2 0 1 (by omega) (by rw [hT]; decide) (by rw [hT]; decide)
    show H.ρ.face (H.ρ.fdart c.d₀ 1).symm = _
    rw [← h, H.ρ.face_fdart]
  have hLF : H.ρ.nbr c.d₀ 3 = H.ρ.face (c.dart ⟨0, h0⟩) := by
    have h := path_dart_symm c 0 h0 0 3 (by omega) (by rw [hT]; decide) (by rw [hT]; decide)
    show H.ρ.face (H.ρ.fdart c.d₀ 3).symm = _
    rw [← h, H.ρ.face_fdart]
  have hRT6 : H.ρ.faceLen (H.ρ.face (c.dart ⟨2, h2⟩)) = 6 := by
    rw [face_len_tv c 2 h2, hT]; decide
  have hLF6 : H.ρ.faceLen (H.ρ.face (c.dart ⟨0, h0⟩)) = 6 := by
    rw [face_len_tv c 0 h0, hT]; decide
  have hT3R3 : H.ρ.faceLen (H.ρ.face (c.dart ⟨5, h5⟩)) = 3 := by
    rw [face_len_tv c 5 h5, hT]; decide
  have hTRI3 : H.ρ.faceLen (H.ρ.face (c.dart ⟨3, h3⟩)) = 3 := by
    rw [face_len_tv c 3 h3, hT]; decide
  have hadjRT : H.FaceAdj (H.ρ.face (c.dart ⟨2, h2⟩)) (H.ρ.face (c.dart ⟨5, h5⟩)) :=
    faceAdj_of_tdart c _ _ 1 2 (tdart_symm c 2 5 h2 h5 1 2 (by rw [hT]; decide) (by rw [hT]; decide)
      (by rw [hT]; decide))
  have hadjLF : H.FaceAdj (H.ρ.face (c.dart ⟨0, h0⟩)) (H.ρ.face (c.dart ⟨3, h3⟩)) :=
    faceAdj_of_tdart c _ _ 2 2 (tdart_symm c 0 3 h0 h3 2 2 (by rw [hT]; decide) (by rw [hT]; decide)
      (by rw [hT]; decide))
  -- the links at the spokes 2 and 4 are zero
  have hsf : ∀ i < c.T.path.length, [false, false, true, false, true].getD i false = true →
      lnk H (H.ρ.spoke c.d₀ i).symm = 0 := by
    intro i hi hf
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 by omega) with rfl | rfl | rfl | rfl | rfl
    · simp at hf
    · simp at hf
    · exact S1315.lnk_zero_of_free H c 2 hi
        (lnk27_attr H _ rfl hn c hc true hT 2 hi _ _ hRT6 (c.face_dart_mem_faceSet _) hT3R3 hadjRT
          (Or.inl ((H.ρ.face_spoke_succ_symm c.d₀ H.cubic 1).trans hRT).symm))
        (S1315.spokeFreeB_spec (by rw [hT]; decide))
    · simp at hf
    · exact S1315.lnk_zero_of_free H c 4 hi
        (lnk27_attr H _ rfl hn c hc true hT 4 hi _ _ hLF6 (c.face_dart_mem_faceSet _) hTRI3 hadjLF
          (Or.inl ((H.ρ.face_spoke_succ_symm c.d₀ H.cubic 3).trans hLF).symm))
        (S1315.spokeFreeB_spec (by rw [hT]; decide))
  have hO : ∀ j, j + 1 < c.T.path.length → c.T.rowSizes.getD j 0 = 5 → [false, false, false, false].getD j false = true →
      dir H (H.ρ.fdart c.d₀ j).symm ≤ 1 / 3 := by
    intro j hj h5' _
    exfalso
    rw [hrs] at h5'
    have hj4 : j < 4 := by omega
    interval_cases j <;> simp at h5'
  have hK6 := (hK d₀ hn c hc).2 hT
  have hA : AllowP [3, 6, 6, 6] [false, false, true, false, false] [false, false, false, false, false]
      (cl (H.ρ.faceLen (H.ρ.nbr c.d₀ (H.ρ.faceLen (H.ρ.face d₀) - 1))))
      (cl (H.ρ.faceLen (H.ρ.nbr c.d₀ (c.T.path.length - 1)))) := by
    unfold AllowP
    exact ⟨Or.inl rfl, Or.inl rfl, Or.inr (Or.inr (cl_ne _ _ (by norm_num) hK6)), Or.inl rfl, Or.inl rfl,
      Or.inl rfl, Or.inl rfl, Or.inl rfl, Or.inl rfl, Or.inl rfl⟩
  exact i72_tail H hE d₀ (by omega) c [3, 6, 6, 6] _ _ _ _ hrs (by rw [hp]; rfl) (by norm_num) hrowT
    (by decide) hsf hO hA l72fin_27t

/-- **I-72 for key 27** at faces of length at least `72`, given `Exc10` and `Key27End6`. -/
theorem l72_i72_k27 (H : HK.HKData G) (hE : Exc10 H) (hK : Key27End6 H) (d₀ : G.Dart)
    (hn : 72 ≤ H.ρ.faceLen (H.ρ.face d₀)) (c : Cluster H (H.ρ.face d₀)) (hc : c ∈ PiF H (H.ρ.face d₀))
    (m : Bool) (hT : c.T = Tree.tdxKeyT 27 m) : CnsI72 H d₀ c := by
  cases m
  · exact l72_i72_k27f H hE hK d₀ hn c hc hT
  · exact l72_i72_k27t H hE hK d₀ hn c hc hT

end Erdos64.Planar.Top.L72

end

#print axioms Erdos64.Planar.Top.L72.i72_tail
#print axioms Erdos64.Planar.Top.L72.lnk27_attr
#print axioms Erdos64.Planar.Top.L72.l72_i72_k27
